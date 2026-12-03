/-!
# Classification of Sequentially r-Differential Distributive Lattices with Arithmetic-Progression r-Vectors (ARXM-30092 Problem 44)

Pure Lean 4.36.0 core formalization (zero external imports, standard axioms only).

Contents:
1. Cardinality helpers for predicates over `Nodup` lists and `Fin n`.
2. Finite posets (`FinPoset n`) and finitary posets (`FinitaryPoset α`), cover relations,
   chain refinement, and minimal/maximal element existence.
3. Order ideals `Ideal Q` / `FinIdeal Q`, covering counts `cPlus` / `cMinus`,
   Stanley's axiom (S2) on `Ideal Q`, and the exact covering-count step identity.
4. Full-rank and strict-interior classifications for finite distributive lattices `J(Q)`
   with arithmetic-progression `r`-vectors (`Delta >= -2`, `Delta < 0`, `Delta = -2` iff
   antichain / `C_2^n`, `Delta = -1` iff disjoint union of `2`-chains / `C_3^m`,
   plus explicit order isomorphisms to `Fin m -> Fin 2` and `Fin m -> Fin 3`).
5. Infinite/finitary distributive lattices: the rank-4 obstruction ruling out `Delta > 0`,
   the lower bound `Delta >= -2`, and forced finiteness + full classification for `Delta < 0`.
6. General sequentially differential graded posets: Cartesian product closure and converse.
-/

namespace SeqDiffDistributive

open Classical

/-! ## 1. Counting over Nodup lists and Fin n -/

section ListCounting

noncomputable def nodupCount {α : Type} (l : List α) (P : α → Prop) : Nat :=
  l.countP (fun x => decide (P x))

theorem nodupCount_nil {α : Type} (P : α → Prop) : nodupCount ([] : List α) P = 0 := rfl

theorem nodupCount_cons {α : Type} (a : α) (l : List α) (P : α → Prop) :
    nodupCount (a :: l) P = nodupCount l P + if P a then 1 else 0 := by
  unfold nodupCount
  rw [List.countP_cons]
  split <;> simp_all

theorem nodupCount_congr {α : Type} {l : List α} {P Q : α → Prop}
    (h : ∀ x ∈ l, P x ↔ Q x) : nodupCount l P = nodupCount l Q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [nodupCount_cons, nodupCount_cons]
    have ha : P a ↔ Q a := h a (by simp)
    have ht : ∀ x ∈ t, P x ↔ Q x := fun x hx => h x (by simp [hx])
    rw [ih ht]
    by_cases hp : P a
    · have hq : Q a := ha.mp hp
      simp [hp, hq]
    · have hnq : ¬ Q a := fun hq => hp (ha.mpr hq)
      simp [hp, hnq]

theorem nodupCount_mono {α : Type} {l : List α} {P Q : α → Prop}
    (h : ∀ x ∈ l, P x → Q x) : nodupCount l P ≤ nodupCount l Q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    rw [nodupCount_cons, nodupCount_cons]
    have ht := ih (fun x hx => h x (by simp [hx]))
    by_cases hp : P a
    · have hq : Q a := h a (by simp) hp
      simp [hp, hq]
      omega
    · by_cases hq : Q a <;> simp [hp, hq] <;> omega

theorem nodupCount_le_length {α : Type} (l : List α) (P : α → Prop) :
    nodupCount l P ≤ l.length := by
  unfold nodupCount
  rw [List.countP_eq_length_filter]
  exact List.length_filter_le _ _

theorem nodupCount_all {α : Type} {l : List α} {P : α → Prop}
    (h : ∀ x ∈ l, P x) : nodupCount l P = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [nodupCount_cons, List.length_cons]
    have ha : P a := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp [ha, ht]

theorem nodupCount_eq_zero_iff {α : Type} {l : List α} {P : α → Prop} :
    nodupCount l P = 0 ↔ ∀ x ∈ l, ¬ P x := by
  induction l with
  | nil => simp [nodupCount]
  | cons a t ih =>
    rw [nodupCount_cons]
    constructor
    · intro h x hx
      have h1 : nodupCount t P = 0 := by
        by_cases hp : P a <;> simp [hp] at h <;> omega
      have h2 : ¬ P a := by
        intro hp
        simp [hp] at h
      rcases List.mem_cons.mp hx with rfl | ht
      · exact h2
      · exact ih.mp h1 x ht
    · intro h
      have ha : ¬ P a := h a (by simp)
      have ht : nodupCount t P = 0 := ih.mpr (fun x hx => h x (by simp [hx]))
      simp [ha, ht]

theorem nodupCount_pos_iff {α : Type} {l : List α} {P : α → Prop} :
    0 < nodupCount l P ↔ ∃ x ∈ l, P x := by
  constructor
  · intro h
    exact Classical.byContradiction fun hnone => by
      have hzero : nodupCount l P = 0 :=
        nodupCount_eq_zero_iff.mpr (fun x hx hp => hnone ⟨x, hx, hp⟩)
      omega
  · rintro ⟨x, hx, hpx⟩
    exact Classical.byContradiction fun hle => by
      have hzero : nodupCount l P = 0 := by omega
      exact nodupCount_eq_zero_iff.mp hzero x hx hpx

theorem nodupCount_disj_union {α : Type} {l : List α} {P Q : α → Prop}
    (hdisj : ∀ x ∈ l, ¬ (P x ∧ Q x)) :
    nodupCount l (fun x => P x ∨ Q x) = nodupCount l P + nodupCount l Q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [nodupCount_cons, nodupCount_cons, nodupCount_cons]
    have ht := ih (fun x hx => hdisj x (by simp [hx]))
    have ha := hdisj a (by simp)
    by_cases hp : P a <;> by_cases hq : Q a
    · exact absurd ⟨hp, hq⟩ ha
    · simp [hp, hq, ht]; omega
    · simp [hp, hq, ht]; omega
    · simp [hp, hq, ht]

theorem nodupCount_add_compl {α : Type} (l : List α) (P Q : α → Prop) :
    nodupCount l (fun x => P x ∧ Q x) + nodupCount l (fun x => P x ∧ ¬ Q x) = nodupCount l P := by
  rw [← nodupCount_disj_union (fun x _ ⟨h1, h2⟩ => h2.2 h1.2)]
  apply nodupCount_congr
  intro x _
  by_cases hq : Q x <;> simp [hq]

theorem nodupCount_insert_nodup {α : Type} {l : List α} (hl : l.Nodup) {P : α → Prop}
    {a : α} (ha : a ∈ l) (hna : ¬ P a) :
    nodupCount l (fun x => P x ∨ x = a) = nodupCount l P + 1 := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    rw [List.nodup_cons] at hl
    rw [nodupCount_cons, nodupCount_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · have hnotin : ∀ x ∈ t, (P x ∨ x = a) ↔ P x := fun x hx => by
        constructor
        · rintro (hp | rfl)
          · exact hp
          · exact absurd hx hl.1
        · exact Or.inl
      rw [nodupCount_congr hnotin]
      simp [hna]
    · have hne : b ≠ a := fun h => hl.1 (h ▸ ht)
      have ih' := ih hl.2 ht
      rw [ih']
      by_cases hpb : P b <;> simp [hpb, hne] <;> omega

theorem nodupCount_erase_nodup {α : Type} {l : List α} (hl : l.Nodup) {P : α → Prop}
    {a : α} (ha : a ∈ l) (hpa : P a) :
    nodupCount l (fun x => P x ∧ x ≠ a) + 1 = nodupCount l P := by
  have heq : nodupCount l (fun x => (P x ∧ x ≠ a) ∨ x = a) = nodupCount l P := by
    apply nodupCount_congr
    intro x _
    by_cases hx : x = a
    · subst hx; simp [hpa]
    · simp [hx]
  rw [← heq]
  exact (nodupCount_insert_nodup hl ha (fun h => h.2 rfl)).symm

theorem nodupCount_le_one_iff {α : Type} {l : List α} (hl : l.Nodup) {P : α → Prop} :
    nodupCount l P ≤ 1 ↔ ∀ x ∈ l, ∀ y ∈ l, P x → P y → x = y := by
  induction l with
  | nil => simp [nodupCount]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [nodupCount_cons]
    constructor
    · intro h x hx y hy hpx hpy
      rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
      · rfl
      · exfalso
        have htz : nodupCount t P = 0 := by simp [hpx] at h; omega
        exact nodupCount_eq_zero_iff.mp htz y hyt hpy
      · exfalso
        have htz : nodupCount t P = 0 := by simp [hpy] at h; omega
        exact nodupCount_eq_zero_iff.mp htz x hxt hpx
      · have htle : nodupCount t P ≤ 1 := by
          by_cases hpa : P a <;> simp [hpa] at h <;> omega
        exact (ih hl.2).mp htle x hxt y hyt hpx hpy
    · intro h
      by_cases hpa : P a
      · have htz : nodupCount t P = 0 := by
          rw [nodupCount_eq_zero_iff]
          intro y hyt hpy
          have heq := h a (by simp) y (by simp [hyt]) hpa hpy
          subst heq
          exact hl.1 hyt
        simp [hpa, htz]
      · have htle : nodupCount t P ≤ 1 :=
          (ih hl.2).mpr (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
        simp [hpa, htle]

theorem nodupCount_erase_le {α : Type} {l : List α} {P : α → Prop}
    {a : α} (ha : a ∈ l) (hpa : P a) :
    nodupCount l (fun x => P x ∧ x ≠ a) + 1 ≤ nodupCount l P := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    rw [nodupCount_cons, nodupCount_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · have hmono : nodupCount t (fun x => P x ∧ x ≠ a) ≤ nodupCount t P :=
        nodupCount_mono (fun _ _ h => h.1)
      simp [hpa]
      omega
    · have ih' := ih ht
      by_cases hpb : P b <;> by_cases hne : b = a <;> simp [hpb, hne] at * <;> omega

theorem nodupCount_le_of_subset {α : Type} {a b : List α} {P : α → Prop}
    (ha : a.Nodup) (hsub : ∀ x ∈ a, P x → x ∈ b) :
    nodupCount a P ≤ nodupCount b P := by
  induction a generalizing P with
  | nil => simp [nodupCount]
  | cons x t ih =>
    rw [List.nodup_cons] at ha
    rw [nodupCount_cons]
    by_cases hpx : P x
    · have hxb : x ∈ b := hsub x (by simp) hpx
      have hcongr : nodupCount t P = nodupCount t (fun y => P y ∧ y ≠ x) := by
        apply nodupCount_congr
        intro y hy
        have hne : y ≠ x := fun h => ha.1 (h ▸ hy)
        simp [hne]
      have hsub' : ∀ y ∈ t, (P y ∧ y ≠ x) → y ∈ b := fun y hy hp => hsub y (by simp [hy]) hp.1
      have hle := ih ha.2 hsub'
      have herase := nodupCount_erase_le hxb hpx
      simp [hpx]
      omega
    · have hle := ih ha.2 (fun y hy hp => hsub y (by simp [hy]) hp)
      simp [hpx]
      omega

theorem nodupCount_eq_of_equiv {α : Type} {a b : List α} {P : α → Prop}
    (ha : a.Nodup) (hb : b.Nodup)
    (heq : ∀ x, (x ∈ a ∧ P x) ↔ (x ∈ b ∧ P x)) :
    nodupCount a P = nodupCount b P := by
  have h1 : nodupCount a P ≤ nodupCount b P :=
    nodupCount_le_of_subset ha (fun x hx hp => ((heq x).mp ⟨hx, hp⟩).1)
  have h2 : nodupCount b P ≤ nodupCount a P :=
    nodupCount_le_of_subset hb (fun x hx hp => ((heq x).mpr ⟨hx, hp⟩).1)
  omega

theorem nodupCount_le_of_inj {α β : Type} {a : List α} {b : List β}
    {P : α → Prop} {Q : β → Prop}
    (ha : a.Nodup) (f : α → β)
    (hf_mem : ∀ x ∈ a, P x → f x ∈ b ∧ Q (f x))
    (hf_inj : ∀ x ∈ a, ∀ y ∈ a, P x → P y → f x = f y → x = y) :
    nodupCount a P ≤ nodupCount b Q := by
  induction a generalizing P Q with
  | nil => simp [nodupCount]
  | cons x t ih =>
    rw [List.nodup_cons] at ha
    rw [nodupCount_cons]
    by_cases hpx : P x
    · obtain ⟨hmem_fx, hq_fx⟩ := hf_mem x (by simp) hpx
      have hcongr : nodupCount t P = nodupCount t (fun y => P y ∧ f y ≠ f x) := by
        apply nodupCount_congr
        intro y hy
        constructor
        · intro hpy
          refine ⟨hpy, fun hfeq => ?_⟩
          have heq := hf_inj y (by simp [hy]) x (by simp) hpy hpx hfeq
          exact ha.1 (heq ▸ hy)
        · exact fun h => h.1
      have hle : nodupCount t (fun y => P y ∧ f y ≠ f x) ≤ nodupCount b (fun w => Q w ∧ w ≠ f x) :=
        @ih (fun y => P y ∧ f y ≠ f x) (fun w => Q w ∧ w ≠ f x) ha.2
          (fun y hy hpy => ⟨(hf_mem y (by simp [hy]) hpy.1).1, (hf_mem y (by simp [hy]) hpy.1).2, hpy.2⟩)
          (fun y hy z hz hpy hpz => hf_inj y (by simp [hy]) z (by simp [hz]) hpy.1 hpz.1)
      have hle_b : nodupCount b (fun w => Q w ∧ w ≠ f x) + 1 ≤ nodupCount b Q :=
        nodupCount_erase_le hmem_fx hq_fx
      simp [hpx]
      omega
    · have hle := @ih P Q ha.2
        (fun y hy hp => hf_mem y (by simp [hy]) hp)
        (fun y hy z hz hpy hpz => hf_inj y (by simp [hy]) z (by simp [hz]) hpy hpz)
      simp [hpx]
      omega

theorem nodup_getElem_inj {α : Type} {l : List α} (hl : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        apply hl.1
        have hj' : j < t.length := Nat.lt_of_succ_lt_succ hj
        have hmem : t[j]'hj' ∈ t := List.getElem_mem hj'
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact heq ▸ hmem
    | succ i =>
      cases j with
      | zero =>
        exfalso
        apply hl.1
        have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
        have hmem : t[i]'hi' ∈ t := List.getElem_mem hi'
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact heq ▸ hmem
      | succ j =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hl.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hl : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih (fun x hx y hy => hf x (by simp [hx]) y (by simp [hy])) hl.2⟩
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    have heq := hf b (by simp [hb]) a (by simp) hfb
    exact hl.1 (heq ▸ hb)

end ListCounting

section FinCounting

noncomputable def finCount (n : Nat) (P : Fin n → Prop) : Nat :=
  nodupCount (List.finRange n) P

theorem finCount_congr {n : Nat} {P Q : Fin n → Prop} (h : ∀ x, P x ↔ Q x) :
    finCount n P = finCount n Q :=
  nodupCount_congr (fun x _ => h x)

theorem finCount_mono {n : Nat} {P Q : Fin n → Prop} (h : ∀ x, P x → Q x) :
    finCount n P ≤ finCount n Q :=
  nodupCount_mono (fun x _ => h x)

theorem finCount_le {n : Nat} (P : Fin n → Prop) : finCount n P ≤ n := by
  simpa [finCount, List.length_finRange] using nodupCount_le_length (List.finRange n) P

theorem finCount_all {n : Nat} {P : Fin n → Prop} (h : ∀ x, P x) : finCount n P = n := by
  rw [finCount, nodupCount_all (fun x _ => h x), List.length_finRange]

theorem finCount_zero (n : Nat) : finCount n (fun _ => False) = 0 := by
  exact nodupCount_eq_zero_iff.mpr (fun _ _ h => h)

theorem finCount_eq_zero_iff {n : Nat} {P : Fin n → Prop} :
    finCount n P = 0 ↔ ∀ x, ¬ P x := by
  constructor
  · intro h x
    exact nodupCount_eq_zero_iff.mp h x (List.mem_finRange x)
  · intro h
    exact nodupCount_eq_zero_iff.mpr (fun x _ => h x)

theorem finCount_pos_iff {n : Nat} {P : Fin n → Prop} :
    0 < finCount n P ↔ ∃ x, P x := by
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := nodupCount_pos_iff.mp h
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact nodupCount_pos_iff.mpr ⟨x, List.mem_finRange x, hx⟩

theorem finCount_le_one_iff {n : Nat} {P : Fin n → Prop} :
    finCount n P ≤ 1 ↔ ∀ x y, P x → P y → x = y := by
  rw [finCount, nodupCount_le_one_iff (List.nodup_finRange n)]
  constructor
  · intro h x y hx hy
    exact h x (List.mem_finRange x) y (List.mem_finRange y) hx hy
  · intro h x _ y _ hx hy
    exact h x y hx hy

theorem finCount_disj_union {n : Nat} {P Q : Fin n → Prop}
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    finCount n (fun x => P x ∨ Q x) = finCount n P + finCount n Q :=
  nodupCount_disj_union (fun x _ => hdisj x)

theorem finCount_union_inter {n : Nat} (P Q : Fin n → Prop) :
    finCount n (fun x => P x ∨ Q x) + finCount n (fun x => P x ∧ Q x) =
      finCount n P + finCount n Q := by
  have h1 : finCount n (fun x => P x ∨ Q x) =
      finCount n P + finCount n (fun x => Q x ∧ ¬ P x) := by
    rw [← finCount_disj_union (fun x ⟨hp, hq⟩ => hq.2 hp)]
    apply finCount_congr
    intro x
    by_cases hp : P x <;> simp [hp]
  have h2 := nodupCount_add_compl (List.finRange n) Q P
  have h2' : finCount n (fun x => P x ∧ Q x) + finCount n (fun x => Q x ∧ ¬ P x) = finCount n Q := by
    rw [finCount_congr (P := fun x => P x ∧ Q x) (Q := fun x => Q x ∧ P x) (fun _ => And.comm)]
    exact h2
  omega

theorem finCount_insert {n : Nat} {P : Fin n → Prop} {a : Fin n} (hna : ¬ P a) :
    finCount n (fun x => P x ∨ x = a) = finCount n P + 1 :=
  nodupCount_insert_nodup (List.nodup_finRange n) (List.mem_finRange a) hna

theorem finCount_erase {n : Nat} {P : Fin n → Prop} {a : Fin n} (ha : P a) :
    finCount n (fun x => P x ∧ x ≠ a) + 1 = finCount n P :=
  nodupCount_erase_nodup (List.nodup_finRange n) (List.mem_finRange a) ha

theorem finCount_ne {n : Nat} (a : Fin n) : finCount n (fun x => x ≠ a) = n - 1 := by
  have h1 := finCount_erase (P := fun _ : Fin n => True) (a := a) trivial
  rw [finCount_all (fun _ => trivial),
      finCount_congr (P := fun x => True ∧ x ≠ a) (Q := fun x => x ≠ a) (fun _ => by simp)] at h1
  omega

theorem finCount_singleton {n : Nat} (a : Fin n) : finCount n (fun x => x = a) = 1 := by
  have h1 := finCount_insert (P := fun _ : Fin n => False) (a := a) (fun h => h)
  rw [finCount_zero,
      finCount_congr (P := fun x => False ∨ x = a) (Q := fun x => x = a) (fun _ => by simp)] at h1
  exact h1

theorem finCount_le_of_inj {n m : Nat} {P : Fin n → Prop} {Q : Fin m → Prop}
    (f : Fin n → Fin m)
    (hf : ∀ x, P x → Q (f x))
    (hinj : ∀ x y, P x → P y → f x = f y → x = y) :
    finCount n P ≤ finCount m Q :=
  nodupCount_le_of_inj (List.nodup_finRange n) f
    (fun x _ hx => ⟨List.mem_finRange (f x), hf x hx⟩)
    (fun x _ y _ hx hy h => hinj x y hx hy h)

end FinCounting

/-! ## 2. Finite Posets, Covers, and Chain Refinement -/

structure FinPoset (n : Nat) where
  lt : Fin n → Fin n → Prop
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z

namespace FinPoset

def le {n : Nat} (Q : FinPoset n) (x y : Fin n) : Prop := Q.lt x y ∨ x = y

def Covers {n : Nat} (Q : FinPoset n) (x y : Fin n) : Prop :=
  Q.lt x y ∧ ∀ z, ¬ (Q.lt x z ∧ Q.lt z y)

def covPlus {n : Nat} (Q : FinPoset n) (x : Fin n) (y : Fin n) : Prop := Q.Covers x y

def covMinus {n : Nat} (Q : FinPoset n) (x : Fin n) (z : Fin n) : Prop := Q.Covers z x

theorem lt_asymm {n : Nat} (Q : FinPoset n) {x y : Fin n} (h : Q.lt x y) : ¬ Q.lt y x :=
  fun h2 => Q.lt_irrefl x (Q.lt_trans h h2)

theorem lt_ne {n : Nat} (Q : FinPoset n) {x y : Fin n} (h : Q.lt x y) : x ≠ y :=
  fun h2 => Q.lt_irrefl x (h2 ▸ h)

theorem exists_minimal_in {n : Nat} (Q : FinPoset n) (S : Fin n → Prop) (hne : ∃ x, S x) :
    ∃ x, S x ∧ ∀ y, S y → ¬ Q.lt y x := by
  suffices h : ∀ k (S : Fin n → Prop), finCount n S ≤ k → (∃ x, S x) →
      ∃ x, S x ∧ ∀ y, S y → ¬ Q.lt y x from
    h n S (finCount_le S) hne
  intro k
  induction k with
  | zero =>
    intro S hk ⟨x, hx⟩
    have hpos : 0 < finCount n S := finCount_pos_iff.mpr ⟨x, hx⟩
    omega
  | succ k ih =>
    intro S hk ⟨x, hx⟩
    by_cases hmin : ∀ y, S y → ¬ Q.lt y x
    · exact ⟨x, hx, hmin⟩
    · have hex : ∃ y, S y ∧ Q.lt y x := Classical.byContradiction fun hnone =>
        hmin (fun y hy hlt => hnone ⟨y, hy, hlt⟩)
      obtain ⟨y, hy, hyx⟩ := hex
      let S' : Fin n → Prop := fun z => S z ∧ Q.lt z x
      have hsub : ∀ z, S' z → S z ∧ z ≠ x := fun z hz => ⟨hz.1, Q.lt_ne hz.2⟩
      have hle1 : finCount n S' ≤ finCount n (fun z => S z ∧ z ≠ x) := finCount_mono (fun z hz => hsub z hz)
      have her : finCount n (fun z => S z ∧ z ≠ x) + 1 = finCount n S := finCount_erase hx
      have hk' : finCount n S' ≤ k := by omega
      obtain ⟨m, hmS', hmMin⟩ := ih S' hk' ⟨y, hy, hyx⟩
      refine ⟨m, hmS'.1, fun z hzS hzm => ?_⟩
      exact hmMin z ⟨hzS, Q.lt_trans hzm hmS'.2⟩ hzm

theorem exists_maximal_in {n : Nat} (Q : FinPoset n) (S : Fin n → Prop) (hne : ∃ x, S x) :
    ∃ x, S x ∧ ∀ y, S y → ¬ Q.lt x y := by
  let Qop : FinPoset n :=
    { lt := fun x y => Q.lt y x
      lt_irrefl := Q.lt_irrefl
      lt_trans := fun h1 h2 => Q.lt_trans h2 h1 }
  exact Qop.exists_minimal_in S hne

theorem exists_cover_above {n : Nat} (Q : FinPoset n) {x y : Fin n} (hxy : Q.lt x y) :
    ∃ z, Q.Covers x z ∧ Q.le z y := by
  let S : Fin n → Prop := fun z => Q.lt x z ∧ Q.le z y
  obtain ⟨z, hz, hzmin⟩ := Q.exists_minimal_in S ⟨y, hxy, Or.inr rfl⟩
  refine ⟨z, ⟨hz.1, fun w ⟨hxw, hwz⟩ => ?_⟩, hz.2⟩
  have hwy : Q.le w y := match hz.2 with
    | Or.inl hzy => Or.inl (Q.lt_trans hwz hzy)
    | Or.inr rfl => Or.inl hwz
  exact hzmin w ⟨hxw, hwy⟩ hwz

theorem exists_cover_below {n : Nat} (Q : FinPoset n) {x y : Fin n} (hxy : Q.lt x y) :
    ∃ z, Q.le x z ∧ Q.Covers z y := by
  let S : Fin n → Prop := fun z => Q.le x z ∧ Q.lt z y
  obtain ⟨z, hz, hzmax⟩ := Q.exists_maximal_in S ⟨x, Or.inr rfl, hxy⟩
  refine ⟨z, hz.1, ⟨hz.2, fun w ⟨hzw, hwy⟩ => ?_⟩⟩
  have hxw : Q.le x w := match hz.1 with
    | Or.inl hxz => Or.inl (Q.lt_trans hxz hzw)
    | Or.inr rfl => Or.inl hzw
  exact hzmax w ⟨hxw, hwy⟩ hzw

theorem exists_minimal_below {n : Nat} (Q : FinPoset n) (x : Fin n) :
    ∃ m, Q.le m x ∧ ∀ w, ¬ Q.lt w m := by
  let S : Fin n → Prop := fun m => Q.le m x
  obtain ⟨m, hm, hmmin⟩ := Q.exists_minimal_in S ⟨x, Or.inr rfl⟩
  have hmx_le : Q.le m x := hm
  refine ⟨m, hmx_le, fun w hwm => ?_⟩
  have hwx : Q.le w x := match hmx_le with
    | Or.inl hmx => Or.inl (Q.lt_trans hwm hmx)
    | Or.inr rfl => Or.inl hwm
  exact hmmin w hwx hwm

end FinPoset

/-! ## 3. Order Ideals J(Q), Axiom (S2), and the Exact Covering-Count Step Identity -/

structure Ideal {n : Nat} (Q : FinPoset n) where
  mem : Fin n → Prop
  down_closed : ∀ {x y}, mem y → Q.lt x y → mem x

namespace Ideal

theorem ext {n : Nat} {Q : FinPoset n} {I₁ I₂ : Ideal Q} (h : ∀ x, I₁.mem x ↔ I₂.mem x) :
    I₁ = I₂ := by
  cases I₁; cases I₂
  congr
  funext x
  exact propext (h x)

noncomputable def rank {n : Nat} {Q : FinPoset n} (I : Ideal Q) : Nat :=
  finCount n I.mem

def empty {n : Nat} (Q : FinPoset n) : Ideal Q where
  mem := fun _ => False
  down_closed := fun h _ => False.elim h

def full {n : Nat} (Q : FinPoset n) : Ideal Q where
  mem := fun _ => True
  down_closed := fun _ _ => trivial

theorem rank_empty {n : Nat} (Q : FinPoset n) : (empty Q).rank = 0 :=
  finCount_zero n

theorem rank_full {n : Nat} (Q : FinPoset n) : (full Q).rank = n :=
  finCount_all (fun _ => trivial)

theorem rank_le {n : Nat} {Q : FinPoset n} (I : Ideal Q) : I.rank ≤ n :=
  finCount_le I.mem

def minComp {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) : Prop :=
  ¬ I.mem x ∧ ∀ y, Q.lt y x → I.mem y

def maxElem {n : Nat} {Q : FinPoset n} (I : Ideal Q) (z : Fin n) : Prop :=
  I.mem z ∧ ∀ w, I.mem w → ¬ Q.lt z w

noncomputable def cPlus {n : Nat} {Q : FinPoset n} (I : Ideal Q) : Nat :=
  finCount n I.minComp

noncomputable def cMinus {n : Nat} {Q : FinPoset n} (I : Ideal Q) : Nat :=
  finCount n I.maxElem

noncomputable def diffCount {n : Nat} {Q : FinPoset n} (I : Ideal Q) : Int :=
  (I.cPlus : Int) - (I.cMinus : Int)

def insert {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) (hx : I.minComp x) : Ideal Q where
  mem := fun y => I.mem y ∨ y = x
  down_closed := by
    intro u v hv huv
    rcases hv with hv | rfl
    · exact Or.inl (I.down_closed hv huv)
    · exact Or.inl (hx.2 u huv)

theorem rank_insert {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) (hx : I.minComp x) :
    (I.insert x hx).rank = I.rank + 1 :=
  finCount_insert hx.1

def downSet {n : Nat} (Q : FinPoset n) (x : Fin n) : Ideal Q where
  mem := fun y => Q.lt y x
  down_closed := fun hy h => Q.lt_trans h hy

theorem downSet_minComp {n : Nat} (Q : FinPoset n) (x : Fin n) :
    (downSet Q x).minComp x :=
  ⟨Q.lt_irrefl x, fun _ h => h⟩

theorem downSet_maxElem_iff {n : Nat} (Q : FinPoset n) (x z : Fin n) :
    (downSet Q x).maxElem z ↔ Q.Covers z x := by
  constructor
  · rintro ⟨hzx, hmax⟩
    exact ⟨hzx, fun w ⟨hzw, hwx⟩ => hmax w hwx hzw⟩
  · rintro ⟨hzx, hcov⟩
    exact ⟨hzx, fun w hwx hzw => hcov w ⟨hzw, hwx⟩⟩

def ASet {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) (y : Fin n) : Prop :=
  Q.Covers x y ∧ ∀ z, Q.lt z y → (I.mem z ∨ z = x)

def BSet {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) (z : Fin n) : Prop :=
  I.maxElem z ∧ Q.lt z x

theorem minComp_insert_iff {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) (hx : I.minComp x)
    (y : Fin n) :
    (I.insert x hx).minComp y ↔
      ((I.minComp y ∧ y ≠ x) ∨ I.ASet x y) := by
  constructor
  · rintro ⟨hny, hbelow⟩
    have hnyI : ¬ I.mem y := fun h => hny (Or.inl h)
    have hne : y ≠ x := fun h => hny (Or.inr h)
    by_cases hxy : Q.lt x y
    · right
      refine ⟨⟨hxy, fun w ⟨hxw, hwy⟩ => ?_⟩, hbelow⟩
      have hwI : I.mem w ∨ w = x := hbelow w hwy
      rcases hwI with hwI | hwx
      · exact hx.1 (I.down_closed hwI hxw)
      · exact Q.lt_irrefl x (hwx ▸ hxw)
    · left
      refine ⟨⟨hnyI, fun z hzy => ?_⟩, hne⟩
      rcases hbelow z hzy with hzI | hzx
      · exact hzI
      · exact absurd (hzx ▸ hzy) hxy
  · rintro (⟨hy, hne⟩ | ⟨⟨hxy, _⟩, hbelow⟩)
    · refine ⟨fun h => ?_, fun z hzy => Or.inl (hy.2 z hzy)⟩
      rcases h with h | hyx
      · exact hy.1 h
      · exact hne hyx
    · refine ⟨fun h => ?_, hbelow⟩
      rcases h with hyI | hyx
      · exact hx.1 (I.down_closed hyI hxy)
      · exact Q.lt_irrefl x (hyx ▸ hxy)

theorem minComp_disj_ASet {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) (hx : I.minComp x)
    (y : Fin n) : ¬ ((I.minComp y ∧ y ≠ x) ∧ I.ASet x y) := by
  rintro ⟨⟨hy, _⟩, ⟨⟨hxy, _⟩, _⟩⟩
  exact hx.1 (hy.2 x hxy)

theorem cPlus_insert {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) (hx : I.minComp x) :
    ((I.insert x hx).cPlus : Int) = (I.cPlus : Int) + (finCount n (I.ASet x) : Int) - 1 := by
  unfold cPlus
  have h1 : finCount n (I.insert x hx).minComp =
      finCount n (fun y => I.minComp y ∧ y ≠ x) + finCount n (I.ASet x) := by
    rw [finCount_congr (minComp_insert_iff I x hx)]
    exact finCount_disj_union (minComp_disj_ASet I x hx)
  have h2 : finCount n (fun y => I.minComp y ∧ y ≠ x) + 1 = finCount n I.minComp :=
    finCount_erase hx
  omega

theorem maxElem_insert_iff {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) (hx : I.minComp x)
    (z : Fin n) :
    (I.insert x hx).maxElem z ↔ ((I.maxElem z ∧ ¬ Q.lt z x) ∨ z = x) := by
  constructor
  · rintro ⟨hz, hmax⟩
    rcases hz with hzI | rfl
    · left
      refine ⟨⟨hzI, fun w hwI hzw => hmax w (Or.inl hwI) hzw⟩, fun hzx => hmax x (Or.inr rfl) hzx⟩
    · exact Or.inr rfl
  · rintro (⟨⟨hzI, hzmax⟩, hnzx⟩ | hzx)
    · refine ⟨Or.inl hzI, fun w hw => ?_⟩
      rcases hw with hwI | hwx
      · exact hzmax w hwI
      · exact hwx ▸ hnzx
    · refine ⟨Or.inr hzx, fun w hw hzw => ?_⟩
      rcases hw with hwI | hwx
      · exact hx.1 (I.down_closed hwI (hzx ▸ hzw))
      · subst hzx; subst hwx; exact Q.lt_irrefl _ hzw

theorem cMinus_insert {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) (hx : I.minComp x) :
    ((I.insert x hx).cMinus : Int) = (I.cMinus : Int) + 1 - (finCount n (I.BSet x) : Int) := by
  unfold cMinus
  have h1 : finCount n (I.insert x hx).maxElem =
      finCount n (fun z => I.maxElem z ∧ ¬ Q.lt z x) + 1 := by
    rw [finCount_congr (maxElem_insert_iff I x hx)]
    exact finCount_insert (fun h => hx.1 h.1.1)
  have h2 : finCount n (I.BSet x) + finCount n (fun z => I.maxElem z ∧ ¬ Q.lt z x) =
      finCount n I.maxElem :=
    nodupCount_add_compl (List.finRange n) I.maxElem (fun z => Q.lt z x)
  omega

/-- Exact covering-count step identity for J(Q). -/
theorem step_identity {n : Nat} {Q : FinPoset n} (I : Ideal Q) (x : Fin n) (hx : I.minComp x) :
    (I.insert x hx).diffCount - I.diffCount =
      (finCount n (I.ASet x) : Int) + (finCount n (I.BSet x) : Int) - 2 := by
  unfold diffCount
  have hp := cPlus_insert I x hx
  have hm := cMinus_insert I x hx
  omega

/-! ### Verification of Stanley's Axiom (S2) on J(Q) -/

def IdealCovers {n : Nat} {Q : FinPoset n} (I₁ I₂ : Ideal Q) : Prop :=
  (∀ x, I₁.mem x → I₂.mem x) ∧ I₂.rank = I₁.rank + 1

def interIdeal {n : Nat} {Q : FinPoset n} (I₁ I₂ : Ideal Q) : Ideal Q where
  mem := fun x => I₁.mem x ∧ I₂.mem x
  down_closed := fun h hlt => ⟨I₁.down_closed h.1 hlt, I₂.down_closed h.2 hlt⟩

def unionIdeal {n : Nat} {Q : FinPoset n} (I₁ I₂ : Ideal Q) : Ideal Q where
  mem := fun x => I₁.mem x ∨ I₂.mem x
  down_closed := fun h hlt => match h with
    | Or.inl h1 => Or.inl (I₁.down_closed h1 hlt)
    | Or.inr h2 => Or.inr (I₂.down_closed h2 hlt)

theorem ideal_modular_rank {n : Nat} {Q : FinPoset n} (I₁ I₂ : Ideal Q) :
    (unionIdeal I₁ I₂).rank + (interIdeal I₁ I₂).rank = I₁.rank + I₂.rank :=
  finCount_union_inter I₁.mem I₂.mem

theorem ideal_S2 {n : Nat} {Q : FinPoset n} (I₁ I₂ : Ideal Q) (hne : I₁ ≠ I₂) :
    ((∃ I₀ : Ideal Q, IdealCovers I₀ I₁ ∧ IdealCovers I₀ I₂) ↔
      (∃ I₃ : Ideal Q, IdealCovers I₁ I₃ ∧ IdealCovers I₂ I₃)) ∧
    (∀ I₀ I₀', IdealCovers I₀ I₁ → IdealCovers I₀ I₂ →
      IdealCovers I₀' I₁ → IdealCovers I₀' I₂ → I₀ = I₀') ∧
    (∀ I₃ I₃', IdealCovers I₁ I₃ → IdealCovers I₂ I₃ →
      IdealCovers I₁ I₃' → IdealCovers I₂ I₃' → I₃ = I₃') := by
  have hmod := ideal_modular_rank I₁ I₂
  have hnot_sub : ¬ (∀ x, I₁.mem x → I₂.mem x) ∨ ¬ (∀ x, I₂.mem x → I₁.mem x) := by
    by_cases h12 : ∀ x, I₁.mem x → I₂.mem x
    · right
      intro h21
      exact hne (ext (fun x => ⟨h12 x, h21 x⟩))
    · exact Or.inl h12
  have hinter_lt : (interIdeal I₁ I₂).rank < I₁.rank ∨ (interIdeal I₁ I₂).rank < I₂.rank := by
    rcases hnot_sub with h | h
    · have hex : ∃ x, I₁.mem x ∧ ¬ I₂.mem x := Classical.byContradiction fun hnone =>
        h (fun x hx => Classical.byContradiction fun hnx => hnone ⟨x, hx, hnx⟩)
      obtain ⟨x, hx1, hnx2⟩ := hex
      have her := finCount_erase hx1
      have hle' : (interIdeal I₁ I₂).rank ≤ finCount n (fun y => I₁.mem y ∧ y ≠ x) :=
        finCount_mono (fun y hy => ⟨hy.1, fun heq => hnx2 (heq ▸ hy.2)⟩)
      unfold Ideal.rank at *
      left; omega
    · have hex : ∃ x, I₂.mem x ∧ ¬ I₁.mem x := Classical.byContradiction fun hnone =>
        h (fun x hx => Classical.byContradiction fun hnx => hnone ⟨x, hx, hnx⟩)
      obtain ⟨x, hx2, hnx1⟩ := hex
      have her := finCount_erase hx2
      have hle' : (interIdeal I₁ I₂).rank ≤ finCount n (fun y => I₂.mem y ∧ y ≠ x) :=
        finCount_mono (fun y hy => ⟨hy.2, fun heq => hnx1 (heq ▸ hy.1)⟩)
      unfold Ideal.rank at *
      right; omega
  have hunion_gt : I₁.rank < (unionIdeal I₁ I₂).rank ∨ I₂.rank < (unionIdeal I₁ I₂).rank := by
    rcases hnot_sub with h | h
    · have hex : ∃ x, I₁.mem x ∧ ¬ I₂.mem x := Classical.byContradiction fun hnone =>
        h (fun x hx => Classical.byContradiction fun hnx => hnone ⟨x, hx, hnx⟩)
      obtain ⟨x, hx1, hnx2⟩ := hex
      have hins := finCount_insert hnx2
      have hle' : finCount n (fun y => I₂.mem y ∨ y = x) ≤ (unionIdeal I₁ I₂).rank :=
        finCount_mono (fun y hy => match hy with | Or.inl hy2 => Or.inr hy2 | Or.inr hxy => Or.inl (hxy ▸ hx1))
      unfold Ideal.rank at *
      right; omega
    · have hex : ∃ x, I₂.mem x ∧ ¬ I₁.mem x := Classical.byContradiction fun hnone =>
        h (fun x hx => Classical.byContradiction fun hnx => hnone ⟨x, hx, hnx⟩)
      obtain ⟨x, hx2, hnx1⟩ := hex
      have hins := finCount_insert hnx1
      have hle' : finCount n (fun y => I₁.mem y ∨ y = x) ≤ (unionIdeal I₁ I₂).rank :=
        finCount_mono (fun y hy => match hy with | Or.inl hy1 => Or.inl hy1 | Or.inr hxy => Or.inr (hxy ▸ hx2))
      unfold Ideal.rank at *
      left; omega
  have hinter_eq : ∀ {I₀ : Ideal Q}, IdealCovers I₀ I₁ → IdealCovers I₀ I₂ → I₀ = interIdeal I₁ I₂ := by
    intro I₀ h01 h02
    have hsub : ∀ x, I₀.mem x → (interIdeal I₁ I₂).mem x := fun x hx => ⟨h01.1 x hx, h02.1 x hx⟩
    have hle1 : (interIdeal I₁ I₂).rank ≤ I₁.rank := finCount_mono (fun _ h => h.1)
    have hle2 : (interIdeal I₁ I₂).rank ≤ I₂.rank := finCount_mono (fun _ h => h.2)
    have h0_le : I₀.rank ≤ (interIdeal I₁ I₂).rank := finCount_mono hsub
    have h01r : I₁.rank = I₀.rank + 1 := h01.2
    have h02r : I₂.rank = I₀.rank + 1 := h02.2
    have h0_eq : I₀.rank = (interIdeal I₁ I₂).rank := by
      rcases hinter_lt with h | h <;> omega
    apply ext
    intro x
    constructor
    · exact hsub x
    · intro hix
      exact Classical.byContradiction fun hnx => by
        have hins := finCount_insert hnx
        have hle : finCount n (fun y => I₀.mem y ∨ y = x) ≤ (interIdeal I₁ I₂).rank :=
          finCount_mono (fun y hy => match hy with | Or.inl hy0 => hsub y hy0 | Or.inr hyx => hyx ▸ hix)
        unfold Ideal.rank at h0_eq hle
        rw [hins] at hle
        omega
  have hunion_eq : ∀ {I₃ : Ideal Q}, IdealCovers I₁ I₃ → IdealCovers I₂ I₃ → I₃ = unionIdeal I₁ I₂ := by
    intro I₃ h13 h23
    have hsub : ∀ x, (unionIdeal I₁ I₂).mem x → I₃.mem x := fun x hx => match hx with
      | Or.inl h1 => h13.1 x h1
      | Or.inr h2 => h23.1 x h2
    have hle1 : I₁.rank ≤ (unionIdeal I₁ I₂).rank := finCount_mono (fun _ => Or.inl)
    have hle2 : I₂.rank ≤ (unionIdeal I₁ I₂).rank := finCount_mono (fun _ => Or.inr)
    have h_le3 : (unionIdeal I₁ I₂).rank ≤ I₃.rank := finCount_mono hsub
    have h13r : I₃.rank = I₁.rank + 1 := h13.2
    have h23r : I₃.rank = I₂.rank + 1 := h23.2
    have h_eq3 : (unionIdeal I₁ I₂).rank = I₃.rank := by
      rcases hunion_gt with h | h <;> omega
    apply ext
    intro x
    constructor
    · intro hx3
      exact Classical.byContradiction fun hnu => by
        have hins := finCount_insert hnu
        have hle : finCount n (fun y => (unionIdeal I₁ I₂).mem y ∨ y = x) ≤ I₃.rank :=
          finCount_mono (fun y hy => match hy with | Or.inl hyu => hsub y hyu | Or.inr hyx => hyx ▸ hx3)
        unfold Ideal.rank at h_eq3 hle
        rw [hins] at hle
        omega
    · exact hsub x
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨I₀, h01, h02⟩
    have heq := hinter_eq h01 h02
    subst heq
    have h01r : I₁.rank = (interIdeal I₁ I₂).rank + 1 := h01.2
    have h02r : I₂.rank = (interIdeal I₁ I₂).rank + 1 := h02.2
    refine ⟨unionIdeal I₁ I₂, ⟨fun _ => Or.inl, ?_⟩, ⟨fun _ => Or.inr, ?_⟩⟩ <;> omega
  · rintro ⟨I₃, h13, h23⟩
    have heq := hunion_eq h13 h23
    subst heq
    have h13r : (unionIdeal I₁ I₂).rank = I₁.rank + 1 := h13.2
    have h23r : (unionIdeal I₁ I₂).rank = I₂.rank + 1 := h23.2
    refine ⟨interIdeal I₁ I₂, ⟨fun _ h => h.1, ?_⟩, ⟨fun _ h => h.2, ?_⟩⟩ <;> omega
  · intro I₀ I₀' h01 h02 h01' h02'
    rw [hinter_eq h01 h02, hinter_eq h01' h02']
  · intro I₃ I₃' h13 h23 h13' h23'
    rw [hunion_eq h13 h23, hunion_eq h13' h23']

end Ideal

/-! ## 4. Finite Classification for Arithmetic-Progression r-Vectors (Full-Rank and Strict-Interior) -/

section FiniteClassification

def IsSeqDiff {n : Nat} (Q : FinPoset n) (r : Nat → Int) : Prop :=
  ∀ I : Ideal Q, I.diffCount = r I.rank

def IsSeqDiffInterior {n : Nat} (Q : FinPoset n) (r : Nat → Int) : Prop :=
  ∀ I : Ideal Q, I.rank < n → I.diffCount = r I.rank

def IsArithProg (r : Nat → Int) (r0 delta : Int) (bound : Nat) : Prop :=
  ∀ k, k ≤ bound → r k = r0 + (k : Int) * delta

theorem isSeqDiff_imp_interior {n : Nat} {Q : FinPoset n} {r : Nat → Int}
    (h : IsSeqDiff Q r) : IsSeqDiffInterior Q r :=
  fun I _ => h I

theorem isArithProg_mono_bound {r : Nat → Int} {r0 delta : Int} {b₁ b₂ : Nat}
    (h : IsArithProg r r0 delta b₂) (hle : b₁ ≤ b₂) : IsArithProg r r0 delta b₁ :=
  fun k hk => h k (Nat.le_trans hk hle)

def IsMinElem {n : Nat} (Q : FinPoset n) (x : Fin n) : Prop :=
  ∀ y, ¬ Q.lt y x

def IsMaxElem {n : Nat} (Q : FinPoset n) (x : Fin n) : Prop :=
  ∀ y, ¬ Q.lt x y

theorem minComp_empty_iff {n : Nat} (Q : FinPoset n) (x : Fin n) :
    (Ideal.empty Q).minComp x ↔ IsMinElem Q x := by
  constructor
  · intro h y hy
    exact h.2 y hy
  · intro h
    exact ⟨fun hf => hf, fun y hy => False.elim (h y hy)⟩

theorem maxElem_empty_iff {n : Nat} (Q : FinPoset n) (x : Fin n) :
    (Ideal.empty Q).maxElem x ↔ False :=
  ⟨fun h => h.1, False.elim⟩

theorem cPlus_empty {n : Nat} (Q : FinPoset n) :
    (Ideal.empty Q).cPlus = finCount n (IsMinElem Q) :=
  finCount_congr (minComp_empty_iff Q)

theorem cMinus_empty {n : Nat} (Q : FinPoset n) :
    (Ideal.empty Q).cMinus = 0 := by
  unfold Ideal.cMinus
  rw [finCount_congr (maxElem_empty_iff Q)]
  exact finCount_zero n

theorem diffCount_empty {n : Nat} (Q : FinPoset n) :
    (Ideal.empty Q).diffCount = (finCount n (IsMinElem Q) : Int) := by
  unfold Ideal.diffCount
  rw [cPlus_empty, cMinus_empty]
  omega

theorem minComp_full_iff {n : Nat} (Q : FinPoset n) (x : Fin n) :
    (Ideal.full Q).minComp x ↔ False :=
  ⟨fun h => h.1 trivial, False.elim⟩

theorem maxElem_full_iff {n : Nat} (Q : FinPoset n) (x : Fin n) :
    (Ideal.full Q).maxElem x ↔ IsMaxElem Q x := by
  constructor
  · intro h y hy
    exact h.2 y trivial hy
  · intro h
    exact ⟨trivial, fun y _ hy => h y hy⟩

theorem cPlus_full {n : Nat} (Q : FinPoset n) :
    (Ideal.full Q).cPlus = 0 := by
  unfold Ideal.cPlus
  rw [finCount_congr (minComp_full_iff Q)]
  exact finCount_zero n

theorem cMinus_full {n : Nat} (Q : FinPoset n) :
    (Ideal.full Q).cMinus = finCount n (IsMaxElem Q) :=
  finCount_congr (maxElem_full_iff Q)

theorem diffCount_full {n : Nat} (Q : FinPoset n) :
    (Ideal.full Q).diffCount = - (finCount n (IsMaxElem Q) : Int) := by
  unfold Ideal.diffCount
  rw [cPlus_full, cMinus_full]
  omega

theorem exists_minElem {n : Nat} (hn : 0 < n) (Q : FinPoset n) :
    ∃ x, IsMinElem Q x := by
  let x₀ : Fin n := ⟨0, hn⟩
  obtain ⟨m, _, hm⟩ := Q.exists_minimal_below x₀
  exact ⟨m, hm⟩

theorem exists_maxElem {n : Nat} (hn : 0 < n) (Q : FinPoset n) :
    ∃ x, IsMaxElem Q x := by
  let x₀ : Fin n := ⟨0, hn⟩
  obtain ⟨m, hm, hmmax⟩ := Q.exists_maximal_in (fun _ => True) ⟨x₀, trivial⟩
  exact ⟨m, fun y hy => hmmax y trivial hy⟩

theorem r0_eq_minCount {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 delta : Int} {b : Nat}
    (hsd : IsSeqDiffInterior Q r) (hn : 0 < n) (hap : IsArithProg r r0 delta b) :
    r0 = (finCount n (IsMinElem Q) : Int) ∧ 1 ≤ r0 := by
  have h0 : (Ideal.empty Q).diffCount = r (Ideal.empty Q).rank := by
    apply hsd
    rw [Ideal.rank_empty]
    exact hn
  rw [Ideal.rank_empty, hap 0 (Nat.zero_le b), diffCount_empty] at h0
  obtain ⟨x, hx⟩ := exists_minElem hn Q
  have hpos : 0 < finCount n (IsMinElem Q) := finCount_pos_iff.mpr ⟨x, hx⟩
  omega

/-- Lower bound Delta >= -2 under strict-interior AP (n >= 2) or full-rank AP (n >= 1). -/
theorem delta_ge_neg_two_interior {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 delta : Int}
    (hn : 2 ≤ n) (hsd : IsSeqDiffInterior Q r) (hap : IsArithProg r r0 delta (n - 1)) :
    -2 ≤ delta := by
  obtain ⟨x, hx⟩ := exists_minElem (by omega) Q
  have hxmc : (Ideal.empty Q).minComp x := (minComp_empty_iff Q x).mpr hx
  have hstep := Ideal.step_identity (Ideal.empty Q) x hxmc
  have h0 : (Ideal.empty Q).diffCount = r 0 := by
    simpa [Ideal.rank_empty] using hsd (Ideal.empty Q) (by rw [Ideal.rank_empty]; omega)
  have h1 : ((Ideal.empty Q).insert x hxmc).diffCount = r 1 := by
    have hr1 : ((Ideal.empty Q).insert x hxmc).rank = 1 := by
      rw [Ideal.rank_insert, Ideal.rank_empty]
    rw [← hr1]
    exact hsd _ (by omega)
  have hr0 := hap 0 (Nat.zero_le _)
  have hr1 := hap 1 (by omega)
  omega

theorem delta_ge_neg_two_full {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 delta : Int}
    (hn : 1 ≤ n) (hsd : IsSeqDiff Q r) (hap : IsArithProg r r0 delta n) :
    -2 ≤ delta := by
  obtain ⟨x, hx⟩ := exists_minElem hn Q
  have hxmc : (Ideal.empty Q).minComp x := (minComp_empty_iff Q x).mpr hx
  have hstep := Ideal.step_identity (Ideal.empty Q) x hxmc
  have h0 : (Ideal.empty Q).diffCount = r 0 := by
    simpa [Ideal.rank_empty] using hsd (Ideal.empty Q)
  have h1 : ((Ideal.empty Q).insert x hxmc).diffCount = r 1 := by
    have hr1 : ((Ideal.empty Q).insert x hxmc).rank = 1 := by
      rw [Ideal.rank_insert, Ideal.rank_empty]
    rw [← hr1]
    exact hsd _
  have hr0 := hap 0 (Nat.zero_le _)
  have hr1 := hap 1 hn
  omega

/-- Ideal Q \ {y} of rank n - 1 for y maximal in Q. -/
def deleteMaxIdeal {n : Nat} (Q : FinPoset n) (y : Fin n) (hy : IsMaxElem Q y) : Ideal Q where
  mem := fun x => x ≠ y
  down_closed := by
    intro u v hv huv h_eq
    subst h_eq
    exact hy v huv

theorem rank_deleteMaxIdeal {n : Nat} (Q : FinPoset n) (y : Fin n) (hy : IsMaxElem Q y) :
    (deleteMaxIdeal Q y hy).rank + 1 = n := by
  unfold Ideal.rank deleteMaxIdeal
  rw [finCount_ne y]
  have hpos : 0 < n := y.pos
  omega

theorem diffCount_deleteMaxIdeal_le_zero {n : Nat} (hn : 2 ≤ n) (Q : FinPoset n) (y : Fin n)
    (hy : IsMaxElem Q y) :
    (deleteMaxIdeal Q y hy).diffCount ≤ 0 := by
  have hcplus : (deleteMaxIdeal Q y hy).cPlus = 1 := by
    unfold Ideal.cPlus
    have hiff : ∀ x, (deleteMaxIdeal Q y hy).minComp x ↔ x = y := by
      intro x
      constructor
      · intro hx
        exact Classical.byContradiction fun hne => hx.1 hne
      · intro hxy
        rw [hxy]
        exact ⟨fun h => h rfl, fun z hzy hzeq => Q.lt_irrefl y (hzeq ▸ hzy)⟩
    rw [finCount_congr hiff]
    exact finCount_singleton y
  have hcminus : 1 ≤ (deleteMaxIdeal Q y hy).cMinus := by
    have hrank : (deleteMaxIdeal Q y hy).rank + 1 = n := rank_deleteMaxIdeal Q y hy
    have hpos : 0 < (deleteMaxIdeal Q y hy).rank := by omega
    obtain ⟨z, hz⟩ := finCount_pos_iff.mp hpos
    obtain ⟨m, hm, hmmax⟩ := Q.exists_maximal_in (deleteMaxIdeal Q y hy).mem ⟨z, hz⟩
    exact finCount_pos_iff.mpr ⟨m, hm, hmmax⟩
  unfold Ideal.diffCount
  omega

/-- Upper bound Delta < 0 under strict-interior AP (n >= 2) or full-rank AP (n >= 1). -/
theorem delta_lt_zero_interior {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 delta : Int}
    (hn : 2 ≤ n) (hsd : IsSeqDiffInterior Q r) (hap : IsArithProg r r0 delta (n - 1)) :
    delta < 0 := by
  obtain ⟨hr0_eq, hr0_pos⟩ := r0_eq_minCount hsd (by omega) hap
  obtain ⟨y, hy⟩ := exists_maxElem (by omega) Q
  have hrank : (deleteMaxIdeal Q y hy).rank = n - 1 := by
    have := rank_deleteMaxIdeal Q y hy
    omega
  have hdiff : (deleteMaxIdeal Q y hy).diffCount = r (n - 1) := by
    rw [← hrank]
    exact hsd (deleteMaxIdeal Q y hy) (by omega)
  have hle : (deleteMaxIdeal Q y hy).diffCount ≤ 0 := diffCount_deleteMaxIdeal_le_zero hn Q y hy
  have hapn := hap (n - 1) (Nat.le_refl _)
  have hmul : ((n - 1 : Nat) : Int) * delta < 0 := by omega
  have hpos_n : (0 : Int) < ((n - 1 : Nat) : Int) := by omega
  exact Classical.byContradiction fun hge => by
    have hnonneg : (0 : Int) ≤ delta := by omega
    have : (0 : Int) ≤ ((n - 1 : Nat) : Int) * delta := Int.mul_nonneg (by omega) hnonneg
    omega

theorem delta_lt_zero_full {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 delta : Int}
    (hn : 1 ≤ n) (hsd : IsSeqDiff Q r) (hap : IsArithProg r r0 delta n) :
    delta < 0 := by
  obtain ⟨hr0_eq, hr0_pos⟩ := r0_eq_minCount (isSeqDiff_imp_interior hsd) hn hap
  obtain ⟨y, hy⟩ := exists_maxElem hn Q
  have hfull : (Ideal.full Q).diffCount = r n := by
    simpa [Ideal.rank_full] using hsd (Ideal.full Q)
  have hneg : (Ideal.full Q).diffCount < 0 := by
    rw [diffCount_full]
    have hpos : 0 < finCount n (IsMaxElem Q) := finCount_pos_iff.mpr ⟨y, hy⟩
    omega
  have hapn := hap n (Nat.le_refl n)
  have hmul : (n : Int) * delta < 0 := by omega
  exact Classical.byContradiction fun hge => by
    have hnonneg : (0 : Int) ≤ delta := by omega
    have : (0 : Int) ≤ (n : Int) * delta := Int.mul_nonneg (by omega) hnonneg
    omega

theorem delta_two_values_interior {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 delta : Int}
    (hn : 2 ≤ n) (hsd : IsSeqDiffInterior Q r) (hap : IsArithProg r r0 delta (n - 1)) :
    delta = -2 ∨ delta = -1 := by
  have h1 := delta_ge_neg_two_interior hn hsd hap
  have h2 := delta_lt_zero_interior hn hsd hap
  omega

theorem delta_two_values_full {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 delta : Int}
    (hn : 1 ≤ n) (hsd : IsSeqDiff Q r) (hap : IsArithProg r r0 delta n) :
    delta = -2 ∨ delta = -1 := by
  have h1 := delta_ge_neg_two_full hn hsd hap
  have h2 := delta_lt_zero_full hn hsd hap
  omega

/-! ### Explicit Order Isomorphism Infrastructure -/

structure OrderIso (α β : Type) (le₁ : α → α → Prop) (le₂ : β → β → Prop) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_rel_iff : ∀ a₁ a₂, le₂ (toFun a₁) (toFun a₂) ↔ le₁ a₁ a₂

def IdealLe {n : Nat} {Q : FinPoset n} (I₁ I₂ : Ideal Q) : Prop :=
  ∀ x, I₁.mem x → I₂.mem x

def BoolVecLe (m : Nat) (f g : Fin m → Fin 2) : Prop :=
  ∀ i, (f i).val ≤ (g i).val

def Chain3VecLe (m : Nat) (f g : Fin m → Fin 3) : Prop :=
  ∀ i, (f i).val ≤ (g i).val

/-! ### Classification for Delta = -2 (Antichain / C_2^n) -/

def IsAntichain {n : Nat} (Q : FinPoset n) : Prop :=
  ∀ x y, ¬ Q.lt x y

theorem antichain_isSeqDiff {n : Nat} (Q : FinPoset n) (ha : IsAntichain Q) :
    IsSeqDiff Q (fun k => (n : Int) - 2 * (k : Int)) := by
  intro I
  have hmc : ∀ x, I.minComp x ↔ ¬ I.mem x := fun x =>
    ⟨fun h => h.1, fun h => ⟨h, fun y hy => False.elim (ha y x hy)⟩⟩
  have hmx : ∀ x, I.maxElem x ↔ I.mem x := fun x =>
    ⟨fun h => h.1, fun h => ⟨h, fun w _ hxw => ha x w hxw⟩⟩
  have hcplus : I.cPlus + I.rank = n := by
    unfold Ideal.cPlus Ideal.rank
    rw [finCount_congr hmc]
    have hadd := nodupCount_add_compl (List.finRange n) (fun _ => True) I.mem
    have ha' : finCount n (fun x => True ∧ I.mem x) = finCount n I.mem :=
      finCount_congr (fun _ => by simp)
    have hb' : finCount n (fun x => True ∧ ¬ I.mem x) = finCount n (fun x => ¬ I.mem x) :=
      finCount_congr (fun _ => by simp)
    have hc' : finCount n (fun _ : Fin n => True) = n := finCount_all (fun _ => trivial)
    change finCount n (fun x => True ∧ I.mem x) + finCount n (fun x => True ∧ ¬ I.mem x) =
      finCount n (fun _ => True) at hadd
    omega
  have hcminus : I.cMinus = I.rank := by
    unfold Ideal.cMinus Ideal.rank
    exact finCount_congr hmx
  unfold Ideal.diffCount
  dsimp only
  omega

noncomputable def antichainOrderIso {n : Nat} (Q : FinPoset n) (ha : IsAntichain Q) :
    OrderIso (Ideal Q) (Fin n → Fin 2) IdealLe (BoolVecLe n) where
  toFun I i := if I.mem i then ⟨1, by decide⟩ else ⟨0, by decide⟩
  invFun f :=
    { mem := fun i => (f i).val = 1
      down_closed := fun _ h => False.elim (ha _ _ h) }
  left_inv I := by
    apply Ideal.ext
    intro i
    by_cases hi : I.mem i <;> simp [hi]
  right_inv f := by
    funext i
    have hlt := (f i).isLt
    have hcases : (f i).val = 0 ∨ (f i).val = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
      exact Fin.ext h0.symm
    · simp [h1]
      exact Fin.ext h1.symm
  map_rel_iff I₁ I₂ := by
    constructor
    · intro h i hi1
      have hle := h i
      by_cases hi2 : I₂.mem i
      · exact hi2
      · simp [hi1, hi2] at hle
    · intro h i
      by_cases hi1 : I₁.mem i
      · have hi2 := h i hi1
        simp [hi1, hi2]
      · by_cases hi2 : I₂.mem i <;> simp [hi1, hi2]

theorem step_sum_eq_zero_of_interior {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 : Int}
    (hn : 2 ≤ n) (hsd : IsSeqDiffInterior Q r) (hap : IsArithProg r r0 (-2) (n - 1))
    (I : Ideal Q) (hIr : I.rank + 1 < n) (x : Fin n) (hx : I.minComp x) :
    finCount n (I.ASet x) = 0 ∧ finCount n (I.BSet x) = 0 := by
  have hstep := Ideal.step_identity I x hx
  have hI := hsd I (by omega)
  have hIx := hsd (I.insert x hx) (by rw [Ideal.rank_insert]; omega)
  have hr1 := hap I.rank (by omega)
  have hr2 := hap (I.rank + 1) (by omega)
  rw [Ideal.rank_insert] at hIx
  omega

theorem neg_two_implies_antichain_interior {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 : Int}
    (hn : 2 ≤ n) (hsd : IsSeqDiffInterior Q r) (hap : IsArithProg r r0 (-2) (n - 1)) :
    IsAntichain Q := by
  -- Step 1: Every x not maximal (i.e. with |downSet x| < n) satisfies Ideal.rank (downSet Q x) + 1 ≤ n - 1,
  -- Wait: if downSet Q x has rank = n - 1, then x is the unique maximal element of Q.
  -- First show: if x is NOT the unique maximal element (i.e. ∃ u, ¬ Q.le u x), then downSet Q x has rank ≤ n - 2.
  have hcov_of_not_top : ∀ x y : Fin n, (∃ u : Fin n, ¬ Q.le u x) → Q.Covers y x → False := by
    intro x y ⟨u, hnu⟩ hcov
    let I := Ideal.downSet Q x
    have hle : I.rank + 1 < n := by
      have h1 : finCount n (fun w => I.mem w ∨ w = x) = I.rank + 1 :=
        finCount_insert (Q.lt_irrefl x)
      have hne_u : u ≠ x := fun h => hnu (Or.inr h)
      have hnu_I : ¬ I.mem u := fun h => hnu (Or.inl h)
      have hle' : finCount n (fun w => I.mem w ∨ w = x) ≤ finCount n (fun w : Fin n => w ≠ u) :=
        finCount_mono (fun w hw => match hw with
          | Or.inl hwI => fun hwu => hnu_I (hwu ▸ hwI)
          | Or.inr hwx => fun hwu => hne_u (hwu.symm.trans hwx))
      have hnu_all : finCount n (fun w : Fin n => w ≠ u) = n - 1 := finCount_ne u
      omega
    have ⟨_, hB⟩ := step_sum_eq_zero_of_interior hn hsd hap I hle x (Ideal.downSet_minComp Q x)
    have hyB : I.BSet x y := ⟨(Ideal.downSet_maxElem_iff Q x y).mpr hcov, hcov.1⟩
    have hpos : 0 < finCount n (I.BSet x) := finCount_pos_iff.mpr ⟨y, hyB⟩
    omega
  -- Step 2: Check whether Q has a unique maximum element.
  by_cases htop : ∃ x : Fin n, ∀ u : Fin n, Q.le u x
  · obtain ⟨x, hxtop⟩ := htop
    have hno_lt_below : ∀ u v : Fin n, u ≠ x → v ≠ x → ¬ Q.lt u v := by
      intro u v hu hv huv
      obtain ⟨z, _, hcov⟩ := Q.exists_cover_below huv
      have hzx : z ≠ x := by
        intro hzx
        have hvx : Q.lt v x := match hxtop v with | Or.inl h => h | Or.inr h => absurd h hv
        exact Q.lt_irrefl x (Q.lt_trans (hzx ▸ hcov.1) hvx)
      exact hcov_of_not_top v z ⟨x, fun hxv => by
        rcases hxv with hxv | hxv
        · have hvx : Q.lt v x := match hxtop v with | Or.inl h => h | Or.inr h => absurd h hv
          exact Q.lt_irrefl x (Q.lt_trans hxv hvx)
        · exact hv hxv.symm⟩ hcov
    have hmin_iff : ∀ u : Fin n, IsMinElem Q u ↔ u ≠ x := by
      intro u
      constructor
      · intro hmin hueq
        have hpos : 0 < finCount n (fun w => w ≠ x) := by rw [finCount_ne x]; omega
        obtain ⟨v, hv⟩ := finCount_pos_iff.mp hpos
        have hvx : Q.lt v x := match hxtop v with | Or.inl h => h | Or.inr h => absurd h hv
        exact hmin v (hueq ▸ hvx)
      · intro hne w hw
        have hwx : w ≠ x := fun h => by
          have hux : Q.lt u x := match hxtop u with | Or.inl h => h | Or.inr h => absurd h hne
          exact Q.lt_irrefl x (Q.lt_trans (h ▸ hw) hux)
        exact hno_lt_below w u hwx hne hw
    have hr0 : r0 = ((n - 1 : Nat) : Int) := by
      obtain ⟨hr0_eq, _⟩ := r0_eq_minCount hsd (by omega) hap
      rw [finCount_congr hmin_iff, finCount_ne x] at hr0_eq
      exact hr0_eq
    have hxmax : IsMaxElem Q x := fun y hy => match hxtop y with
      | Or.inl hyx => Q.lt_irrefl x (Q.lt_trans hy hyx)
      | Or.inr hyx => Q.lt_irrefl x (hyx ▸ hy)
    have hIrank : (deleteMaxIdeal Q x hxmax).rank = n - 1 := by
      have := rank_deleteMaxIdeal Q x hxmax
      omega
    have hIcPlus : (deleteMaxIdeal Q x hxmax).cPlus = 1 := by
      unfold Ideal.cPlus
      have hiff : ∀ w, (deleteMaxIdeal Q x hxmax).minComp w ↔ w = x := fun w =>
        ⟨fun hw => Classical.byContradiction fun hne => hw.1 hne,
         fun h => by rw [h]; exact ⟨fun hxx => hxx rfl, fun z hzx hzeq => Q.lt_irrefl x (hzeq ▸ hzx)⟩⟩
      rw [finCount_congr hiff]
      exact finCount_singleton x
    have hIcMinus : (deleteMaxIdeal Q x hxmax).cMinus = n - 1 := by
      unfold Ideal.cMinus
      have hiff : ∀ w, (deleteMaxIdeal Q x hxmax).maxElem w ↔ w ≠ x := fun w =>
        ⟨fun hw => hw.1, fun hw => ⟨hw, fun z hz hzw => hno_lt_below w z hw hz hzw⟩⟩
      rw [finCount_congr hiff]
      exact finCount_ne x
    have hIdiff : (deleteMaxIdeal Q x hxmax).diffCount = r (n - 1) := by
      rw [← hIrank]
      exact hsd (deleteMaxIdeal Q x hxmax) (by omega)
    have hapn := hap (n - 1) (Nat.le_refl _)
    unfold Ideal.diffCount at hIdiff
    omega
  · -- No top element: for every x, ∃ u, ¬ Q.le u x.
    intro y x hyx
    obtain ⟨z, _, hcov⟩ := Q.exists_cover_below hyx
    have hnot : ∃ u, ¬ Q.le u x := Classical.byContradiction fun hnone =>
      htop ⟨x, fun u => Classical.byContradiction fun hnu => hnone ⟨u, hnu⟩⟩
    exact hcov_of_not_top x z hnot hcov

theorem neg_two_implies_antichain_full {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 delta : Int}
    (hn : 1 ≤ n) (hsd : IsSeqDiff Q r) (hap : IsArithProg r r0 delta n) (hdelta : delta = -2) :
    IsAntichain Q := by
  subst hdelta
  by_cases hn2 : 2 ≤ n
  · exact neg_two_implies_antichain_interior hn2 (isSeqDiff_imp_interior hsd) (isArithProg_mono_bound hap (by omega))
  · have hn1 : n = 1 := by omega
    intro x y hxy
    have hxyeq : x = y := Fin.ext (by omega)
    exact Q.lt_irrefl x (hxyeq ▸ hxy)

theorem delta_eq_neg_two_iff_interior {n : Nat} (hn : 2 ≤ n) (Q : FinPoset n) :
    (∃ r r0, IsSeqDiffInterior Q r ∧ IsArithProg r r0 (-2) (n - 1)) ↔ IsAntichain Q := by
  constructor
  · rintro ⟨r, r0, hsd, hap⟩
    exact neg_two_implies_antichain_interior hn hsd hap
  · intro ha
    refine ⟨fun k => (n : Int) - 2 * (k : Int), (n : Int),
      isSeqDiff_imp_interior (antichain_isSeqDiff Q ha), fun k _ => by dsimp only; omega⟩

theorem delta_eq_neg_two_iff_full {n : Nat} (hn : 1 ≤ n) (Q : FinPoset n) :
    (∃ r r0, IsSeqDiff Q r ∧ IsArithProg r r0 (-2) n) ↔ IsAntichain Q := by
  constructor
  · rintro ⟨r, r0, hsd, hap⟩
    exact neg_two_implies_antichain_full hn hsd hap rfl
  · intro ha
    refine ⟨fun k => (n : Int) - 2 * (k : Int), (n : Int),
      antichain_isSeqDiff Q ha, fun k _ => by dsimp only; omega⟩

/-! ### Classification for Delta = -1 (Disjoint Union of 2-Chains / C_3^m) -/

def IsDisjointTwoChains {n : Nat} (Q : FinPoset n) : Prop :=
  (∀ x : Fin n, finCount n (Q.covPlus x) + finCount n (Q.covMinus x) = 1) ∧
  (∀ x y : Fin n, Q.lt x y ↔ Q.Covers x y)

theorem twoChains_min_iff {n : Nat} {Q : FinPoset n} (h2 : IsDisjointTwoChains Q) (x : Fin n) :
    IsMinElem Q x ↔ finCount n (Q.covMinus x) = 0 := by
  constructor
  · intro hmin
    rw [finCount_eq_zero_iff]
    intro z hz
    exact hmin z hz.1
  · intro h0 y hy
    have hcov : Q.Covers y x := (h2.2 y x).mp hy
    rw [finCount_eq_zero_iff] at h0
    exact h0 y hcov

theorem twoChains_max_iff {n : Nat} {Q : FinPoset n} (h2 : IsDisjointTwoChains Q) (x : Fin n) :
    IsMaxElem Q x ↔ finCount n (Q.covPlus x) = 0 := by
  constructor
  · intro hmax
    rw [finCount_eq_zero_iff]
    intro y hy
    exact hmax y hy.1
  · intro h0 y hy
    have hcov : Q.Covers x y := (h2.2 x y).mp hy
    rw [finCount_eq_zero_iff] at h0
    exact h0 y hcov

theorem twoChains_step_neg_one {n : Nat} {Q : FinPoset n} (h2 : IsDisjointTwoChains Q)
    (I : Ideal Q) (x : Fin n) (hx : I.minComp x) :
    (I.insert x hx).diffCount - I.diffCount = -1 := by
  rw [Ideal.step_identity I x hx]
  have hsum := h2.1 x
  have hcases : (finCount n (Q.covPlus x) = 1 ∧ finCount n (Q.covMinus x) = 0) ∨
      (finCount n (Q.covPlus x) = 0 ∧ finCount n (Q.covMinus x) = 1) := by omega
  rcases hcases with ⟨hp1, hm0⟩ | ⟨hp0, hm1⟩
  · have hA : finCount n (I.ASet x) = 1 := by
      have hiff : ∀ y, I.ASet x y ↔ Q.covPlus x y := by
        intro y
        constructor
        · exact fun h => h.1
        · intro hcov
          refine ⟨hcov, fun z hzy => ?_⟩
          have hcovzy : Q.Covers z y := (h2.2 z y).mp hzy
          have hle1 : finCount n (Q.covMinus y) ≤ 1 := by
            have := h2.1 y
            omega
          have heq := (finCount_le_one_iff.mp hle1) z x hcovzy hcov
          exact Or.inr heq
      rw [finCount_congr hiff, hp1]
    have hB : finCount n (I.BSet x) = 0 := by
      rw [finCount_eq_zero_iff]
      intro z hz
      have hcov : Q.Covers z x := (h2.2 z x).mp hz.2
      rw [finCount_eq_zero_iff] at hm0
      exact hm0 z hcov
    omega
  · have hA : finCount n (I.ASet x) = 0 := by
      rw [finCount_eq_zero_iff]
      intro y hy
      rw [finCount_eq_zero_iff] at hp0
      exact hp0 y hy.1
    have hB : finCount n (I.BSet x) = 1 := by
      have hiff : ∀ z, I.BSet x z ↔ Q.covMinus x z := by
        intro z
        constructor
        · exact fun h => (h2.2 z x).mp h.2
        · intro hcov
          refine ⟨⟨hx.2 z hcov.1, fun w hwm hzw => ?_⟩, hcov.1⟩
          have hcovzw : Q.Covers z w := (h2.2 z w).mp hzw
          have hle1 : finCount n (Q.covPlus z) ≤ 1 := by
            have := h2.1 z
            omega
          have heq := (finCount_le_one_iff.mp hle1) w x hcovzw hcov
          exact hx.1 (heq ▸ hwm)
      rw [finCount_congr hiff, hm1]
    omega

theorem twoChains_diffCount_eq {n : Nat} {Q : FinPoset n} (h2 : IsDisjointTwoChains Q) :
    ∀ k (I : Ideal Q), I.rank = k →
      I.diffCount = (finCount n (IsMinElem Q) : Int) - (k : Int) := by
  intro k
  induction k with
  | zero =>
    intro I hk
    have hzero : ∀ x, ¬ I.mem x := finCount_eq_zero_iff.mp hk
    have heq : I = Ideal.empty Q := Ideal.ext (fun x => ⟨fun hx => False.elim (hzero x hx), False.elim⟩)
    rw [heq, diffCount_empty]
    omega
  | succ k ih =>
    intro I hk
    have hpos : 0 < I.rank := by omega
    obtain ⟨z, hz⟩ := finCount_pos_iff.mp hpos
    obtain ⟨m, hm, hmmax⟩ := Q.exists_maximal_in I.mem ⟨z, hz⟩
    let I' : Ideal Q :=
      { mem := fun w => I.mem w ∧ w ≠ m
        down_closed := fun hw huw => ⟨I.down_closed hw.1 huw, fun heq => hmmax _ hw.1 (heq ▸ huw)⟩ }
    have hm_mc : I'.minComp m :=
      ⟨fun h => h.2 rfl, fun y hym => ⟨I.down_closed hm hym, Q.lt_ne hym⟩⟩
    have hins : I'.insert m hm_mc = I := by
      apply Ideal.ext
      intro w
      constructor
      · rintro (⟨hw, _⟩ | rfl)
        · exact hw
        · exact hm
      · intro hw
        by_cases hwm : w = m
        · exact Or.inr hwm
        · exact Or.inl ⟨hw, hwm⟩
    have hr' : I'.rank = k := by
      have := Ideal.rank_insert I' m hm_mc
      rw [hins, hk] at this
      omega
    have hstep := twoChains_step_neg_one h2 I' m hm_mc
    rw [hins] at hstep
    have hih := ih I' hr'
    omega

theorem twoChains_isSeqDiff {n : Nat} (Q : FinPoset n) (h2 : IsDisjointTwoChains Q) :
    IsSeqDiff Q (fun k => (finCount n (IsMinElem Q) : Int) - (k : Int)) :=
  fun I => twoChains_diffCount_eq h2 I.rank I rfl

theorem twoChains_size_eq_double_min {n : Nat} {Q : FinPoset n} (h2 : IsDisjointTwoChains Q) :
    n = 2 * finCount n (IsMinElem Q) := by
  -- Construct bijection between IsMinElem Q and ¬ IsMinElem Q via the unique upper cover.
  have hex_top : ∀ x, IsMinElem Q x → ∃ y, Q.Covers x y := by
    intro x hxmin
    have h0 := (twoChains_min_iff h2 x).mp hxmin
    have h1 := h2.1 x
    have hpos : 0 < finCount n (Q.covPlus x) := by omega
    exact finCount_pos_iff.mp hpos
  have hex_bot : ∀ y, ¬ IsMinElem Q y → ∃ x, Q.Covers x y := by
    intro y hynmin
    have hne0 : finCount n (Q.covMinus y) ≠ 0 := fun h0 => hynmin ((twoChains_min_iff h2 y).mpr h0)
    have hpos : 0 < finCount n (Q.covMinus y) := by omega
    exact finCount_pos_iff.mp hpos
  let f : Fin n → Fin n := fun x =>
    if h : IsMinElem Q x then Classical.choose (hex_top x h) else x
  let g : Fin n → Fin n := fun y =>
    if h : ¬ IsMinElem Q y then Classical.choose (hex_bot y h) else y
  have hf_spec : ∀ x (hx : IsMinElem Q x), Q.Covers x (f x) ∧ ¬ IsMinElem Q (f x) := by
    intro x hx
    have hcov : Q.Covers x (f x) := by
      dsimp only [f]
      split
      · rename_i h'; exact Classical.choose_spec (hex_top x h')
      · rename_i h'; exact absurd hx h'
    refine ⟨hcov, fun hmin => hmin x hcov.1⟩
  have hf_inj : ∀ x₁ x₂, IsMinElem Q x₁ → IsMinElem Q x₂ → f x₁ = f x₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ heq
    have hc1 := (hf_spec x₁ hx₁).1
    have hc2 := (hf_spec x₂ hx₂).1
    rw [← heq] at hc2
    have hle1 : finCount n (Q.covMinus (f x₁)) ≤ 1 := by
      have := h2.1 (f x₁)
      omega
    exact (finCount_le_one_iff.mp hle1) x₁ x₂ hc1 hc2
  have hg_spec : ∀ y (hy : ¬ IsMinElem Q y), Q.Covers (g y) y ∧ IsMinElem Q (g y) := by
    intro y hy
    have hcov : Q.Covers (g y) y := by
      dsimp only [g]
      split
      · rename_i h'; exact Classical.choose_spec (hex_bot y h')
      · rename_i h'; exact absurd hy h'
    refine ⟨hcov, ?_⟩
    rw [twoChains_min_iff h2]
    have hle1 : 1 ≤ finCount n (Q.covPlus (g y)) := finCount_pos_iff.mpr ⟨y, hcov⟩
    have := h2.1 (g y)
    omega
  have hg_inj : ∀ y₁ y₂, ¬ IsMinElem Q y₁ → ¬ IsMinElem Q y₂ → g y₁ = g y₂ → y₁ = y₂ := by
    intro y₁ y₂ hy₁ hy₂ heq
    have hc1 := (hg_spec y₁ hy₁).1
    have hc2 := (hg_spec y₂ hy₂).1
    rw [← heq] at hc2
    have hle1 : finCount n (Q.covPlus (g y₁)) ≤ 1 := by
      have := h2.1 (g y₁)
      omega
    exact (finCount_le_one_iff.mp hle1) y₁ y₂ hc1 hc2
  have hle_a : finCount n (IsMinElem Q) ≤ finCount n (fun y => ¬ IsMinElem Q y) :=
    finCount_le_of_inj f (fun x hx => (hf_spec x hx).2) hf_inj
  have hle_b : finCount n (fun y => ¬ IsMinElem Q y) ≤ finCount n (IsMinElem Q) :=
    finCount_le_of_inj g (fun y hy => (hg_spec y hy).2) hg_inj
  have hadd := nodupCount_add_compl (List.finRange n) (fun _ => True) (IsMinElem Q)
  have h1 : finCount n (fun x => True ∧ IsMinElem Q x) = finCount n (IsMinElem Q) :=
    finCount_congr (fun _ => by simp)
  have h2' : finCount n (fun x => True ∧ ¬ IsMinElem Q x) = finCount n (fun x => ¬ IsMinElem Q x) :=
    finCount_congr (fun _ => by simp)
  have h3 : finCount n (fun _ : Fin n => True) = n := finCount_all (fun _ => trivial)
  change finCount n (fun x => True ∧ IsMinElem Q x) +
      finCount n (fun x => True ∧ ¬ IsMinElem Q x) = finCount n (fun _ => True) at hadd
  omega

/-- Explicit order isomorphism J(Q) ≃ C_3^m when Q is a disjoint union of m 2-chains. -/
noncomputable def twoChainsOrderIso {n : Nat} (Q : FinPoset n) (h2 : IsDisjointTwoChains Q) :
    OrderIso (Ideal Q) (Fin ((List.finRange n).filter (fun x => decide (IsMinElem Q x))).length → Fin 3)
      IdealLe (Chain3VecLe _) := by
  let minList := (List.finRange n).filter (fun x => decide (IsMinElem Q x))
  let m := minList.length
  have hex_top : ∀ x, IsMinElem Q x → ∃ y, Q.Covers x y := by
    intro x hxmin
    have h0 := (twoChains_min_iff h2 x).mp hxmin
    have h1 := h2.1 x
    have hpos : 0 < finCount n (Q.covPlus x) := by omega
    exact finCount_pos_iff.mp hpos
  let topOf : ∀ x, IsMinElem Q x → Fin n := fun x hx => Classical.choose (hex_top x hx)
  have htopOf_cov : ∀ x hx, Q.Covers x (topOf x hx) := fun x hx => Classical.choose_spec (hex_top x hx)
  have hminList_mem : ∀ {x}, x ∈ minList ↔ IsMinElem Q x := by
    intro x
    simp [minList, List.mem_filter, List.mem_finRange]
  have hminList_nodup : minList.Nodup := (List.nodup_finRange n).filter _
  have hi_min : ∀ i : Fin m, IsMinElem Q minList[i] := fun i =>
    hminList_mem.mp (List.getElem_mem i.isLt)
  have hi_inj : ∀ i j : Fin m, minList[i] = minList[j] → i = j := by
    intro i j heq
    exact Fin.ext (nodup_getElem_inj hminList_nodup i.isLt j.isLt heq)
  have htop_inj : ∀ i j : Fin m,
      topOf minList[i] (hi_min i) = topOf minList[j] (hi_min j) → i = j := by
    intro i j heq
    have hc1 := htopOf_cov minList[i] (hi_min i)
    have hc2 := htopOf_cov minList[j] (hi_min j)
    rw [← heq] at hc2
    have hle1 : finCount n (Q.covMinus (topOf minList[i] (hi_min i))) ≤ 1 := by
      have := h2.1 (topOf minList[i] (hi_min i))
      omega
    have hmin_eq := (finCount_le_one_iff.mp hle1) minList[i] minList[j] hc1 hc2
    exact hi_inj i j hmin_eq
  have htop_not_min : ∀ i : Fin m, ¬ IsMinElem Q (topOf minList[i] (hi_min i)) := by
    intro i hmin
    exact hmin minList[i] (htopOf_cov minList[i] (hi_min i)).1
  have hdecomp : ∀ z : Fin n,
      (∃ i : Fin m, minList[i] = z) ∨ (∃ i : Fin m, topOf minList[i] (hi_min i) = z) := by
    intro z
    by_cases hz : IsMinElem Q z
    · left
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hminList_mem.mpr hz)
      exact ⟨⟨k, hk⟩, hget⟩
    · right
      have hne0 : finCount n (Q.covMinus z) ≠ 0 := fun h0 => hz ((twoChains_min_iff h2 z).mpr h0)
      have hpos : 0 < finCount n (Q.covMinus z) := by omega
      obtain ⟨x, hx⟩ := finCount_pos_iff.mp hpos
      have hxmin : IsMinElem Q x := by
        rw [twoChains_min_iff h2]
        have h1 := h2.1 x
        have hpos' : 0 < finCount n (Q.covPlus x) := finCount_pos_iff.mpr ⟨z, hx⟩
        omega
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hminList_mem.mpr hxmin)
      let i : Fin m := ⟨k, hk⟩
      have hcov_i : Q.Covers minList[i] (topOf minList[i] (hi_min i)) := htopOf_cov _ (hi_min i)
      have hcov_x : Q.Covers minList[i] z := by
        have hx' : Q.Covers x z := hx
        have heq : minList[i] = x := hget
        rw [heq]
        exact hx'
      have hle1 : finCount n (Q.covPlus minList[i]) ≤ 1 := by
        have := h2.1 minList[i]
        omega
      exact ⟨i, (finCount_le_one_iff.mp hle1) _ z hcov_i hcov_x⟩
  let toFun : Ideal Q → (Fin m → Fin 3) := fun I i =>
    if I.mem (topOf minList[i] (hi_min i)) then ⟨2, by decide⟩
    else if I.mem minList[i] then ⟨1, by decide⟩
    else ⟨0, by decide⟩
  have htoFun_two : ∀ I i, (toFun I i).val = 2 ↔ I.mem (topOf minList[i] (hi_min i)) := by
    intro I i
    dsimp only [toFun]
    split
    · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
    · rename_i h
      split
      · exact ⟨fun heq => by simp at heq, fun ht => absurd ht h⟩
      · exact ⟨fun heq => by simp at heq, fun ht => absurd ht h⟩
  have htoFun_one : ∀ I i, 1 ≤ (toFun I i).val ↔ I.mem minList[i] := by
    intro I i
    dsimp only [toFun]
    split
    · rename_i ht
      exact ⟨fun _ => I.down_closed ht (htopOf_cov minList[i] (hi_min i)).1, fun _ => by simp⟩
    · split
      · rename_i hm; exact ⟨fun _ => hm, fun _ => by simp⟩
      · rename_i hnm; exact ⟨fun h => by simp at h, fun hm => absurd hm hnm⟩
  let invFun : (Fin m → Fin 3) → Ideal Q := fun f =>
    { mem := fun z =>
        (∃ i : Fin m, minList[i] = z ∧ 1 ≤ (f i).val) ∨
        (∃ i : Fin m, topOf minList[i] (hi_min i) = z ∧ (f i).val = 2)
      down_closed := by
        intro u v hv huv
        have hcov : Q.Covers u v := (h2.2 u v).mp huv
        rcases hv with ⟨i, rfl, _⟩ | ⟨i, htop_eq, _⟩
        · exact absurd huv (hi_min i u)
        · left
          have hc := htopOf_cov minList[i] (hi_min i)
          have hle1 : finCount n (Q.covMinus (topOf minList[i] (hi_min i))) ≤ 1 := by
            have := h2.1 (topOf minList[i] (hi_min i))
            omega
          have hcov' : Q.Covers u (topOf minList[i] (hi_min i)) := htop_eq ▸ hcov
          have hueq := (finCount_le_one_iff.mp hle1) u minList[i] hcov' hc
          exact ⟨i, hueq.symm, by omega⟩ }
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun I => by
        apply Ideal.ext
        intro z
        constructor
        · intro hz
          rcases hz with ⟨i, rfl, hfi⟩ | ⟨i, rfl, hfi⟩
          · exact (htoFun_one I i).mp hfi
          · exact (htoFun_two I i).mp hfi
        · intro hz
          rcases hdecomp z with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact Or.inl ⟨i, rfl, (htoFun_one I i).mpr hz⟩
          · exact Or.inr ⟨i, rfl, (htoFun_two I i).mpr hz⟩
      right_inv := fun f => by
        funext i
        have hlt := (f i).isLt
        have hcases : (f i).val = 0 ∨ (f i).val = 1 ∨ (f i).val = 2 := by omega
        have hmem_min : (invFun f).mem minList[i] ↔ 1 ≤ (f i).val := by
          constructor
          · rintro (⟨j, heq, hfj⟩ | ⟨j, heq, _⟩)
            · rw [hi_inj j i heq] at hfj; exact hfj
            · exact absurd (heq.symm ▸ hi_min i) (htop_not_min j)
          · intro h1; exact Or.inl ⟨i, rfl, h1⟩
        have hmem_top : (invFun f).mem (topOf minList[i] (hi_min i)) ↔ (f i).val = 2 := by
          constructor
          · rintro (⟨j, heq, _⟩ | ⟨j, heq, hfj⟩)
            · exact absurd (heq ▸ hi_min j) (htop_not_min i)
            · rw [htop_inj j i heq] at hfj; exact hfj
          · intro h2v; exact Or.inr ⟨i, rfl, h2v⟩
        have h2iff := (htoFun_two (invFun f) i).trans hmem_top
        have h1iff := (htoFun_one (invFun f) i).trans hmem_min
        have hlt2 := (toFun (invFun f) i).isLt
        apply Fin.ext
        omega
      map_rel_iff := fun I₁ I₂ => by
        constructor
        · intro hle z hz1
          rcases hdecomp z with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact (htoFun_one I₂ i).mp (Nat.le_trans ((htoFun_one I₁ i).mpr hz1) (hle i))
          · have h2eq := (htoFun_two I₁ i).mpr hz1
            have hle_i := hle i
            have hlt_i := (toFun I₂ i).isLt
            exact (htoFun_two I₂ i).mp (by omega)
        · intro hsub i
          have hlt1 := (toFun I₁ i).isLt
          have h1 := (htoFun_one I₁ i)
          have h2_1 := (htoFun_two I₁ i)
          have h2' := (htoFun_one I₂ i)
          have h2_2 := (htoFun_two I₂ i)
          have hdown1 : I₁.mem (topOf minList[i] (hi_min i)) → I₁.mem minList[i] :=
            fun ht => I₁.down_closed ht (htopOf_cov minList[i] (hi_min i)).1
          have hdown2 : I₂.mem (topOf minList[i] (hi_min i)) → I₂.mem minList[i] :=
            fun ht => I₂.down_closed ht (htopOf_cov minList[i] (hi_min i)).1
          by_cases ht1 : I₁.mem (topOf minList[i] (hi_min i))
          · have ht2 := hsub _ ht1
            have := h2_1.mpr ht1
            have := h2_2.mpr ht2
            omega
          · by_cases hm1 : I₁.mem minList[i]
            · have hm2 := hsub _ hm1
              have := h1.mpr hm1
              have := h2'.mpr hm2
              have : (toFun I₁ i).val ≠ 2 := fun heq => ht1 (h2_1.mp heq)
              omega
            · have : ¬ (1 ≤ (toFun I₁ i).val) := fun h => hm1 (h1.mp h)
              omega }

theorem step_sum_eq_one_of_interior {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 : Int}
    (hn : 2 ≤ n) (hsd : IsSeqDiffInterior Q r) (hap : IsArithProg r r0 (-1) (n - 1))
    (I : Ideal Q) (hIr : I.rank + 1 < n) (x : Fin n) (hx : I.minComp x) :
    finCount n (I.ASet x) + finCount n (I.BSet x) = 1 := by
  have hstep := Ideal.step_identity I x hx
  have hI := hsd I (by omega)
  have hIx := hsd (I.insert x hx) (by rw [Ideal.rank_insert]; omega)
  have hr1 := hap I.rank (by omega)
  have hr2 := hap (I.rank + 1) (by omega)
  rw [Ideal.rank_insert] at hIx
  omega

theorem downSet_rank_lt_of_not_le {n : Nat} (Q : FinPoset n) {x u : Fin n} (hnu : ¬ Q.le u x) :
    (Ideal.downSet Q x).rank + 1 < n := by
  have h1 : finCount n (fun w => (Ideal.downSet Q x).mem w ∨ w = x) =
      (Ideal.downSet Q x).rank + 1 := finCount_insert (Q.lt_irrefl x)
  have hne_u : u ≠ x := fun h => hnu (Or.inr h)
  have hnu_I : ¬ (Ideal.downSet Q x).mem u := fun h => hnu (Or.inl h)
  have hle' : finCount n (fun w => (Ideal.downSet Q x).mem w ∨ w = x) ≤
      finCount n (fun w : Fin n => w ≠ u) :=
    finCount_mono (fun w hw => match hw with
      | Or.inl hwI => fun hwu => hnu_I (hwu ▸ hwI)
      | Or.inr hwx => fun hwu => hne_u (hwu.symm.trans hwx))
  have hnu_all := finCount_ne u
  have hpos : 0 < n := u.pos
  omega

theorem neg_one_implies_twoChains_interior {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 : Int}
    (hn : 2 ≤ n) (hsd : IsSeqDiffInterior Q r) (hap : IsArithProg r r0 (-1) (n - 1)) :
    IsDisjointTwoChains Q := by
  have hcov_minus_le_one : ∀ x : Fin n, (∃ u : Fin n, ¬ Q.le u x) →
      finCount n (Q.covMinus x) ≤ 1 := by
    intro x ⟨u, hnu⟩
    have hlt := downSet_rank_lt_of_not_le Q hnu
    have hsum := step_sum_eq_one_of_interior hn hsd hap (Ideal.downSet Q x) hlt x
      (Ideal.downSet_minComp Q x)
    have hBeq : finCount n ((Ideal.downSet Q x).BSet x) = finCount n (Q.covMinus x) := by
      apply finCount_congr
      intro z
      constructor
      · intro hz
        exact (Ideal.downSet_maxElem_iff Q x z).mp hz.1
      · intro hcov
        exact ⟨(Ideal.downSet_maxElem_iff Q x z).mpr hcov, hcov.1⟩
    omega
  have hcov_in_ASet : ∀ x y : Fin n, (∃ u : Fin n, ¬ Q.le u y) →
      Q.Covers x y → (Ideal.downSet Q x).ASet x y := by
    intro x y huy hcov
    refine ⟨hcov, fun z hzy => ?_⟩
    obtain ⟨w, hzw, hwcov⟩ := Q.exists_cover_below hzy
    have hle1 := hcov_minus_le_one y huy
    have hweq : w = x := (finCount_le_one_iff.mp hle1) w x hwcov hcov
    rw [hweq] at hzw
    exact hzw
  by_cases htop : ∃ x : Fin n, ∀ u : Fin n, Q.le u x
  · obtain ⟨x, hxtop⟩ := htop
    by_cases hn2 : n = 2
    · have hpos_ne : 0 < finCount n (fun w => w ≠ x) := by rw [finCount_ne x]; omega
      obtain ⟨u, hu_ne⟩ := finCount_pos_iff.mp hpos_ne
      have hux : Q.lt u x := match hxtop u with | Or.inl h => h | Or.inr h => absurd h hu_ne
      have heq_u_or_x : ∀ z : Fin n, z = u ∨ z = x := by
        intro z
        by_cases hzx : z = x
        · exact Or.inr hzx
        · left
          have h1 : finCount n (fun w => w ≠ x) ≤ 1 := by rw [finCount_ne x]; omega
          exact (finCount_le_one_iff.mp h1) z u hzx hu_ne
      have hlt_iff : ∀ a b : Fin n, Q.lt a b ↔ a = u ∧ b = x := by
        intro a b
        constructor
        · intro hab
          rcases heq_u_or_x a with ha | ha <;> rcases heq_u_or_x b with hb | hb
          · rw [ha, hb] at hab; exact absurd hab (Q.lt_irrefl u)
          · exact ⟨ha, hb⟩
          · rw [ha, hb] at hab; exact absurd (Q.lt_trans hab hux) (Q.lt_irrefl x)
          · rw [ha, hb] at hab; exact absurd hab (Q.lt_irrefl x)
        · rintro ⟨ha, hb⟩; rw [ha, hb]; exact hux
      have hcov_iff : ∀ a b : Fin n, Q.Covers a b ↔ a = u ∧ b = x := by
        intro a b
        constructor
        · intro hc; exact (hlt_iff a b).mp hc.1
        · rintro ⟨ha, hb⟩
          rw [ha, hb]
          refine ⟨hux, fun z ⟨huz, hzx⟩ => ?_⟩
          rcases heq_u_or_x z with hz | hz
          · rw [hz] at huz; exact Q.lt_irrefl u huz
          · rw [hz] at hzx; exact Q.lt_irrefl x hzx
      refine ⟨fun z => ?_, fun a b => (hlt_iff a b).trans (hcov_iff a b).symm⟩
      rcases heq_u_or_x z with hz | hz
      · rw [hz]
        have hp : finCount n (Q.covPlus u) = 1 := by
          have hp_eq : finCount n (Q.covPlus u) = finCount n (fun b => b = x) :=
            finCount_congr (fun b => (hcov_iff u b).trans (by simp))
          rw [hp_eq, finCount_singleton x]
        have hm : finCount n (Q.covMinus u) = 0 := by
          rw [finCount_eq_zero_iff]
          intro a ha
          have := (hcov_iff a u).mp ha
          exact hu_ne this.2
        omega
      · rw [hz]
        have hp : finCount n (Q.covPlus x) = 0 := by
          rw [finCount_eq_zero_iff]
          intro b hb
          have := (hcov_iff x b).mp hb
          exact hu_ne this.1.symm
        have hm : finCount n (Q.covMinus x) = 1 := by
          have hm_eq : finCount n (Q.covMinus x) = finCount n (fun a => a = u) :=
            finCount_congr (fun a => (hcov_iff a x).trans (by simp))
          rw [hm_eq, finCount_singleton u]
        omega
    · exfalso
      have hn3 : 3 ≤ n := by omega
      have hnot_top_of_ne : ∀ z : Fin n, z ≠ x → ∃ u : Fin n, ¬ Q.le u z := by
        intro z hzne
        refine ⟨x, fun hxz => ?_⟩
        have hzx : Q.lt z x := match hxtop z with | Or.inl h => h | Or.inr h => absurd h hzne
        rcases hxz with hxz | hxz
        · exact Q.lt_irrefl x (Q.lt_trans hxz hzx)
        · exact hzne hxz.symm
      have hsum_ne : ∀ z : Fin n, z ≠ x →
          finCount n ((Ideal.downSet Q z).ASet z) + finCount n (Q.covMinus z) = 1 := by
        intro z hzne
        have hlt := downSet_rank_lt_of_not_le Q (Classical.choose_spec (hnot_top_of_ne z hzne))
        have hsum := step_sum_eq_one_of_interior hn hsd hap (Ideal.downSet Q z) hlt z
          (Ideal.downSet_minComp Q z)
        have hBeq : finCount n ((Ideal.downSet Q z).BSet z) = finCount n (Q.covMinus z) :=
          finCount_congr (fun w => ⟨fun hw => (Ideal.downSet_maxElem_iff Q z w).mp hw.1,
            fun hcov => ⟨(Ideal.downSet_maxElem_iff Q z w).mpr hcov, hcov.1⟩⟩)
        omega
      have hno_mid : ∀ z w : Fin n, z ≠ x → w ≠ x → Q.Covers z w → IsMinElem Q z := by
        intro z w hzne hwne hcov u huz
        obtain ⟨u', _, hcov_u⟩ := Q.exists_cover_below huz
        have hwA : (Ideal.downSet Q z).ASet z w := hcov_in_ASet z w (hnot_top_of_ne w hwne) hcov
        have hsum := hsum_ne z hzne
        have hp : 1 ≤ finCount n ((Ideal.downSet Q z).ASet z) := finCount_pos_iff.mpr ⟨w, hwA⟩
        have hm : 1 ≤ finCount n (Q.covMinus z) := finCount_pos_iff.mpr ⟨u', hcov_u⟩
        omega
      let SubMax : Fin n → Prop := fun z => z ≠ x ∧ ∀ w, w ≠ x → ¬ Q.lt z w
      let TwoTop : Fin n → Prop := fun z => z ≠ x ∧ ¬ IsMinElem Q z
      let Iso : Fin n → Prop := fun z => z ≠ x ∧ IsMinElem Q z ∧ ∀ w, w ≠ x → ¬ Q.lt z w
      have htwo_sub : ∀ z, TwoTop z → SubMax z := by
        rintro z ⟨hzne, hznmin⟩
        refine ⟨hzne, fun w hwne hzw => ?_⟩
        obtain ⟨w', hzw', hw'w⟩ := Q.exists_cover_above hzw
        have hw'ne : w' ≠ x := by
          intro hwx
          rcases hw'w with hxw | hxw
          · have hwx' : Q.lt w x := match hxtop w with | Or.inl h => h | Or.inr h => absurd h hwne
            exact Q.lt_irrefl x (Q.lt_trans (hwx ▸ hxw) hwx')
          · exact hwne (hxw.symm.trans hwx)
        exact hznmin (hno_mid z w' hzne hw'ne hzw')
      have hsub_iff : ∀ z, SubMax z ↔ TwoTop z ∨ Iso z := by
        intro z
        constructor
        · rintro ⟨hzne, hzmax⟩
          by_cases hmin : IsMinElem Q z
          · exact Or.inr ⟨hzne, hmin, hzmax⟩
          · exact Or.inl ⟨hzne, hmin⟩
        · rintro (ht | ⟨hzne, _, hzmax⟩)
          · exact htwo_sub z ht
          · exact ⟨hzne, hzmax⟩
      have hsub_count : finCount n SubMax = finCount n TwoTop + finCount n Iso := by
        rw [finCount_congr hsub_iff]
        exact finCount_disj_union (fun z ⟨ht, hi⟩ => ht.2 hi.2.1)
      have hx_not_min : ¬ IsMinElem Q x := by
        intro hmin
        have hpos_ne : 0 < finCount n (fun w => w ≠ x) := by rw [finCount_ne x]; omega
        obtain ⟨y, hy_ne⟩ := finCount_pos_iff.mp hpos_ne
        have hyx : Q.lt y x := match hxtop y with | Or.inl h => h | Or.inr h => absurd h hy_ne
        exact hmin y hyx
      have hne_split : n - 1 = finCount n (IsMinElem Q) + finCount n TwoTop := by
        have h1 := finCount_ne x
        have h2' := nodupCount_add_compl (List.finRange n) (fun z => z ≠ x) (IsMinElem Q)
        have ha : finCount n (fun z => z ≠ x ∧ IsMinElem Q z) = finCount n (IsMinElem Q) :=
          finCount_congr (fun z => ⟨fun h => h.2, fun h => ⟨fun hzx => hx_not_min (hzx ▸ h), h⟩⟩)
        change finCount n (fun z => z ≠ x ∧ IsMinElem Q z) + finCount n TwoTop =
          finCount n (fun z => z ≠ x) at h2'
        omega
      have htwo_eq_min_noniso : finCount n TwoTop = finCount n (fun u => IsMinElem Q u ∧ ¬ Iso u) := by
        have hex_u : ∀ z, TwoTop z → ∃ u, Q.Covers u z ∧ IsMinElem Q u ∧ ¬ Iso u := by
          rintro z ⟨hzne, hznmin⟩
          have hex_lt : ∃ u₀, Q.lt u₀ z := Classical.byContradiction fun hnone =>
            hznmin (fun u₀ hu₀ => hnone ⟨u₀, hu₀⟩)
          obtain ⟨u₀, hu₀z⟩ := hex_lt
          obtain ⟨u, _, hcov⟩ := Q.exists_cover_below hu₀z
          have hune : u ≠ x := fun hux => by
            have hzx : Q.lt z x := match hxtop z with | Or.inl h => h | Or.inr h => absurd h hzne
            exact Q.lt_irrefl x (Q.lt_trans (hux ▸ hcov.1) hzx)
          have humin := hno_mid u z hune hzne hcov
          have huniso : ¬ Iso u := fun hi => hi.2.2 z hzne hcov.1
          exact ⟨u, hcov, humin, huniso⟩
        let f : Fin n → Fin n := fun z =>
          if h : TwoTop z then Classical.choose (hex_u z h) else z
        have hf_spec : ∀ z (hz : TwoTop z),
            Q.Covers (f z) z ∧ IsMinElem Q (f z) ∧ ¬ Iso (f z) := by
          intro z hz
          dsimp only [f]
          split
          · rename_i h'; exact Classical.choose_spec (hex_u z h')
          · rename_i h'; exact absurd hz h'
        have hf_inj : ∀ z₁ z₂, TwoTop z₁ → TwoTop z₂ → f z₁ = f z₂ → z₁ = z₂ := by
          intro z₁ z₂ hz₁ hz₂ heq
          have hc1 := (hf_spec z₁ hz₁).1
          have hc2 := (hf_spec z₂ hz₂).1
          have hune : f z₁ ≠ x := fun h => hx_not_min (h ▸ (hf_spec z₁ hz₁).2.1)
          have hA1 : (Ideal.downSet Q (f z₁)).ASet (f z₁) z₁ :=
            hcov_in_ASet (f z₁) z₁ (hnot_top_of_ne z₁ hz₁.1) hc1
          have hA2 : (Ideal.downSet Q (f z₁)).ASet (f z₁) z₂ :=
            hcov_in_ASet (f z₁) z₂ (hnot_top_of_ne z₂ hz₂.1) (heq ▸ hc2)
          have hle1 : finCount n ((Ideal.downSet Q (f z₁)).ASet (f z₁)) ≤ 1 := by
            have := hsum_ne (f z₁) hune
            omega
          exact (finCount_le_one_iff.mp hle1) z₁ z₂ hA1 hA2
        have hle1 : finCount n TwoTop ≤ finCount n (fun u => IsMinElem Q u ∧ ¬ Iso u) :=
          finCount_le_of_inj f (fun z hz => (hf_spec z hz).2) hf_inj
        have hex_z : ∀ u, (IsMinElem Q u ∧ ¬ Iso u) → ∃ z, Q.Covers u z ∧ TwoTop z := by
          rintro u ⟨humin, huniso⟩
          have hune : u ≠ x := fun h => hx_not_min (h ▸ humin)
          have hex_lt : ∃ z₀, z₀ ≠ x ∧ Q.lt u z₀ := Classical.byContradiction fun hnone =>
            huniso ⟨hune, humin, fun w hwne huw => hnone ⟨w, hwne, huw⟩⟩
          obtain ⟨z₀, hz₀ne, huz₀⟩ := hex_lt
          obtain ⟨z, hcov, hzz₀⟩ := Q.exists_cover_above huz₀
          have hzne : z ≠ x := by
            intro hzx
            rcases hzz₀ with hxz₀ | hxz₀
            · have hz₀x : Q.lt z₀ x := match hxtop z₀ with | Or.inl h => h | Or.inr h => absurd h hz₀ne
              exact Q.lt_irrefl x (Q.lt_trans (hzx ▸ hxz₀) hz₀x)
            · exact hz₀ne (hxz₀.symm.trans hzx)
          exact ⟨z, hcov, ⟨hzne, fun hmin => hmin u hcov.1⟩⟩
        let g : Fin n → Fin n := fun u =>
          if h : IsMinElem Q u ∧ ¬ Iso u then Classical.choose (hex_z u h) else u
        have hg_spec : ∀ u (hu : IsMinElem Q u ∧ ¬ Iso u), Q.Covers u (g u) ∧ TwoTop (g u) := by
          intro u hu
          dsimp only [g]
          split
          · rename_i h'; exact Classical.choose_spec (hex_z u h')
          · rename_i h'; exact absurd hu h'
        have hg_inj : ∀ u₁ u₂, (IsMinElem Q u₁ ∧ ¬ Iso u₁) → (IsMinElem Q u₂ ∧ ¬ Iso u₂) →
            g u₁ = g u₂ → u₁ = u₂ := by
          intro u₁ u₂ hu₁ hu₂ heq
          have hc1 := (hg_spec u₁ hu₁).1
          have hc2 := (hg_spec u₂ hu₂).1
          have hzne : g u₁ ≠ x := (hg_spec u₁ hu₁).2.1
          have hle1 := hcov_minus_le_one (g u₁) (hnot_top_of_ne (g u₁) hzne)
          exact (finCount_le_one_iff.mp hle1) u₁ u₂ hc1 (heq ▸ hc2)
        have hle2 : finCount n (fun u => IsMinElem Q u ∧ ¬ Iso u) ≤ finCount n TwoTop :=
          finCount_le_of_inj g (fun u hu => (hg_spec u hu).2) hg_inj
        omega
      have hmin_eq_sub : finCount n (IsMinElem Q) = finCount n SubMax := by
        have hadd := nodupCount_add_compl (List.finRange n) (IsMinElem Q) Iso
        have ha : finCount n (fun z => IsMinElem Q z ∧ Iso z) = finCount n Iso :=
          finCount_congr (fun z => ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩)
        change finCount n (fun z => IsMinElem Q z ∧ Iso z) +
          finCount n (fun z => IsMinElem Q z ∧ ¬ Iso z) = finCount n (IsMinElem Q) at hadd
        omega
      have hxmax : IsMaxElem Q x := fun y hy => match hxtop y with
        | Or.inl hyx => Q.lt_irrefl x (Q.lt_trans hy hyx)
        | Or.inr hyx => Q.lt_irrefl x (hyx ▸ hy)
      have hIrank : (deleteMaxIdeal Q x hxmax).rank = n - 1 := by
        have := rank_deleteMaxIdeal Q x hxmax
        omega
      have hIcPlus : (deleteMaxIdeal Q x hxmax).cPlus = 1 := by
        unfold Ideal.cPlus
        have hiff : ∀ w, (deleteMaxIdeal Q x hxmax).minComp w ↔ w = x := fun w =>
          ⟨fun hw => Classical.byContradiction fun hne => hw.1 hne,
           fun h => by rw [h]; exact ⟨fun hxx => hxx rfl, fun z hzx hzeq => Q.lt_irrefl x (hzeq ▸ hzx)⟩⟩
        rw [finCount_congr hiff]
        exact finCount_singleton x
      have hIcMinus : (deleteMaxIdeal Q x hxmax).cMinus = finCount n SubMax := by
        unfold Ideal.cMinus
        apply finCount_congr
        intro z
        constructor
        · rintro ⟨hzne, hzmax⟩
          exact ⟨hzne, fun w hwne hzw => hzmax w hwne hzw⟩
        · rintro ⟨hzne, hzmax⟩
          exact ⟨hzne, fun w hwne hzw => hzmax w hwne hzw⟩
      have hIdiff : (deleteMaxIdeal Q x hxmax).diffCount = r (n - 1) := by
        rw [← hIrank]
        exact hsd (deleteMaxIdeal Q x hxmax) (by omega)
      obtain ⟨hr0_eq, _⟩ := r0_eq_minCount hsd (by omega) hap
      have hapn := hap (n - 1) (Nat.le_refl _)
      unfold Ideal.diffCount at hIdiff
      have hiso_pos : 0 < finCount n Iso := by omega
      have htwo_pos : 0 < finCount n TwoTop := by omega
      obtain ⟨w, hw_iso⟩ := finCount_pos_iff.mp hiso_pos
      obtain ⟨v, hv_two⟩ := finCount_pos_iff.mp htwo_pos
      have hex_u : ∃ u, Q.lt u v := Classical.byContradiction fun hnone =>
        hv_two.2 (fun u hu => hnone ⟨u, hu⟩)
      obtain ⟨u, huv⟩ := hex_u
      have hux : Q.lt u x := by
        have hvx : Q.lt v x := match hxtop v with | Or.inl h => h | Or.inr h => absurd h hv_two.1
        exact Q.lt_trans huv hvx
      have huw : u ≠ w := by
        intro h
        subst h
        exact hw_iso.2.2 v hv_two.1 huv
      have hwmc : (Ideal.empty Q).minComp w := (minComp_empty_iff Q w).mpr hw_iso.2.1
      have hsum0 := step_sum_eq_one_of_interior hn hsd hap (Ideal.empty Q)
        (by rw [Ideal.rank_empty]; omega) w hwmc
      have hB0 : finCount n ((Ideal.empty Q).BSet w) = 0 := by
        rw [finCount_eq_zero_iff]
        intro z hz
        exact hz.1.1
      have hA0 : finCount n ((Ideal.empty Q).ASet w) = 0 := by
        rw [finCount_eq_zero_iff]
        intro y hy
        by_cases hyx : y = x
        · have hu_mem := hy.2 u (hyx ▸ hux)
          rcases hu_mem with hf | huw'
          · exact hf
          · exact huw huw'
        · exact hw_iso.2.2 y hyx hy.1.1
      omega
  · have hnot_top : ∀ x : Fin n, ∃ u : Fin n, ¬ Q.le u x := fun x =>
      Classical.byContradiction fun hnone =>
        htop ⟨x, fun u => Classical.byContradiction fun hnu => hnone ⟨u, hnu⟩⟩
    have hsum_all : ∀ x : Fin n, finCount n (Q.covPlus x) + finCount n (Q.covMinus x) = 1 := by
      intro x
      have hlt := downSet_rank_lt_of_not_le Q (Classical.choose_spec (hnot_top x))
      have hsum := step_sum_eq_one_of_interior hn hsd hap (Ideal.downSet Q x) hlt x
        (Ideal.downSet_minComp Q x)
      have hAeq : finCount n ((Ideal.downSet Q x).ASet x) = finCount n (Q.covPlus x) :=
        finCount_congr (fun y => ⟨fun hy => hy.1, fun hcov => hcov_in_ASet x y (hnot_top y) hcov⟩)
      have hBeq : finCount n ((Ideal.downSet Q x).BSet x) = finCount n (Q.covMinus x) :=
        finCount_congr (fun z => ⟨fun hz => (Ideal.downSet_maxElem_iff Q x z).mp hz.1,
          fun hcov => ⟨(Ideal.downSet_maxElem_iff Q x z).mpr hcov, hcov.1⟩⟩)
      omega
    refine ⟨hsum_all, fun u v => ⟨fun huv => ?_, fun hcov => hcov.1⟩⟩
    obtain ⟨z, hcov_uz, hzv⟩ := Q.exists_cover_above huv
    rcases hzv with hlt_zv | rfl
    · exfalso
      obtain ⟨w, hcov_zw, _⟩ := Q.exists_cover_above hlt_zv
      have h1 : 1 ≤ finCount n (Q.covMinus z) := finCount_pos_iff.mpr ⟨u, hcov_uz⟩
      have h2' : 1 ≤ finCount n (Q.covPlus z) := finCount_pos_iff.mpr ⟨w, hcov_zw⟩
      have := hsum_all z
      omega
    · exact hcov_uz

theorem neg_one_implies_twoChains_full {n : Nat} {Q : FinPoset n} {r : Nat → Int} {r0 delta : Int}
    (hn : 1 ≤ n) (hsd : IsSeqDiff Q r) (hap : IsArithProg r r0 delta n) (hdelta : delta = -1) :
    IsDisjointTwoChains Q := by
  subst hdelta
  by_cases hn2 : 2 ≤ n
  · exact neg_one_implies_twoChains_interior hn2 (isSeqDiff_imp_interior hsd) (isArithProg_mono_bound hap (by omega))
  · exfalso
    have hn1 : n = 1 := by omega
    have hr0 := hap 0 (Nat.zero_le n)
    have hr1 := hap 1 hn
    have h0 : (Ideal.empty Q).diffCount = r 0 := by
      simpa [Ideal.rank_empty] using hsd (Ideal.empty Q)
    have h1 : (Ideal.full Q).diffCount = r 1 := by
      have : (Ideal.full Q).rank = 1 := by rw [Ideal.rank_full, hn1]
      rw [← this]
      exact hsd (Ideal.full Q)
    rw [diffCount_empty] at h0
    rw [diffCount_full] at h1
    have hmin_eq : finCount n (IsMinElem Q) = 1 := by
      have : ∀ x : Fin n, IsMinElem Q x := fun x y hy =>
        Q.lt_irrefl x ((Fin.ext (by omega) : y = x) ▸ hy)
      rw [finCount_congr (fun x => ⟨fun _ => trivial, fun _ => this x⟩), finCount_all (fun _ => trivial)]
      exact hn1
    have hmax_eq : finCount n (IsMaxElem Q) = 1 := by
      have : ∀ x : Fin n, IsMaxElem Q x := fun x y hy =>
        Q.lt_irrefl x ((Fin.ext (by omega) : y = x) ▸ hy)
      rw [finCount_congr (fun x => ⟨fun _ => trivial, fun _ => this x⟩), finCount_all (fun _ => trivial)]
      exact hn1
    omega

theorem delta_eq_neg_one_iff_interior {n : Nat} (hn : 2 ≤ n) (Q : FinPoset n) :
    (∃ r r0, IsSeqDiffInterior Q r ∧ IsArithProg r r0 (-1) (n - 1)) ↔ IsDisjointTwoChains Q := by
  constructor
  · rintro ⟨r, r0, hsd, hap⟩
    exact neg_one_implies_twoChains_interior hn hsd hap
  · intro h2
    refine ⟨fun k => (finCount n (IsMinElem Q) : Int) - (k : Int),
      (finCount n (IsMinElem Q) : Int),
      isSeqDiff_imp_interior (twoChains_isSeqDiff Q h2), fun k _ => by dsimp only; omega⟩

theorem delta_eq_neg_one_iff_full {n : Nat} (hn : 1 ≤ n) (Q : FinPoset n) :
    (∃ r r0, IsSeqDiff Q r ∧ IsArithProg r r0 (-1) n) ↔ IsDisjointTwoChains Q := by
  constructor
  · rintro ⟨r, r0, hsd, hap⟩
    exact neg_one_implies_twoChains_full hn hsd hap rfl
  · intro h2
    refine ⟨fun k => (finCount n (IsMinElem Q) : Int) - (k : Int),
      (finCount n (IsMinElem Q) : Int),
      twoChains_isSeqDiff Q h2, fun k _ => by dsimp only; omega⟩

/-- Strict-interior AP (0 <= k <= n - 1) automatically extends to full-rank AP (0 <= k <= n) for all n >= 2. -/
theorem strict_interior_implies_full_rank {n : Nat} (hn : 2 ≤ n) {Q : FinPoset n}
    {r : Nat → Int} {r0 delta : Int}
    (hsd : IsSeqDiffInterior Q r) (hap : IsArithProg r r0 delta (n - 1)) :
    (Ideal.full Q).diffCount = r0 + (n : Int) * delta := by
  rcases delta_two_values_interior hn hsd hap with rfl | rfl
  · have ha : IsAntichain Q := neg_two_implies_antichain_interior hn hsd hap
    obtain ⟨hr0, _⟩ := r0_eq_minCount hsd (by omega) hap
    have hmin : finCount n (IsMinElem Q) = n := finCount_all (fun x y hy => ha y x hy)
    have hmax : finCount n (IsMaxElem Q) = n := finCount_all (fun x y hy => ha x y hy)
    rw [diffCount_full, hmax]
    rw [hmin] at hr0
    omega
  · have h2 : IsDisjointTwoChains Q := neg_one_implies_twoChains_interior hn hsd hap
    obtain ⟨hr0, _⟩ := r0_eq_minCount hsd (by omega) hap
    have hfull := twoChains_isSeqDiff Q h2 (Ideal.full Q)
    rw [Ideal.rank_full] at hfull
    dsimp only at hfull
    omega

end FiniteClassification

/-! ## 5. Infinite / Finitary Distributive Lattices: Rank-4 Obstruction (Delta <= 0) and Forced Finiteness -/

section FinitaryClassification

structure FinitaryPoset (α : Type) where
  lt : α → α → Prop
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z
  downList : α → List α
  downList_nodup : ∀ x, (downList x).Nodup
  mem_downList : ∀ {x y}, y ∈ downList x ↔ lt y x

namespace FinitaryPoset

def le {α : Type} (Q : FinitaryPoset α) (x y : α) : Prop := Q.lt x y ∨ x = y

def Covers {α : Type} (Q : FinitaryPoset α) (x y : α) : Prop :=
  Q.lt x y ∧ ∀ z, ¬ (Q.lt x z ∧ Q.lt z y)

theorem lt_asymm {α : Type} (Q : FinitaryPoset α) {x y : α} (h : Q.lt x y) : ¬ Q.lt y x :=
  fun h2 => Q.lt_irrefl x (Q.lt_trans h h2)

theorem lt_ne {α : Type} (Q : FinitaryPoset α) {x y : α} (h : Q.lt x y) : x ≠ y :=
  fun h2 => Q.lt_irrefl x (h2 ▸ h)

theorem exists_minimal_in_list {α : Type} (Q : FinitaryPoset α) :
    ∀ k (l : List α) (S : α → Prop), nodupCount l S ≤ k → (∃ x ∈ l, S x) →
      ∃ x ∈ l, S x ∧ ∀ y ∈ l, S y → ¬ Q.lt y x := by
  intro k
  induction k with
  | zero =>
    intro l S hk ⟨x, hx, hsx⟩
    have hpos : 0 < nodupCount l S := nodupCount_pos_iff.mpr ⟨x, hx, hsx⟩
    omega
  | succ k ih =>
    intro l S hk ⟨x, hx, hsx⟩
    by_cases hmin : ∀ y ∈ l, S y → ¬ Q.lt y x
    · exact ⟨x, hx, hsx, hmin⟩
    · have hex : ∃ y ∈ l, S y ∧ Q.lt y x := Classical.byContradiction fun hnone =>
        hmin (fun y hy hsy hlt => hnone ⟨y, hy, hsy, hlt⟩)
      obtain ⟨y, hy, hsy, hyx⟩ := hex
      let S' : α → Prop := fun z => S z ∧ Q.lt z x
      have hle1 : nodupCount l S' ≤ nodupCount l (fun z => S z ∧ z ≠ x) :=
        nodupCount_mono (fun z _ hz => ⟨hz.1, Q.lt_ne hz.2⟩)
      have her := nodupCount_erase_le hx hsx
      have hk' : nodupCount l S' ≤ k := by omega
      obtain ⟨m, hm, hmS', hmMin⟩ := ih l S' hk' ⟨y, hy, hsy, hyx⟩
      refine ⟨m, hm, hmS'.1, fun z hz hzs hzm => ?_⟩
      exact hmMin z hz ⟨hzs, Q.lt_trans hzm hmS'.2⟩ hzm

theorem exists_maximal_in_list {α : Type} (Q : FinitaryPoset α) (l : List α) (S : α → Prop)
    (hne : ∃ x ∈ l, S x) :
    ∃ x ∈ l, S x ∧ ∀ y ∈ l, S y → ¬ Q.lt x y := by
  suffices h : ∀ k (S : α → Prop), nodupCount l S ≤ k → (∃ x ∈ l, S x) →
      ∃ x ∈ l, S x ∧ ∀ y ∈ l, S y → ¬ Q.lt x y from
    h l.length S (nodupCount_le_length l S) hne
  intro k
  induction k with
  | zero =>
    intro S hk ⟨x, hx, hsx⟩
    have hpos : 0 < nodupCount l S := nodupCount_pos_iff.mpr ⟨x, hx, hsx⟩
    omega
  | succ k ih =>
    intro S hk ⟨x, hx, hsx⟩
    by_cases hmax : ∀ y ∈ l, S y → ¬ Q.lt x y
    · exact ⟨x, hx, hsx, hmax⟩
    · have hex : ∃ y ∈ l, S y ∧ Q.lt x y := Classical.byContradiction fun hnone =>
        hmax (fun y hy hsy hlt => hnone ⟨y, hy, hsy, hlt⟩)
      obtain ⟨y, hy, hsy, hxy⟩ := hex
      let S' : α → Prop := fun z => S z ∧ Q.lt x z
      have hle1 : nodupCount l S' ≤ nodupCount l (fun z => S z ∧ z ≠ x) :=
        nodupCount_mono (fun z _ hz => ⟨hz.1, (Q.lt_ne hz.2).symm⟩)
      have her := nodupCount_erase_le hx hsx
      have hk' : nodupCount l S' ≤ k := by omega
      obtain ⟨m, hm, hmS', hmMax⟩ := ih S' hk' ⟨y, hy, hsy, hxy⟩
      refine ⟨m, hm, hmS'.1, fun z hz hzs hmz => ?_⟩
      exact hmMax z hz ⟨hzs, Q.lt_trans hmS'.2 hmz⟩ hmz

theorem exists_minimal_below {α : Type} (Q : FinitaryPoset α) (x : α) :
    ∃ m, Q.le m x ∧ ∀ w, ¬ Q.lt w m := by
  let l := x :: Q.downList x
  have hne : ∃ z ∈ l, True := ⟨x, by simp [l], trivial⟩
  obtain ⟨m, hm_mem, _, hm_min⟩ := Q.exists_minimal_in_list l.length l (fun _ => True)
    (nodupCount_le_length l _) hne
  have hmle : Q.le m x := by
    rcases List.mem_cons.mp hm_mem with rfl | hdl
    · exact Or.inr rfl
    · exact Or.inl ((Q.mem_downList).mp hdl)
  refine ⟨m, hmle, fun w hwm => ?_⟩
  have hwx : Q.lt w x := match hmle with
    | Or.inl hmx => Q.lt_trans hwm hmx
    | Or.inr rfl => hwm
  have hw_mem : w ∈ l := List.mem_cons.mpr (Or.inr ((Q.mem_downList).mpr hwx))
  exact hm_min w hw_mem trivial hwm

theorem exists_cover_below {α : Type} (Q : FinitaryPoset α) {x y : α} (hxy : Q.lt x y) :
    ∃ z, Q.le x z ∧ Q.Covers z y := by
  let l := Q.downList y
  let S : α → Prop := fun z => Q.le x z
  have hxmem : x ∈ l := (Q.mem_downList).mpr hxy
  obtain ⟨z, hzmem, hxz, hzmax⟩ := Q.exists_maximal_in_list l S ⟨x, hxmem, Or.inr rfl⟩
  have hzy : Q.lt z y := (Q.mem_downList).mp hzmem
  refine ⟨z, hxz, ⟨hzy, fun w ⟨hzw, hwy⟩ => ?_⟩⟩
  have hwmem : w ∈ l := (Q.mem_downList).mpr hwy
  have hxw : Q.le x w := match hxz with
    | Or.inl hxlt => Or.inl (Q.lt_trans hxlt hzw)
    | Or.inr rfl => Or.inl hzw
  exact hzmax w hwmem hxw hzw

end FinitaryPoset

structure FinIdeal {α : Type} (Q : FinitaryPoset α) where
  elems : List α
  nodup : elems.Nodup
  down_closed : ∀ {x y}, y ∈ elems → Q.lt x y → x ∈ elems

namespace FinIdeal

def rank {α : Type} {Q : FinitaryPoset α} (I : FinIdeal Q) : Nat := I.elems.length

def empty {α : Type} (Q : FinitaryPoset α) : FinIdeal Q where
  elems := []
  nodup := List.nodup_nil
  down_closed := fun h _ => by simp at h

def downSet {α : Type} (Q : FinitaryPoset α) (x : α) : FinIdeal Q where
  elems := Q.downList x
  nodup := Q.downList_nodup x
  down_closed := fun hy h => (Q.mem_downList).mpr (Q.lt_trans h ((Q.mem_downList).mp hy))

def minComp {α : Type} (Q : FinitaryPoset α) (I : FinIdeal Q) (x : α) : Prop :=
  x ∉ I.elems ∧ ∀ y, Q.lt y x → y ∈ I.elems

def maxElem {α : Type} (Q : FinitaryPoset α) (I : FinIdeal Q) (z : α) : Prop :=
  z ∈ I.elems ∧ ∀ w ∈ I.elems, ¬ Q.lt z w

noncomputable def cMinus {α : Type} {Q : FinitaryPoset α} (I : FinIdeal Q) : Nat :=
  nodupCount I.elems (maxElem Q I)

def insert {α : Type} {Q : FinitaryPoset α} (I : FinIdeal Q) (x : α) (hx : minComp Q I x) :
    FinIdeal Q where
  elems := x :: I.elems
  nodup := List.nodup_cons.mpr ⟨hx.1, I.nodup⟩
  down_closed := by
    intro u v hv huv
    rcases List.mem_cons.mp hv with rfl | hvI
    · exact List.mem_cons.mpr (Or.inr (hx.2 u huv))
    · exact List.mem_cons.mpr (Or.inr (I.down_closed hvI huv))

def ASet {α : Type} {Q : FinitaryPoset α} (I : FinIdeal Q) (x : α) (y : α) : Prop :=
  Q.Covers x y ∧ ∀ z, Q.lt z y → (z ∈ I.elems ∨ z = x)

def BSet {α : Type} {Q : FinitaryPoset α} (I : FinIdeal Q) (x : α) (z : α) : Prop :=
  maxElem Q I z ∧ Q.lt z x

def IsSeqDiffFinitary {α : Type} (Q : FinitaryPoset α) (r : Nat → Int) : Prop :=
  ∀ I : FinIdeal Q, ∃ upList : List α,
    upList.Nodup ∧
    (∀ x, x ∈ upList ↔ minComp Q I x) ∧
    (upList.length : Int) - (I.cMinus : Int) = r I.rank

theorem downSet_minComp {α : Type} (Q : FinitaryPoset α) (x : α) :
    minComp Q (downSet Q x) x :=
  ⟨fun h => Q.lt_irrefl x ((Q.mem_downList).mp h), fun _ h => (Q.mem_downList).mpr h⟩

theorem downSet_maxElem_iff {α : Type} (Q : FinitaryPoset α) (x z : α) :
    maxElem Q (downSet Q x) z ↔ Q.Covers z x := by
  constructor
  · rintro ⟨hzx, hmax⟩
    have hlt := (Q.mem_downList).mp hzx
    exact ⟨hlt, fun w ⟨hzw, hwx⟩ => hmax w ((Q.mem_downList).mpr hwx) hzw⟩
  · rintro ⟨hzx, hcov⟩
    exact ⟨(Q.mem_downList).mpr hzx, fun w hwx hzw => hcov w ⟨hzw, (Q.mem_downList).mp hwx⟩⟩

theorem minComp_insert_iff {α : Type} {Q : FinitaryPoset α} (I : FinIdeal Q) (x : α)
    (hx : minComp Q I x) (y : α) :
    minComp Q (I.insert x hx) y ↔ ((minComp Q I y ∧ y ≠ x) ∨ ASet I x y) := by
  constructor
  · rintro ⟨hny, hbelow⟩
    have hnyI : y ∉ I.elems := fun h => hny (List.mem_cons.mpr (Or.inr h))
    have hne : y ≠ x := fun h => hny (List.mem_cons.mpr (Or.inl h))
    by_cases hxy : Q.lt x y
    · right
      refine ⟨⟨hxy, fun w ⟨hxw, hwy⟩ => ?_⟩, fun z hzy => ?_⟩
      · have hw_mem := hbelow w hwy
        rcases List.mem_cons.mp hw_mem with hwx | hwI
        · exact Q.lt_irrefl x (hwx ▸ hxw)
        · exact hx.1 (I.down_closed hwI hxw)
      · rcases List.mem_cons.mp (hbelow z hzy) with hzx | hzI
        · exact Or.inr hzx
        · exact Or.inl hzI
    · left
      refine ⟨⟨hnyI, fun z hzy => ?_⟩, hne⟩
      rcases List.mem_cons.mp (hbelow z hzy) with hzx | hzI
      · exact absurd (hzx ▸ hzy) hxy
      · exact hzI
  · rintro (⟨hy, hne⟩ | ⟨⟨hxy, _⟩, hbelow⟩)
    · refine ⟨fun h => ?_, fun z hzy => List.mem_cons.mpr (Or.inr (hy.2 z hzy))⟩
      rcases List.mem_cons.mp h with hyx | hyI
      · exact hne hyx
      · exact hy.1 hyI
    · refine ⟨fun h => ?_, fun z hzy => ?_⟩
      · rcases List.mem_cons.mp h with hyx | hyI
        · exact Q.lt_irrefl x (hyx ▸ hxy)
        · exact hx.1 (I.down_closed hyI hxy)
      · rcases hbelow z hzy with hzI | hzx
        · exact List.mem_cons.mpr (Or.inr hzI)
        · exact List.mem_cons.mpr (Or.inl hzx)

theorem minComp_disj_ASet {α : Type} {Q : FinitaryPoset α} (I : FinIdeal Q) (x : α)
    (hx : minComp Q I x) (y : α) : ¬ ((minComp Q I y ∧ y ≠ x) ∧ ASet I x y) := by
  rintro ⟨⟨hy, _⟩, ⟨⟨hxy, _⟩, _⟩⟩
  exact hx.1 (hy.2 x hxy)

theorem finitary_step_identity {α : Type} {Q : FinitaryPoset α} {I : FinIdeal Q}
    {x : α} (hx : minComp Q I x)
    {up₀ up₁ : List α} (hnd₀ : up₀.Nodup) (hup₀ : ∀ u, u ∈ up₀ ↔ minComp Q I u)
    (hnd₁ : up₁.Nodup) (hup₁ : ∀ u, u ∈ up₁ ↔ minComp Q (I.insert x hx) u) :
    ((up₁.length : Int) - ((I.insert x hx).cMinus : Int)) -
      ((up₀.length : Int) - (I.cMinus : Int)) =
      (nodupCount up₁ (ASet I x) : Int) + (nodupCount I.elems (BSet I x) : Int) - 2 := by
  have hx_mem : x ∈ up₀ := (hup₀ x).mpr hx
  have hup₀_len : up₀.length = nodupCount up₀ (minComp Q I) :=
    (nodupCount_all (fun u hu => (hup₀ u).mp hu)).symm
  have hup₁_len : up₁.length = nodupCount up₁ (minComp Q (I.insert x hx)) :=
    (nodupCount_all (fun u hu => (hup₁ u).mp hu)).symm
  have herase : nodupCount up₀ (fun y => minComp Q I y ∧ y ≠ x) + 1 =
      nodupCount up₀ (minComp Q I) :=
    nodupCount_erase_nodup hnd₀ hx_mem hx
  have h_eq1 : nodupCount up₁ (fun y => minComp Q I y ∧ y ≠ x) =
      nodupCount up₀ (fun y => minComp Q I y ∧ y ≠ x) := by
    apply nodupCount_eq_of_equiv hnd₁ hnd₀
    intro y
    constructor
    · intro ⟨_, hy, hne⟩
      exact ⟨(hup₀ y).mpr hy, hy, hne⟩
    · intro ⟨_, hy, hne⟩
      have hy' : minComp Q (I.insert x hx) y := (minComp_insert_iff I x hx y).mpr (Or.inl ⟨hy, hne⟩)
      exact ⟨(hup₁ y).mpr hy', hy, hne⟩
  have h_part : nodupCount up₁ (minComp Q (I.insert x hx)) =
      nodupCount up₁ (fun y => minComp Q I y ∧ y ≠ x) + nodupCount up₁ (ASet I x) := by
    rw [nodupCount_congr (fun y _ => minComp_insert_iff I x hx y)]
    exact nodupCount_disj_union (fun y _ => minComp_disj_ASet I x hx y)
  -- Now cMinus for I.insert x hx
  have hcminus_step : ((I.insert x hx).cMinus : Int) =
      (I.cMinus : Int) + 1 - (nodupCount I.elems (BSet I x) : Int) := by
    unfold cMinus
    change (nodupCount (x :: I.elems) (maxElem Q (I.insert x hx)) : Int) =
      (nodupCount I.elems (maxElem Q I) : Int) + 1 - (nodupCount I.elems (BSet I x) : Int)
    rw [nodupCount_cons]
    have hx_max : maxElem Q (I.insert x hx) x := by
      refine ⟨List.mem_cons.mpr (Or.inl rfl), fun w hw hxw => ?_⟩
      rcases List.mem_cons.mp hw with hwx | hwI
      · exact Q.lt_irrefl x (hwx ▸ hxw)
      · exact hx.1 (I.down_closed hwI hxw)
    have htail : nodupCount I.elems (maxElem Q (I.insert x hx)) =
        nodupCount I.elems (fun z => maxElem Q I z ∧ ¬ Q.lt z x) := by
      apply nodupCount_congr
      intro z hzI
      constructor
      · rintro ⟨_, hmax⟩
        refine ⟨⟨hzI, fun w hwI hzw => hmax w (List.mem_cons.mpr (Or.inr hwI)) hzw⟩,
          fun hzx => hmax x (List.mem_cons.mpr (Or.inl rfl)) hzx⟩
      · rintro ⟨⟨_, hmax⟩, hnzx⟩
        refine ⟨List.mem_cons.mpr (Or.inr hzI), fun w hw hzw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hwI
        · exact hnzx hzw
        · exact hmax w hwI hzw
    have hadd := nodupCount_add_compl I.elems (maxElem Q I) (fun z => Q.lt z x)
    have hBcongr : nodupCount I.elems (fun z => maxElem Q I z ∧ Q.lt z x) =
        nodupCount I.elems (BSet I x) := rfl
    simp [hx_max]
    omega
  omega

theorem finitary_delta_ge_neg_two {α : Type} {Q : FinitaryPoset α} {r : Nat → Int}
    {r0 delta : Int} (hne : ∃ _ : α, True) (hsd : IsSeqDiffFinitary Q r)
    (hr0 : r 0 = r0) (hr1 : r 1 = r0 + delta) :
    -2 ≤ delta := by
  obtain ⟨x₀, _⟩ := hne
  obtain ⟨x, _, hxmin⟩ := Q.exists_minimal_below x₀
  have hxmc : minComp Q (empty Q) x := ⟨fun h => by simp [empty] at h, fun y hy => False.elim (hxmin y hy)⟩
  obtain ⟨up₀, hnd₀, hup₀, hd₀⟩ := hsd (empty Q)
  obtain ⟨up₁, hnd₁, hup₁, hd₁⟩ := hsd ((empty Q).insert x hxmc)
  have hstep := finitary_step_identity hxmc hnd₀ hup₀ hnd₁ hup₁
  have hrk0 : (empty Q).rank = 0 := rfl
  have hrk1 : ((empty Q).insert x hxmc).rank = 1 := rfl
  rw [hrk0, hr0] at hd₀
  rw [hrk1, hr1] at hd₁
  omega

private theorem rank4_arith_contra (r0 delta c1 c2 c3 c4 c5 c6 u4 : Int)
    (h1 : c1 = r0 - 1) (h2 : c2 = delta - 1) (h3 : c3 = delta + 1)
    (h4 : c4 = delta + 1) (h5 : c5 = delta + 1) (h6 : c6 = 3)
    (hsum : c1 + c2 + c3 + c4 + c5 + c6 ≤ u4)
    (hd4 : u4 - 3 = r0 + 4 * delta) : False := by
  omega

/-- Rank-4 obstruction: no non-empty finitary distributive lattice J_fin(Q) can have
    r_k = r_0 + k * Delta for 0 <= k <= 4 with Delta > 0. -/
theorem finitary_rank4_obstruction {α : Type} {Q : FinitaryPoset α} {r : Nat → Int}
    {r0 delta : Int} (hne : ∃ _ : α, True) (hsd : IsSeqDiffFinitary Q r)
    (hap : ∀ k, k ≤ 4 → r k = r0 + (k : Int) * delta) :
    delta ≤ 0 := by
  exact Classical.byContradiction fun hgt => by
    have hdelta_ge1 : 1 ≤ delta := by omega
    obtain ⟨x₀, _⟩ := hne
    obtain ⟨x, _, hxmin⟩ := Q.exists_minimal_below x₀
    let I₀ := empty Q
    have hxmc : minComp Q I₀ x := ⟨fun h => by simp [I₀, empty] at h, fun y hy => False.elim (hxmin y hy)⟩
    let I₁ := I₀.insert x hxmc
    obtain ⟨up₀, hnd₀, hup₀, hd₀⟩ := hsd I₀
    obtain ⟨up₁, hnd₁, hup₁, hd₁⟩ := hsd I₁
    have hstep01 := finitary_step_identity hxmc hnd₀ hup₀ hnd₁ hup₁
    have hcmin0 : I₀.cMinus = 0 := rfl
    have hcmin1 : I₁.cMinus = 1 := by
      unfold cMinus
      change nodupCount [x] (maxElem Q I₁) = 1
      rw [nodupCount_cons, nodupCount_nil]
      have hxmax : maxElem Q I₁ x := ⟨by simp [I₁, insert], fun w hw hxw => by
        simp [I₁, insert, I₀, empty] at hw
        exact Q.lt_irrefl x (hw ▸ hxw)⟩
      simp [hxmax]
    have hB0 : nodupCount I₀.elems (BSet I₀ x) = 0 := rfl
    have hrk0 : I₀.rank = 0 := rfl
    have hrk1 : I₁.rank = 1 := rfl
    rw [hrk0, hap 0 (by omega)] at hd₀
    rw [hrk1, hap 1 (by omega)] at hd₁
    dsimp only [I₀, I₁] at hcmin0 hcmin1 hstep01 hd₀ hd₁ hB0
    have hA0_count : (nodupCount up₁ ((empty Q).ASet x) : Int) = delta + 2 := by omega
    have hA0_count' : (nodupCount up₁ (I₀.ASet x) : Int) = delta + 2 := hA0_count
    have hd₀_len : (up₀.length : Int) = r0 := by
      have : I₀.cMinus = 0 := rfl
      dsimp only [I₀] at this
      omega
    -- Extract 3 distinct elements y1, y2, y3 in ASet I_0 x
    have hpos1 : 0 < nodupCount up₁ ((empty Q).ASet x) := by omega
    obtain ⟨y₁, hy₁_mem, hy₁A⟩ := nodupCount_pos_iff.mp hpos1
    have her1 := nodupCount_erase_nodup hnd₁ hy₁_mem hy₁A
    have hpos2 : 0 < nodupCount up₁ (fun u => (empty Q).ASet x u ∧ u ≠ y₁) := by omega
    obtain ⟨y₂, hy₂_mem, hy₂⟩ := nodupCount_pos_iff.mp hpos2
    have hy₂A : (empty Q).ASet x y₂ := hy₂.1
    have hy₂ne₁ : y₂ ≠ y₁ := hy₂.2
    have her2 := nodupCount_erase_nodup (P := fun u => (empty Q).ASet x u ∧ u ≠ y₁) hnd₁ hy₂_mem hy₂
    have hpos3 : 0 < nodupCount up₁ (fun u => ((empty Q).ASet x u ∧ u ≠ y₁) ∧ u ≠ y₂) := by omega
    obtain ⟨y₃, hy₃_mem, ⟨hy₃A, hy₃ne₁⟩, hy₃ne₂⟩ := nodupCount_pos_iff.mp hpos3
    -- Note: every y in ASet I_0 x has lt z y -> z = x!
    have hy_below : ∀ {y z : α}, ASet I₀ x y → Q.lt z y → z = x := by
      intro y z hyA hzy
      rcases hyA.2 z hzy with hz0 | rfl
      · simp [I₀, empty] at hz0
      · rfl
    have hy_ne_x : ∀ {y : α}, ASet I₀ x y → y ≠ x := fun hyA h => Q.lt_irrefl x (h ▸ hyA.1.1)
    have hy_not_lt : ∀ {u v : α}, ASet I₀ x u → ASet I₀ x v → u ≠ v → ¬ Q.lt u v := by
      intro u v _ hvA huv hlt
      exact hy_ne_x (‹ASet I₀ x u›) (hy_below hvA hlt)
    -- Step from I₁ = {x} to I₁.insert yᵢ for i = 1, 2, 3
    have hy₁mc : minComp Q I₁ y₁ := (hup₁ y₁).mp hy₁_mem
    have hy₂mc : minComp Q I₁ y₂ := (hup₁ y₂).mp hy₂_mem
    have hy₃mc : minComp Q I₁ y₃ := (hup₁ y₃).mp hy₃_mem
    let I_y₁ := I₁.insert y₁ hy₁mc
    let I_y₂ := I₁.insert y₂ hy₂mc
    let I_y₃ := I₁.insert y₃ hy₃mc
    obtain ⟨up_y₁, hnd_y₁, hup_y₁, hd_y₁⟩ := hsd I_y₁
    obtain ⟨up_y₂, hnd_y₂, hup_y₂, hd_y₂⟩ := hsd I_y₂
    obtain ⟨up_y₃, hnd_y₃, hup_y₃, hd_y₃⟩ := hsd I_y₃
    have hB_y : ∀ {y : α} (hyA : ASet I₀ x y),
        nodupCount I₁.elems (BSet I₁ y) = 1 := by
      intro y hyA
      have hxB : BSet I₁ y x := by
        refine ⟨⟨by simp [I₁, insert], fun w hw hxw => ?_⟩, hyA.1.1⟩
        simp [I₁, insert, I₀, empty] at hw
        exact Q.lt_irrefl x (hw ▸ hxw)
      change nodupCount [x] (BSet I₁ y) = 1
      rw [nodupCount_cons, nodupCount_nil]
      simp [hxB]
    have hA_y₁ : (nodupCount up_y₁ (ASet I₁ y₁) : Int) = delta + 1 := by
      have hs := finitary_step_identity hy₁mc hnd₁ hup₁ hnd_y₁ hup_y₁
      have hB := hB_y hy₁A
      have hrk2 : I_y₁.rank = 2 := rfl
      rw [hrk2, hap 2 (by omega)] at hd_y₁
      have hd_y₁' : (up_y₁.length : Int) - ((I₁.insert y₁ hy₁mc).cMinus : Int) = r0 + ↑2 * delta := hd_y₁
      have hd₁' : (up₁.length : Int) - (I₁.cMinus : Int) = r0 + ↑1 * delta := hd₁
      omega
    have hA_y₂ : (nodupCount up_y₂ (ASet I₁ y₂) : Int) = delta + 1 := by
      have hs := finitary_step_identity hy₂mc hnd₁ hup₁ hnd_y₂ hup_y₂
      have hB := hB_y hy₂A
      have hrk2 : I_y₂.rank = 2 := rfl
      rw [hrk2, hap 2 (by omega)] at hd_y₂
      have hd_y₂' : (up_y₂.length : Int) - ((I₁.insert y₂ hy₂mc).cMinus : Int) = r0 + ↑2 * delta := hd_y₂
      have hd₁' : (up₁.length : Int) - (I₁.cMinus : Int) = r0 + ↑1 * delta := hd₁
      omega
    have hA_y₃ : (nodupCount up_y₃ (ASet I₁ y₃) : Int) = delta + 1 := by
      have hs := finitary_step_identity hy₃mc hnd₁ hup₁ hnd_y₃ hup_y₃
      have hB := hB_y hy₃A
      have hrk2 : I_y₃.rank = 2 := rfl
      rw [hrk2, hap 2 (by omega)] at hd_y₃
      have hd_y₃' : (up_y₃.length : Int) - ((I₁.insert y₃ hy₃mc).cMinus : Int) = r0 + ↑2 * delta := hd_y₃
      have hd₁' : (up₁.length : Int) - (I₁.cMinus : Int) = r0 + ↑1 * delta := hd₁
      omega
    -- Step from {x, yᵢ} by adding yⱼ for (i, j) in {(1,2), (1,3), (2,3)} to produce w₁₂, w₁₃, w₂₃
    have hpair_step : ∀ {a b : α} (haA : ASet I₀ x a) (hbA : ASet I₀ x b) (hne : b ≠ a)
        (hamc : minComp Q I₁ a) (hbmc : minComp Q I₁ b)
        {up_a : List α} (hnd_a : up_a.Nodup) (hup_a : ∀ u, u ∈ up_a ↔ minComp Q (I₁.insert a hamc) u)
        {up_b : List α} (hnd_b : up_b.Nodup) (hup_b : ∀ u, u ∈ up_b ↔ minComp Q (I₁.insert b hbmc) u)
        (hd_a : (up_a.length : Int) - ((I₁.insert a hamc).cMinus : Int) = r (I₁.insert a hamc).rank)
        (hAb : (nodupCount up_b (ASet I₁ b) : Int) = delta + 1),
        ∃ w : α, ASet (I₁.insert a hamc) b w ∧ ¬ ASet I₁ b w := by
      intro a b haA hbA hne hamc hbmc up_a hnd_a hup_a up_b hnd_b hup_b hd_a hAb
      let Ia := I₁.insert a hamc
      have hb_mc_a : minComp Q Ia b := by
        refine ⟨fun hb => ?_, fun z hzb => ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb1
          · exact hne rfl
          · exact hbmc.1 hb1
        · exact List.mem_cons.mpr (Or.inr (hbmc.2 z hzb))
      obtain ⟨up_ab, hnd_ab, hup_ab, hd_ab⟩ := hsd (Ia.insert b hb_mc_a)
      have hs := finitary_step_identity hb_mc_a hnd_a hup_a hnd_ab hup_ab
      have hBab : nodupCount Ia.elems (BSet Ia b) = 0 := by
        rw [nodupCount_eq_zero_iff]
        intro z _ hzB
        have hzx := hy_below hbA hzB.2
        subst hzx
        have ha_mem : a ∈ Ia.elems := List.mem_cons.mpr (Or.inl rfl)
        exact absurd haA.1.1 (fun hxa => hzB.1.2 a ha_mem hxa)
      have hrk_a : Ia.rank = 2 := rfl
      have hrk_ab : (Ia.insert b hb_mc_a).rank = 3 := rfl
      rw [hrk_a, hap 2 (by omega)] at hd_a
      rw [hrk_ab, hap 3 (by omega)] at hd_ab
      dsimp only [Ia] at hd_a hd_ab hs hBab
      have hAab : (nodupCount up_ab (ASet (I₁.insert a hamc) b) : Int) = delta + 2 := by omega
      exact Classical.byContradiction fun hnone => by
        have hle : nodupCount up_ab (ASet (I₁.insert a hamc) b) ≤ nodupCount up_b (ASet I₁ b) := by
          apply nodupCount_le_of_inj hnd_ab id
          · intro u _ huA
            have hu_b : ASet I₁ b u := Classical.byContradiction fun hnB => hnone ⟨u, huA, hnB⟩
            have hu_mc : minComp Q (I₁.insert b hbmc) u :=
              (minComp_insert_iff I₁ b hbmc u).mpr (Or.inr hu_b)
            exact ⟨(hup_b u).mpr hu_mc, hu_b⟩
          · intro u _ v _ _ _ heq; exact heq
        omega
    obtain ⟨w₁₂, hw₁₂A, hw₁₂nB⟩ := hpair_step hy₁A hy₂A hy₂ne₁ hy₁mc hy₂mc
      hnd_y₁ hup_y₁ hnd_y₂ hup_y₂ hd_y₁ hA_y₂
    obtain ⟨w₁₃, hw₁₃A, hw₁₃nB⟩ := hpair_step hy₁A hy₃A hy₃ne₁ hy₁mc hy₃mc
      hnd_y₁ hup_y₁ hnd_y₃ hup_y₃ hd_y₁ hA_y₃
    obtain ⟨w₂₃, hw₂₃A, hw₂₃nB⟩ := hpair_step hy₂A hy₃A hy₃ne₂ hy₂mc hy₃mc
      hnd_y₂ hup_y₂ hnd_y₃ hup_y₃ hd_y₂ hA_y₃
    have hw_props : ∀ {a b w : α} (hamc : minComp Q I₁ a),
        ASet (I₁.insert a hamc) b w → ¬ ASet I₁ b w →
        Q.lt a w ∧ Q.lt b w ∧ ∀ z, Q.lt z w → z = x ∨ z = a ∨ z = b := by
      intro a b w hamc hwA hwnB
      refine ⟨?_, hwA.1.1, fun z hzw => ?_⟩
      · exact Classical.byContradiction fun hna => hwnB ⟨hwA.1, fun z hzw => by
          rcases hwA.2 z hzw with hz | hzb
          · rcases List.mem_cons.mp hz with hza | hz1
            · exact absurd (hza ▸ hzw) hna
            · exact Or.inl hz1
          · exact Or.inr hzb⟩
      · rcases hwA.2 z hzw with hz | hzb
        · rcases List.mem_cons.mp hz with hza | hz1
          · exact Or.inr (Or.inl hza)
          · simp [I₁, insert, I₀, empty] at hz1
            exact Or.inl hz1
        · exact Or.inr (Or.inr hzb)
    obtain ⟨hw₁₂_y₁, hw₁₂_y₂, hw₁₂_below⟩ := hw_props hy₁mc hw₁₂A hw₁₂nB
    obtain ⟨hw₁₃_y₁, hw₁₃_y₃, hw₁₃_below⟩ := hw_props hy₁mc hw₁₃A hw₁₃nB
    obtain ⟨hw₂₃_y₂, hw₂₃_y₃, hw₂₃_below⟩ := hw_props hy₂mc hw₂₃A hw₂₃nB
    have hw₁₂_n3 : ¬ Q.lt y₃ w₁₂ := fun h => by
      rcases hw₁₂_below y₃ h with h' | h' | h'
      · exact hy_ne_x hy₃A h'
      · exact hy₃ne₁ h'
      · exact hy₃ne₂ h'
    have hw₁₃_n2 : ¬ Q.lt y₂ w₁₃ := fun h => by
      rcases hw₁₃_below y₂ h with h' | h' | h'
      · exact hy_ne_x hy₂A h'
      · exact hy₂ne₁ h'
      · exact hy₃ne₂ h'.symm
    have hw₂₃_n1 : ¬ Q.lt y₁ w₂₃ := fun h => by
      rcases hw₂₃_below y₁ h with h' | h' | h'
      · exact hy_ne_x hy₁A h'
      · exact hy₂ne₁ h'.symm
      · exact hy₃ne₁ h'.symm
    have hw_ne12_13 : w₁₂ ≠ w₁₃ := fun h => hw₁₂_n3 (h ▸ hw₁₃_y₃)
    have hw_ne12_23 : w₁₂ ≠ w₂₃ := fun h => hw₂₃_n1 (h ▸ hw₁₂_y₁)
    have hw_ne13_23 : w₁₃ ≠ w₂₃ := fun h => hw₂₃_n1 (h ▸ hw₁₃_y₁)
    -- Build I₄ = [y₃, y₂, y₁, x]
    let I₄ : FinIdeal Q :=
      { elems := [y₃, y₂, y₁, x]
        nodup := by
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩
          · simp [hy₃ne₂, hy₃ne₁, hy_ne_x hy₃A]
          · simp [hy₂ne₁, hy_ne_x hy₂A]
          · simp [hy_ne_x hy₁A]
        down_closed := by
          intro u v hv huv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (hy_below hy₃A huv)))
          · exact Or.inr (Or.inr (Or.inr (hy_below hy₂A huv)))
          · exact Or.inr (Or.inr (Or.inr (hy_below hy₁A huv)))
          · exact absurd huv (hxmin u) }
    have hrk4 : I₄.rank = 4 := rfl
    have hcmin4 : I₄.cMinus = 3 := by
      unfold cMinus
      change nodupCount [y₃, y₂, y₁, x] (maxElem Q I₄) = 3
      rw [nodupCount_cons, nodupCount_cons, nodupCount_cons, nodupCount_cons, nodupCount_nil]
      have hm3 : maxElem Q I₄ y₃ := ⟨by simp [I₄], fun w hw hlt => by
        simp only [I₄, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact Q.lt_irrefl _ hlt
        · exact hy_not_lt hy₃A hy₂A hy₃ne₂ hlt
        · exact hy_not_lt hy₃A hy₁A hy₃ne₁ hlt
        · exact hxmin y₃ hlt⟩
      have hm2 : maxElem Q I₄ y₂ := ⟨by simp [I₄], fun w hw hlt => by
        simp only [I₄, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact hy_not_lt hy₂A hy₃A hy₃ne₂.symm hlt
        · exact Q.lt_irrefl _ hlt
        · exact hy_not_lt hy₂A hy₁A hy₂ne₁ hlt
        · exact hxmin y₂ hlt⟩
      have hm1 : maxElem Q I₄ y₁ := ⟨by simp [I₄], fun w hw hlt => by
        simp only [I₄, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact hy_not_lt hy₁A hy₃A hy₃ne₁.symm hlt
        · exact hy_not_lt hy₁A hy₂A hy₂ne₁.symm hlt
        · exact Q.lt_irrefl _ hlt
        · exact hxmin y₁ hlt⟩
      have hmx : ¬ maxElem Q I₄ x := fun h => h.2 y₁ (by simp [I₄]) hy₁A.1.1
      simp [hm3, hm2, hm1, hmx]
    obtain ⟨up₄, hnd₄, hup₄, hd₄⟩ := hsd I₄
    rw [hrk4, hap 4 (by omega)] at hd₄
    -- Define the 6 pairwise-disjoint subsets of up₄
    let P₁ : α → Prop := fun u => minComp Q I₀ u ∧ u ≠ x
    let P₂ : α → Prop := fun u => ASet I₀ x u ∧ u ≠ y₁ ∧ u ≠ y₂ ∧ u ≠ y₃
    let P₃ : α → Prop := fun u => ASet I₁ y₁ u
    let P₄ : α → Prop := fun u => ASet I₁ y₂ u
    let P₅ : α → Prop := fun u => ASet I₁ y₃ u
    let P₆ : α → Prop := fun u => u = w₁₂ ∨ u = w₁₃ ∨ u = w₂₃
    have hP₁_in : ∀ u, P₁ u → u ∈ up₄ := fun u ⟨hu0, hux⟩ => (hup₄ u).mpr ⟨fun h => by
      simp only [I₄, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h3 | h2 | h1 | hx'
      · exact by simpa [I₀, empty] using hu0.2 x (h3 ▸ hy₃A.1.1)
      · exact by simpa [I₀, empty] using hu0.2 x (h2 ▸ hy₂A.1.1)
      · exact by simpa [I₀, empty] using hu0.2 x (h1 ▸ hy₁A.1.1)
      · exact hux hx', fun z hzu => False.elim (by simpa [I₀, empty] using hu0.2 z hzu)⟩
    have hP₂_in : ∀ u, P₂ u → u ∈ up₄ := fun u ⟨huA, h1, h2, h3⟩ => (hup₄ u).mpr ⟨fun h => by
      simp only [I₄, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h' | h' | h' | h'
      · exact h3 h'
      · exact h2 h'
      · exact h1 h'
      · exact hy_ne_x huA h', fun z hzu => by
      have hzx := hy_below huA hzu
      subst hzx
      simp [I₄]⟩
    have hAy_in : ∀ {a : α} (haA : ASet I₀ x a) (ha_mem : a ∈ I₄.elems),
        ∀ u, ASet I₁ a u → u ∈ up₄ := fun {a} haA ha_mem u huA => (hup₄ u).mpr ⟨fun h => by
      simp only [I₄, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h' | h' | h' | h'
      · have hzx : a = x := hy_below hy₃A (h' ▸ huA.1.1)
        exact hy_ne_x haA hzx
      · have hzx : a = x := hy_below hy₂A (h' ▸ huA.1.1)
        exact hy_ne_x haA hzx
      · have hzx : a = x := hy_below hy₁A (h' ▸ huA.1.1)
        exact hy_ne_x haA hzx
      · exact Q.lt_irrefl x (Q.lt_trans haA.1.1 (h' ▸ huA.1.1)), fun z hzu => by
      rcases huA.2 z hzu with hz1 | hza
      · simp [I₁, insert, I₀, empty] at hz1
        rw [hz1]; simp [I₄]
      · rw [hza]; exact ha_mem⟩
    have hP₃_in : ∀ u, P₃ u → u ∈ up₄ := hAy_in hy₁A (by simp [I₄])
    have hP₄_in : ∀ u, P₄ u → u ∈ up₄ := hAy_in hy₂A (by simp [I₄])
    have hP₅_in : ∀ u, P₅ u → u ∈ up₄ := hAy_in hy₃A (by simp [I₄])
    have hw_not_I₄ : ∀ {a b w : α}, Q.lt a w → Q.lt b w → ASet I₀ x a → ASet I₀ x b → b ≠ a →
        w ∉ I₄.elems := by
      intro a b w haw hbw _ _ hba hmem
      simp only [I₄, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h' | h' | h' | h'
      · exact hba ((hy_below hy₃A (h' ▸ hbw)).trans (hy_below hy₃A (h' ▸ haw)).symm)
      · exact hba ((hy_below hy₂A (h' ▸ hbw)).trans (hy_below hy₂A (h' ▸ haw)).symm)
      · exact hba ((hy_below hy₁A (h' ▸ hbw)).trans (hy_below hy₁A (h' ▸ haw)).symm)
      · exact hxmin a (h' ▸ haw)
    have hP₆_in : ∀ u, P₆ u → u ∈ up₄ := by
      intro u hu6
      rcases hu6 with h' | h' | h' <;> rw [h']
      · exact (hup₄ w₁₂).mpr ⟨hw_not_I₄ hw₁₂_y₁ hw₁₂_y₂ hy₁A hy₂A hy₂ne₁, fun z hzw => by
          rcases hw₁₂_below z hzw with h' | h' | h' <;> rw [h'] <;> simp [I₄]⟩
      · exact (hup₄ w₁₃).mpr ⟨hw_not_I₄ hw₁₃_y₁ hw₁₃_y₃ hy₁A hy₃A hy₃ne₁, fun z hzw => by
          rcases hw₁₃_below z hzw with h' | h' | h' <;> rw [h'] <;> simp [I₄]⟩
      · exact (hup₄ w₂₃).mpr ⟨hw_not_I₄ hw₂₃_y₂ hw₂₃_y₃ hy₂A hy₃A hy₃ne₂, fun z hzw => by
          rcases hw₂₃_below z hzw with h' | h' | h' <;> rw [h'] <;> simp [I₄]⟩
    -- Compute counts in up₄
    have hc1 : (nodupCount up₄ P₁ : Int) = r0 - 1 := by
      have heq : nodupCount up₄ P₁ = nodupCount up₀ P₁ := by
        apply nodupCount_eq_of_equiv hnd₄ hnd₀
        intro u
        constructor
        · intro ⟨_, h1⟩; exact ⟨(hup₀ u).mpr h1.1, h1⟩
        · intro ⟨_, h1⟩; exact ⟨hP₁_in u h1, h1⟩
      have her := nodupCount_erase_nodup hnd₀ ((hup₀ x).mpr hxmc) hxmc
      have h0len : up₀.length = nodupCount up₀ (minComp Q I₀) :=
        (nodupCount_all (fun u hu => (hup₀ u).mp hu)).symm
      have heqP1 : nodupCount up₀ P₁ = nodupCount up₀ (fun y => minComp Q I₀ y ∧ y ≠ x) := rfl
      rw [heq, heqP1]
      clear heq heqP1 hP₁_in hP₂_in hP₃_in hP₄_in hP₅_in hP₆_in hAy_in hw_not_I₄
      omega
    have hc2 : (nodupCount up₄ P₂ : Int) = delta - 1 := by
      have heq : nodupCount up₄ P₂ = nodupCount up₁ P₂ := by
        apply nodupCount_eq_of_equiv hnd₄ hnd₁
        intro u
        constructor
        · intro ⟨_, h2⟩
          have hu_mc : minComp Q I₁ u := (minComp_insert_iff I₀ x hxmc u).mpr (Or.inr h2.1)
          exact ⟨(hup₁ u).mpr hu_mc, h2⟩
        · intro ⟨_, h2⟩; exact ⟨hP₂_in u h2, h2⟩
      have her3 := nodupCount_erase_nodup (P := fun u => (I₀.ASet x u ∧ u ≠ y₁) ∧ u ≠ y₂) hnd₁ hy₃_mem ⟨⟨hy₃A, hy₃ne₁⟩, hy₃ne₂⟩
      have hcongr : nodupCount up₁ P₂ = nodupCount up₁ (fun u => ((I₀.ASet x u ∧ u ≠ y₁) ∧ u ≠ y₂) ∧ u ≠ y₃) :=
        nodupCount_congr (fun u _ =>
          ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
           fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩)
      have heq0 : nodupCount up₁ (I₀.ASet x) = nodupCount up₁ ((empty Q).ASet x) := rfl
      have heq1 : nodupCount up₁ (fun u => I₀.ASet x u ∧ u ≠ y₁) =
          nodupCount up₁ (fun u => (empty Q).ASet x u ∧ u ≠ y₁) := rfl
      have heq2 : nodupCount up₁ (fun u => (I₀.ASet x u ∧ u ≠ y₁) ∧ u ≠ y₂) =
          nodupCount up₁ (fun u => ((empty Q).ASet x u ∧ u ≠ y₁) ∧ u ≠ y₂) := rfl
      rw [heq, hcongr]
      clear heq hcongr hP₁_in hP₂_in hP₃_in hP₄_in hP₅_in hP₆_in hAy_in hw_not_I₄
      omega
    have hc3 : (nodupCount up₄ P₃ : Int) = delta + 1 := by
      have heq : nodupCount up₄ P₃ = nodupCount up_y₁ P₃ := by
        apply nodupCount_eq_of_equiv hnd₄ hnd_y₁
        intro u
        constructor
        · intro ⟨_, h3⟩
          exact ⟨(hup_y₁ u).mpr ((minComp_insert_iff I₁ y₁ hy₁mc u).mpr (Or.inr h3)), h3⟩
        · intro ⟨_, h3⟩; exact ⟨hP₃_in u h3, h3⟩
      rw [heq, hA_y₁]
    have hc4 : (nodupCount up₄ P₄ : Int) = delta + 1 := by
      have heq : nodupCount up₄ P₄ = nodupCount up_y₂ P₄ := by
        apply nodupCount_eq_of_equiv hnd₄ hnd_y₂
        intro u
        constructor
        · intro ⟨_, h4⟩
          exact ⟨(hup_y₂ u).mpr ((minComp_insert_iff I₁ y₂ hy₂mc u).mpr (Or.inr h4)), h4⟩
        · intro ⟨_, h4⟩; exact ⟨hP₄_in u h4, h4⟩
      rw [heq, hA_y₂]
    have hc5 : (nodupCount up₄ P₅ : Int) = delta + 1 := by
      have heq : nodupCount up₄ P₅ = nodupCount up_y₃ P₅ := by
        apply nodupCount_eq_of_equiv hnd₄ hnd_y₃
        intro u
        constructor
        · intro ⟨_, h5⟩
          exact ⟨(hup_y₃ u).mpr ((minComp_insert_iff I₁ y₃ hy₃mc u).mpr (Or.inr h5)), h5⟩
        · intro ⟨_, h5⟩; exact ⟨hP₅_in u h5, h5⟩
      rw [heq, hA_y₃]
    have hc6 : nodupCount up₄ P₆ = 3 := by
      have hsub : nodupCount [w₁₂, w₁₃, w₂₃] (fun _ => True) ≤ nodupCount up₄ P₆ := by
        apply nodupCount_le_of_inj (by simp [hw_ne12_13, hw_ne12_23, hw_ne13_23]) id
        · intro u hu _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          exact ⟨hP₆_in u hu, hu⟩
        · intro u _ v _ _ _ heq; exact heq
      have hlen3 : nodupCount [w₁₂, w₁₃, w₂₃] (fun _ => True) = 3 := by
        rw [nodupCount_all (fun _ _ => trivial)]
        rfl
      have hle3 : nodupCount up₄ P₆ ≤ nodupCount [w₁₂, w₁₃, w₂₃] (fun _ => True) := by
        apply nodupCount_le_of_inj hnd₄ id
        · intro u _ huP
          simp only [P₆] at huP
          exact ⟨by simp [huP], trivial⟩
        · intro u _ v _ _ _ heq; exact heq
      omega
    -- Pairwise disjointness among P₁..P₆:
    have hdisj_Ay_P₁ : ∀ {a : α}, ASet I₀ x a → ∀ u, ¬ (P₁ u ∧ ASet I₁ a u) := by
      intro a _ u ⟨⟨hu0, _⟩, huA⟩
      exact by simpa [I₀, empty] using hu0.2 a huA.1.1
    have hdisj_Ay_P₂ : ∀ {a : α} (haA : ASet I₀ x a), ∀ u, ¬ (P₂ u ∧ ASet I₁ a u) := by
      intro a haA u ⟨⟨huA0, _⟩, huAa⟩
      exact hy_ne_x haA (hy_below huA0 huAa.1.1)
    have hdisj_Ay_Ay : ∀ {a b : α}, ASet I₀ x a → ASet I₀ x b → a ≠ b →
        ∀ u, ¬ (ASet I₁ a u ∧ ASet I₁ b u) := by
      intro a b haA _ hab u ⟨hua, hub⟩
      rcases hub.2 a hua.1.1 with hz | hba
      · simp [I₁, insert, I₀, empty] at hz
        exact hy_ne_x haA hz
      · exact hab hba
    have hdisj_P₆_other : ∀ u, P₆ u → ¬ P₁ u ∧ ¬ P₂ u ∧ ¬ P₃ u ∧ ¬ P₄ u ∧ ¬ P₅ u := by
      intro u hu6
      have hlt_two : ∃ a b : α, a ≠ b ∧ ASet I₀ x a ∧ ASet I₀ x b ∧ Q.lt a u ∧ Q.lt b u := by
        rcases hu6 with rfl | rfl | rfl
        · exact ⟨y₁, y₂, hy₂ne₁.symm, hy₁A, hy₂A, hw₁₂_y₁, hw₁₂_y₂⟩
        · exact ⟨y₁, y₃, hy₃ne₁.symm, hy₁A, hy₃A, hw₁₃_y₁, hw₁₃_y₃⟩
        · exact ⟨y₂, y₃, hy₃ne₂.symm, hy₂A, hy₃A, hw₂₃_y₂, hw₂₃_y₃⟩
      obtain ⟨a, b, hab, haA, hbA, hau, hbu⟩ := hlt_two
      refine ⟨fun h1 => by simpa [I₀, empty] using h1.1.2 a hau, fun h2 => ?_, fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
      · exact hy_ne_x haA (hy_below h2.1 hau)
      · rcases h3.2 a hau with hz | h' <;> rcases h3.2 b hbu with hz' | h''
        · simp [I₁, insert, I₀, empty] at hz hz'; exact hy_ne_x haA hz
        · simp [I₁, insert, I₀, empty] at hz; exact hy_ne_x haA hz
        · simp [I₁, insert, I₀, empty] at hz'; exact hy_ne_x hbA hz'
        · exact hab (h'.trans h''.symm)
      · rcases h4.2 a hau with hz | h' <;> rcases h4.2 b hbu with hz' | h''
        · simp [I₁, insert, I₀, empty] at hz hz'; exact hy_ne_x haA hz
        · simp [I₁, insert, I₀, empty] at hz; exact hy_ne_x haA hz
        · simp [I₁, insert, I₀, empty] at hz'; exact hy_ne_x hbA hz'
        · exact hab (h'.trans h''.symm)
      · rcases h5.2 a hau with hz | h' <;> rcases h5.2 b hbu with hz' | h''
        · simp [I₁, insert, I₀, empty] at hz hz'; exact hy_ne_x haA hz
        · simp [I₁, insert, I₀, empty] at hz; exact hy_ne_x haA hz
        · simp [I₁, insert, I₀, empty] at hz'; exact hy_ne_x hbA hz'
        · exact hab (h'.trans h''.symm)
    have htotal_le :
        nodupCount up₄ P₁ + nodupCount up₄ P₂ + nodupCount up₄ P₃ +
        nodupCount up₄ P₄ + nodupCount up₄ P₅ + nodupCount up₄ P₆ ≤ up₄.length := by
      have hd12 : ∀ u ∈ up₄, ¬ (P₁ u ∧ P₂ u) := fun u _ ⟨h1, h2⟩ => by
        simpa [I₀, empty] using h1.1.2 x h2.1.1.1
      have h12 := nodupCount_disj_union hd12
      have hd123 : ∀ u ∈ up₄, ¬ ((P₁ u ∨ P₂ u) ∧ P₃ u) := fun u _ ⟨h12, h3⟩ =>
        match h12 with
        | Or.inl h1 => hdisj_Ay_P₁ hy₁A u ⟨h1, h3⟩
        | Or.inr h2 => hdisj_Ay_P₂ hy₁A u ⟨h2, h3⟩
      have h123 := nodupCount_disj_union hd123
      have hd1234 : ∀ u ∈ up₄, ¬ (((P₁ u ∨ P₂ u) ∨ P₃ u) ∧ P₄ u) := fun u _ ⟨h, h4⟩ =>
        match h with
        | Or.inl (Or.inl h1) => hdisj_Ay_P₁ hy₂A u ⟨h1, h4⟩
        | Or.inl (Or.inr h2) => hdisj_Ay_P₂ hy₂A u ⟨h2, h4⟩
        | Or.inr h3 => hdisj_Ay_Ay hy₁A hy₂A hy₂ne₁.symm u ⟨h3, h4⟩
      have h1234 := nodupCount_disj_union hd1234
      have hd12345 : ∀ u ∈ up₄, ¬ ((((P₁ u ∨ P₂ u) ∨ P₃ u) ∨ P₄ u) ∧ P₅ u) := fun u _ ⟨h, h5⟩ =>
        match h with
        | Or.inl (Or.inl (Or.inl h1)) => hdisj_Ay_P₁ hy₃A u ⟨h1, h5⟩
        | Or.inl (Or.inl (Or.inr h2)) => hdisj_Ay_P₂ hy₃A u ⟨h2, h5⟩
        | Or.inl (Or.inr h3) => hdisj_Ay_Ay hy₁A hy₃A hy₃ne₁.symm u ⟨h3, h5⟩
        | Or.inr h4 => hdisj_Ay_Ay hy₂A hy₃A hy₃ne₂.symm u ⟨h4, h5⟩
      have h12345 := nodupCount_disj_union hd12345
      have hd123456 : ∀ u ∈ up₄, ¬ (((((P₁ u ∨ P₂ u) ∨ P₃ u) ∨ P₄ u) ∨ P₅ u) ∧ P₆ u) := fun u _ ⟨h, h6⟩ => by
        obtain ⟨n1, n2, n3, n4, n5⟩ := hdisj_P₆_other u h6
        rcases h with ((((h1 | h2) | h3) | h4) | h5)
        · exact n1 h1
        · exact n2 h2
        · exact n3 h3
        · exact n4 h4
        · exact n5 h5
      have h123456 := nodupCount_disj_union hd123456
      have hlen := nodupCount_le_length up₄ (fun u => ((((P₁ u ∨ P₂ u) ∨ P₃ u) ∨ P₄ u) ∨ P₅ u) ∨ P₆ u)
      rw [← h12, ← h123, ← h1234, ← h12345, ← h123456]
      exact hlen
    have hc6' : (nodupCount up₄ P₆ : Int) = 3 := by exact_mod_cast hc6
    have htotal_le' : (nodupCount up₄ P₁ : Int) + (nodupCount up₄ P₂ : Int) +
        (nodupCount up₄ P₃ : Int) + (nodupCount up₄ P₄ : Int) +
        (nodupCount up₄ P₅ : Int) + (nodupCount up₄ P₆ : Int) ≤ (up₄.length : Int) := by
      exact_mod_cast htotal_le
    have hd₄' : (up₄.length : Int) - 3 = r0 + 4 * delta := by
      simpa [hcmin4] using hd₄
    exact rank4_arith_contra r0 delta _ _ _ _ _ _ _ hc1 hc2 hc3 hc4 hc5 hc6' htotal_le' hd₄'

/-- Forced finiteness and complete classification for finitary distributive lattices with Delta < 0. -/
theorem finitary_delta_neg_classification {α : Type} {Q : FinitaryPoset α} {r : Nat → Int}
    {r0 delta : Int} (hne : ∃ _ : α, True) (hsd : IsSeqDiffFinitary Q r)
    (hap : ∀ k, r k = r0 + (k : Int) * delta) (hneg : delta < 0) :
    (delta = -2 ∨ delta = -1) ∧
    (delta = -2 → (∀ x y : α, ¬ Q.lt x y) ∧
      ∃ allList : List α, allList.Nodup ∧ (∀ x : α, x ∈ allList) ∧ (allList.length : Int) = r0) ∧
    (delta = -1 →
      (∀ x y : α, Q.lt x y ↔ Q.Covers x y) ∧
      (∀ x : α, (∃ y, Q.Covers x y) ∧ (∀ y₁ y₂, Q.Covers x y₁ → Q.Covers x y₂ → y₁ = y₂) ∧ (∀ z, ¬ Q.Covers z x) ∨
                (∃ z, Q.Covers z x) ∧ (∀ z₁ z₂, Q.Covers z₁ x → Q.Covers z₂ x → z₁ = z₂) ∧ (∀ y, ¬ Q.Covers x y)) ∧
      ∃ allList : List α, allList.Nodup ∧ (∀ x : α, x ∈ allList) ∧ (allList.length : Int) = 2 * r0) := by
  have hge := finitary_delta_ge_neg_two hne hsd (by simpa using hap 0) (by simpa using hap 1)
  have htwo : delta = -2 ∨ delta = -1 := by omega
  refine ⟨htwo, ?_, ?_⟩
  · intro h2
    subst h2
    have hno_lt : ∀ x y : α, ¬ Q.lt x y := by
      intro x y hxy
      obtain ⟨z, _, hcov⟩ := Q.exists_cover_below hxy
      let I := downSet Q y
      have hymc : minComp Q I y := downSet_minComp Q y
      obtain ⟨up₀, hnd₀, hup₀, hd₀⟩ := hsd I
      obtain ⟨up₁, hnd₁, hup₁, hd₁⟩ := hsd (I.insert y hymc)
      have hs := finitary_step_identity hymc hnd₀ hup₀ hnd₁ hup₁
      have hrank : (I.insert y hymc).rank = I.rank + 1 := rfl
      rw [hap I.rank] at hd₀
      rw [hrank, hap (I.rank + 1)] at hd₁
      have hzB : BSet I y z := ⟨(downSet_maxElem_iff Q y z).mpr hcov, hcov.1⟩
      have hpos : 0 < nodupCount I.elems (BSet I y) :=
        nodupCount_pos_iff.mpr ⟨z, (Q.mem_downList).mpr hcov.1, hzB⟩
      omega
    refine ⟨hno_lt, ?_⟩
    obtain ⟨up₀, hnd₀, hup₀, hd₀⟩ := hsd (empty Q)
    have hrk0 : (empty Q).rank = 0 := rfl
    have hcmin0 : (empty Q).cMinus = 0 := rfl
    rw [hrk0, hap 0] at hd₀
    refine ⟨up₀, hnd₀, fun x => (hup₀ x).mpr ⟨fun h => by simp [empty] at h, fun y hy => False.elim (hno_lt y x hy)⟩, by omega⟩
  · intro h1
    subst h1
    have hstep_one : ∀ (I : FinIdeal Q) (x : α) (hx : minComp Q I x)
        {up₁ : List α} (hnd₁ : up₁.Nodup) (hup₁ : ∀ u, u ∈ up₁ ↔ minComp Q (I.insert x hx) u),
        nodupCount up₁ (ASet I x) + nodupCount I.elems (BSet I x) = 1 := by
      intro I x hx up₁ hnd₁ hup₁
      obtain ⟨up₀', hnd₀', hup₀', hd₀'⟩ := hsd I
      obtain ⟨up₁', hnd₁', hup₁', hd₁'⟩ := hsd (I.insert x hx)
      have hs' := finitary_step_identity hx hnd₀' hup₀' hnd₁' hup₁'
      have heqA : nodupCount up₁ (ASet I x) = nodupCount up₁' (ASet I x) := by
        apply nodupCount_eq_of_equiv hnd₁ hnd₁'
        intro y
        constructor
        · intro ⟨_, hA⟩; exact ⟨(hup₁' y).mpr ((minComp_insert_iff I x hx y).mpr (Or.inr hA)), hA⟩
        · intro ⟨_, hA⟩; exact ⟨(hup₁ y).mpr ((minComp_insert_iff I x hx y).mpr (Or.inr hA)), hA⟩
      have hrank : (I.insert x hx).rank = I.rank + 1 := rfl
      rw [hap I.rank] at hd₀'
      rw [hrank, hap (I.rank + 1)] at hd₁'
      omega
    -- Show every x has at most 1 lower cover and at most 1 upper cover, and sum = 1
    have hcov_minus_le1 : ∀ x z₁ z₂ : α, Q.Covers z₁ x → Q.Covers z₂ x → z₁ = z₂ := by
      intro x z₁ z₂ hc₁ hc₂
      let I := downSet Q x
      have hxmc := downSet_minComp Q x
      obtain ⟨up₁, hnd₁, hup₁, _⟩ := hsd (I.insert x hxmc)
      have hsum := hstep_one I x hxmc hnd₁ hup₁
      have hle1 : nodupCount I.elems (BSet I x) ≤ 1 := by omega
      have hmem1 : z₁ ∈ I.elems := (Q.mem_downList).mpr hc₁.1
      have hmem2 : z₂ ∈ I.elems := (Q.mem_downList).mpr hc₂.1
      have hb1 : BSet I x z₁ := ⟨(downSet_maxElem_iff Q x z₁).mpr hc₁, hc₁.1⟩
      have hb2 : BSet I x z₂ := ⟨(downSet_maxElem_iff Q x z₂).mpr hc₂, hc₂.1⟩
      exact (nodupCount_le_one_iff I.nodup).mp hle1 z₁ hmem1 z₂ hmem2 hb1 hb2
    have hASet_down_iff : ∀ x y : α, ASet (downSet Q x) x y ↔ Q.Covers x y := by
      intro x y
      constructor
      · exact fun h => h.1
      · intro hcov
        refine ⟨hcov, fun z hzy => ?_⟩
        obtain ⟨w, hzw, hwcov⟩ := Q.exists_cover_below hzy
        have hweq := hcov_minus_le1 y w x hwcov hcov
        rw [hweq] at hzw
        rcases hzw with hzx | rfl
        · exact Or.inl ((Q.mem_downList).mpr hzx)
        · exact Or.inr rfl
    have hcov_plus_le1 : ∀ x y₁ y₂ : α, Q.Covers x y₁ → Q.Covers x y₂ → y₁ = y₂ := by
      intro x y₁ y₂ hc₁ hc₂
      let I := downSet Q x
      have hxmc := downSet_minComp Q x
      obtain ⟨up₁, hnd₁, hup₁, _⟩ := hsd (I.insert x hxmc)
      have hsum := hstep_one I x hxmc hnd₁ hup₁
      have hle1 : nodupCount up₁ (ASet I x) ≤ 1 := by omega
      have ha1 : ASet I x y₁ := (hASet_down_iff x y₁).mpr hc₁
      have ha2 : ASet I x y₂ := (hASet_down_iff x y₂).mpr hc₂
      have hm1 : y₁ ∈ up₁ := (hup₁ y₁).mpr ((minComp_insert_iff I x hxmc y₁).mpr (Or.inr ha1))
      have hm2 : y₂ ∈ up₁ := (hup₁ y₂).mpr ((minComp_insert_iff I x hxmc y₂).mpr (Or.inr ha2))
      exact (nodupCount_le_one_iff hnd₁).mp hle1 y₁ hm1 y₂ hm2 ha1 ha2
    have hdichotomy : ∀ x : α,
        (∃ y, Q.Covers x y) ∧ (∀ y₁ y₂, Q.Covers x y₁ → Q.Covers x y₂ → y₁ = y₂) ∧ (∀ z, ¬ Q.Covers z x) ∨
        (∃ z, Q.Covers z x) ∧ (∀ z₁ z₂, Q.Covers z₁ x → Q.Covers z₂ x → z₁ = z₂) ∧ (∀ y, ¬ Q.Covers x y) := by
      intro x
      let I := downSet Q x
      have hxmc := downSet_minComp Q x
      obtain ⟨up₁, hnd₁, hup₁, _⟩ := hsd (I.insert x hxmc)
      have hsum := hstep_one I x hxmc hnd₁ hup₁
      have hcases : (nodupCount up₁ (ASet I x) = 1 ∧ nodupCount I.elems (BSet I x) = 0) ∨
          (nodupCount up₁ (ASet I x) = 0 ∧ nodupCount I.elems (BSet I x) = 1) := by omega
      rcases hcases with ⟨hp1, hm0⟩ | ⟨hp0, hm1⟩
      · left
        obtain ⟨y, _, hyA⟩ := nodupCount_pos_iff.mp (by omega : 0 < nodupCount up₁ (ASet I x))
        refine ⟨⟨y, hyA.1⟩, hcov_plus_le1 x, fun z hcov => ?_⟩
        have hzB : BSet I x z := ⟨(downSet_maxElem_iff Q x z).mpr hcov, hcov.1⟩
        exact nodupCount_eq_zero_iff.mp hm0 z ((Q.mem_downList).mpr hcov.1) hzB
      · right
        obtain ⟨z, _, hzB⟩ := nodupCount_pos_iff.mp (by omega : 0 < nodupCount I.elems (BSet I x))
        refine ⟨⟨z, (downSet_maxElem_iff Q x z).mp hzB.1⟩, hcov_minus_le1 x, fun y hcov => ?_⟩
        have hyA : ASet I x y := (hASet_down_iff x y).mpr hcov
        have hymem : y ∈ up₁ := (hup₁ y).mpr ((minComp_insert_iff I x hxmc y).mpr (Or.inr hyA))
        exact nodupCount_eq_zero_iff.mp hp0 y hymem hyA
    have hlt_iff_cov : ∀ x y : α, Q.lt x y ↔ Q.Covers x y := by
      intro x y
      constructor
      · intro hxy
        obtain ⟨z, hxz, hcov⟩ := Q.exists_cover_below hxy
        rcases hxz with hlt_xz | rfl
        · exfalso
          obtain ⟨w, _, hcov_w⟩ := Q.exists_cover_below hlt_xz
          rcases hdichotomy z with ⟨_, _, hno⟩ | ⟨_, _, hno⟩
          · exact hno w hcov_w
          · exact hno y hcov
        · exact hcov
      · exact fun h => h.1
    refine ⟨hlt_iff_cov, hdichotomy, ?_⟩
    -- Build finite enumeration allList = up₀ ++ up₀.map topOf
    obtain ⟨up₀, hnd₀, hup₀, hd₀⟩ := hsd (empty Q)
    have hrk0 : (empty Q).rank = 0 := rfl
    have hcmin0 : (empty Q).cMinus = 0 := rfl
    rw [hrk0, hap 0] at hd₀
    have hmin_iff_up₀ : ∀ x : α, x ∈ up₀ ↔ ∀ y, ¬ Q.lt y x := by
      intro x
      rw [hup₀ x]
      exact ⟨fun h y hy => by simpa [empty] using h.2 y hy, fun h => ⟨by simp [empty], fun y hy => False.elim (h y hy)⟩⟩
    have hex_top : ∀ x : α, x ∈ up₀ → ∃ y, Q.Covers x y := by
      intro x hx
      rcases hdichotomy x with ⟨hex, _, _⟩ | ⟨⟨z, hcov⟩, _, _⟩
      · exact hex
      · exact absurd hcov.1 ((hmin_iff_up₀ x).mp hx z)
    let topOf : α → α := fun x =>
      if h : x ∈ up₀ then Classical.choose (hex_top x h) else x
    have htop_spec : ∀ x (hx : x ∈ up₀), Q.Covers x (topOf x) := by
      intro x hx
      dsimp only [topOf]
      split
      · rename_i h'; exact Classical.choose_spec (hex_top x h')
      · rename_i h'; exact absurd hx h'
    let topList := up₀.map topOf
    have htopList_nodup : topList.Nodup := by
      refine nodup_map_on ?_ hnd₀
      intro x₁ hx₁ x₂ hx₂ heq
      have hc1 := htop_spec x₁ hx₁
      have hc2 := htop_spec x₂ hx₂
      exact hcov_minus_le1 (topOf x₁) x₁ x₂ hc1 (heq ▸ hc2)
    have hdisj_up_top : ∀ y : α, y ∈ up₀ → y ∉ topList := by
      intro y hy hmem
      rw [List.mem_map] at hmem
      obtain ⟨x, hx, rfl⟩ := hmem
      exact (hmin_iff_up₀ (topOf x)).mp hy x (htop_spec x hx).1
    have hall_nodup : (up₀ ++ topList).Nodup :=
      List.nodup_append.mpr ⟨hnd₀, htopList_nodup, fun y hy1 z hz2 heq => hdisj_up_top y hy1 (heq ▸ hz2)⟩
    have hall_mem : ∀ x : α, x ∈ up₀ ++ topList := by
      intro x
      rw [List.mem_append]
      rcases hdichotomy x with ⟨_, _, hno⟩ | ⟨⟨z, hcov⟩, _, _⟩
      · left
        rw [hmin_iff_up₀]
        intro y hy
        exact hno y ((hlt_iff_cov y x).mp hy)
      · right
        have hz_min : z ∈ up₀ := by
          rw [hmin_iff_up₀]
          intro w hw
          rcases hdichotomy z with ⟨_, _, hno⟩ | ⟨_, _, hno⟩
          · exact hno w ((hlt_iff_cov w z).mp hw)
          · exact hno x hcov
        have heq_top : topOf z = x := by
          rcases hdichotomy z with ⟨_, huniq, _⟩ | ⟨_, _, hno⟩
          · exact huniq (topOf z) x (htop_spec z hz_min) hcov
          · exact absurd hcov (hno x)
        exact List.mem_map.mpr ⟨z, hz_min, heq_top⟩
    refine ⟨up₀ ++ topList, hall_nodup, hall_mem, ?_⟩
    rw [List.length_append, List.length_map]
    omega

end FinIdeal

end FinitaryClassification

/-! ## 6. General Sequentially Differential Posets: Cartesian Product Closure and Converse -/

section CartesianProducts

structure GradedPoset (α : Type) where
  rank : α → Nat
  cov : α → α → Prop
  cov_rank : ∀ {x y}, cov x y → rank y = rank x + 1
  bot : α
  bot_rank : rank bot = 0
  rank_pred : ∀ {x}, 0 < rank x → ∃ y, cov y x
  upList : α → List α
  upList_nodup : ∀ x, (upList x).Nodup
  mem_upList : ∀ {x y}, y ∈ upList x ↔ cov x y
  downList : α → List α
  downList_nodup : ∀ x, (downList x).Nodup
  mem_downList : ∀ {x y}, y ∈ downList x ↔ cov y x

namespace GradedPoset

noncomputable def commonDownCount {α : Type} (P : GradedPoset α) (x y : α) : Nat :=
  nodupCount (P.downList x) (fun z => P.cov z y)

noncomputable def commonUpCount {α : Type} (P : GradedPoset α) (x y : α) : Nat :=
  nodupCount (P.upList x) (fun z => P.cov y z)

def S2 {α : Type} (P : GradedPoset α) : Prop :=
  ∀ x y : α, x ≠ y → P.commonDownCount x y = P.commonUpCount x y

def S3 {α : Type} (P : GradedPoset α) (r : Nat → Int) : Prop :=
  ∀ x : α, ((P.upList x).length : Int) - ((P.downList x).length : Int) = r (P.rank x)

def IsSeqDiff {α : Type} (P : GradedPoset α) (r : Nat → Int) : Prop :=
  P.S2 ∧ P.S3 r

def prod {α β : Type} (P : GradedPoset α) (Q : GradedPoset β) : GradedPoset (α × β) where
  rank p := P.rank p.1 + Q.rank p.2
  cov p₁ p₂ := (P.cov p₁.1 p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.1 ∧ Q.cov p₁.2 p₂.2)
  cov_rank := by
    intro p₁ p₂ h
    rcases h with ⟨hc, heq⟩ | ⟨heq, hc⟩
    · have := P.cov_rank hc; rw [heq]; omega
    · have := Q.cov_rank hc; rw [heq]; omega
  bot := (P.bot, Q.bot)
  bot_rank := by simp [P.bot_rank, Q.bot_rank]
  rank_pred := by
    rintro ⟨x, y⟩ hpos
    dsimp only at hpos
    by_cases hx : 0 < P.rank x
    · obtain ⟨x', hcx⟩ := P.rank_pred hx
      exact ⟨(x', y), Or.inl ⟨hcx, rfl⟩⟩
    · have hy : 0 < Q.rank y := by omega
      obtain ⟨y', hcy⟩ := Q.rank_pred hy
      exact ⟨(x, y'), Or.inr ⟨rfl, hcy⟩⟩
  upList p := (P.upList p.1).map (fun x' => (x', p.2)) ++ (Q.upList p.2).map (fun y' => (p.1, y'))
  upList_nodup p := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact nodup_map_on (fun _ _ _ _ h => (Prod.mk.inj h).1) (P.upList_nodup p.1)
    · exact nodup_map_on (fun _ _ _ _ h => (Prod.mk.inj h).2) (Q.upList_nodup p.2)
    · intro a ha b hb heq
      rw [List.mem_map] at ha hb
      obtain ⟨x', hx', rfl⟩ := ha
      obtain ⟨y', _, heq2⟩ := hb
      have hx_eq : x' = p.1 := (Prod.mk.inj heq).1.trans (Prod.mk.inj heq2).1.symm
      have hcov := (P.mem_upList).mp (hx_eq ▸ hx')
      have := P.cov_rank hcov
      omega
  mem_upList := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro (⟨x', hx', heq⟩ | ⟨y', hy', heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Or.inl ⟨(P.mem_upList).mp hx', rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Or.inr ⟨rfl, (Q.mem_upList).mp hy'⟩
    · rintro (⟨hc, heq⟩ | ⟨heq, hc⟩)
      · left; exact ⟨x₂, (P.mem_upList).mpr hc, by rw [heq]⟩
      · right; exact ⟨y₂, (Q.mem_upList).mpr hc, by rw [heq]⟩
  downList p := (P.downList p.1).map (fun x' => (x', p.2)) ++ (Q.downList p.2).map (fun y' => (p.1, y'))
  downList_nodup p := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact nodup_map_on (fun _ _ _ _ h => (Prod.mk.inj h).1) (P.downList_nodup p.1)
    · exact nodup_map_on (fun _ _ _ _ h => (Prod.mk.inj h).2) (Q.downList_nodup p.2)
    · intro a ha b hb heq
      rw [List.mem_map] at ha hb
      obtain ⟨x', hx', rfl⟩ := ha
      obtain ⟨y', _, heq2⟩ := hb
      have hx_eq : x' = p.1 := (Prod.mk.inj heq).1.trans (Prod.mk.inj heq2).1.symm
      have hcov := (P.mem_downList).mp (hx_eq ▸ hx')
      have := P.cov_rank hcov
      omega
  mem_downList := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro (⟨x', hx', heq⟩ | ⟨y', hy', heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Or.inl ⟨(P.mem_downList).mp hx', rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Or.inr ⟨rfl, (Q.mem_downList).mp hy'⟩
    · rintro (⟨hc, heq⟩ | ⟨heq, hc⟩)
      · left; exact ⟨x₂, (P.mem_downList).mpr hc, by rw [heq]⟩
      · right; exact ⟨y₂, (Q.mem_downList).mpr hc, by rw [heq]⟩

theorem prod_S2 {α β : Type} {P : GradedPoset α} {Q : GradedPoset β}
    (hP : P.S2) (hQ : Q.S2) : (P.prod Q).S2 := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ y₂ := fun h => hne (by rw [h])
    have hcd : (P.prod Q).commonDownCount (x₁, y₁) (x₁, y₂) = Q.commonDownCount y₁ y₂ := by
      unfold commonDownCount
      have h1 : nodupCount ((P.prod Q).downList (x₁, y₁)) (fun z => (P.prod Q).cov z (x₁, y₂)) ≤
          nodupCount (Q.downList y₁) (fun y' => Q.cov y' y₂) := by
        apply nodupCount_le_of_inj ((P.prod Q).downList_nodup (x₁, y₁)) Prod.snd
        · intro ⟨u, v⟩ huv hcov2
          have hcov1 : (P.prod Q).cov (u, v) (x₁, y₁) := ((P.prod Q).mem_downList).mp huv
          dsimp only [prod] at hcov1 hcov2
          rcases hcov1 with ⟨hc, rfl⟩ | ⟨rfl, hc1⟩
          · exfalso
            rcases hcov2 with ⟨_, hy'⟩ | ⟨heq, _⟩
            · exact hy hy'
            · have := P.cov_rank (heq ▸ hc); omega
          · rcases hcov2 with ⟨hc', _⟩ | ⟨_, hc2⟩
            · have := P.cov_rank hc'; omega
            · exact ⟨(Q.mem_downList).mpr hc1, hc2⟩
        · intro ⟨u₁, v₁⟩ hu₁ ⟨u₂, v₂⟩ hu₂ hc₁ hc₂ heq
          have h1' : (P.prod Q).cov (u₁, v₁) (x₁, y₁) := ((P.prod Q).mem_downList).mp hu₁
          have h2' : (P.prod Q).cov (u₂, v₂) (x₁, y₁) := ((P.prod Q).mem_downList).mp hu₂
          dsimp only [prod] at h1' h2' hc₁ hc₂
          rcases h1' with ⟨hc, rfl⟩ | ⟨rfl, _⟩
          · rcases hc₁ with ⟨_, hy'⟩ | ⟨heq', _⟩
            · exact absurd hy' hy
            · have := P.cov_rank (heq' ▸ hc); omega
          · rcases h2' with ⟨hc, rfl⟩ | ⟨rfl, _⟩
            · rcases hc₂ with ⟨_, hy'⟩ | ⟨heq', _⟩
              · exact absurd hy' hy
              · have := P.cov_rank (heq' ▸ hc); omega
            · exact Prod.ext rfl heq
      have h2 : nodupCount (Q.downList y₁) (fun y' => Q.cov y' y₂) ≤
          nodupCount ((P.prod Q).downList (x₁, y₁)) (fun z => (P.prod Q).cov z (x₁, y₂)) := by
        apply nodupCount_le_of_inj (Q.downList_nodup y₁) (fun y' => (x₁, y'))
        · intro y' hy' hcov2
          exact ⟨((P.prod Q).mem_downList).mpr (Or.inr ⟨rfl, (Q.mem_downList).mp hy'⟩),
            Or.inr ⟨rfl, hcov2⟩⟩
        · intro y₁' _ y₂' _ _ _ heq
          exact (Prod.mk.inj heq).2
      omega
    have hcu : (P.prod Q).commonUpCount (x₁, y₁) (x₁, y₂) = Q.commonUpCount y₁ y₂ := by
      unfold commonUpCount
      have h1 : nodupCount ((P.prod Q).upList (x₁, y₁)) (fun z => (P.prod Q).cov (x₁, y₂) z) ≤
          nodupCount (Q.upList y₁) (fun y' => Q.cov y₂ y') := by
        apply nodupCount_le_of_inj ((P.prod Q).upList_nodup (x₁, y₁)) Prod.snd
        · intro ⟨u, v⟩ huv hcov2
          have hcov1 : (P.prod Q).cov (x₁, y₁) (u, v) := ((P.prod Q).mem_upList).mp huv
          dsimp only [prod] at hcov1 hcov2
          rcases hcov1 with ⟨hc, rfl⟩ | ⟨rfl, hc1⟩
          · rcases hcov2 with ⟨_, hy'⟩ | ⟨heq, _⟩
            · exact absurd hy'.symm hy
            · have := P.cov_rank (heq ▸ hc); omega
          · rcases hcov2 with ⟨hc', _⟩ | ⟨_, hc2⟩
            · have := P.cov_rank hc'; omega
            · exact ⟨(Q.mem_upList).mpr hc1, hc2⟩
        · intro ⟨u₁, v₁⟩ hu₁ ⟨u₂, v₂⟩ hu₂ hc₁ hc₂ heq
          have h1' : (P.prod Q).cov (x₁, y₁) (u₁, v₁) := ((P.prod Q).mem_upList).mp hu₁
          have h2' : (P.prod Q).cov (x₁, y₁) (u₂, v₂) := ((P.prod Q).mem_upList).mp hu₂
          dsimp only [prod] at h1' h2' hc₁ hc₂
          rcases h1' with ⟨hc, rfl⟩ | ⟨rfl, _⟩
          · rcases hc₁ with ⟨_, hy'⟩ | ⟨heq', _⟩
            · exact absurd hy'.symm hy
            · have := P.cov_rank (heq' ▸ hc); omega
          · rcases h2' with ⟨hc, rfl⟩ | ⟨rfl, _⟩
            · rcases hc₂ with ⟨_, hy'⟩ | ⟨heq', _⟩
              · exact absurd hy'.symm hy
              · have := P.cov_rank (heq' ▸ hc); omega
            · exact Prod.ext rfl heq
      have h2 : nodupCount (Q.upList y₁) (fun y' => Q.cov y₂ y') ≤
          nodupCount ((P.prod Q).upList (x₁, y₁)) (fun z => (P.prod Q).cov (x₁, y₂) z) := by
        apply nodupCount_le_of_inj (Q.upList_nodup y₁) (fun y' => (x₁, y'))
        · intro y' hy' hcov2
          exact ⟨((P.prod Q).mem_upList).mpr (Or.inr ⟨rfl, (Q.mem_upList).mp hy'⟩),
            Or.inr ⟨rfl, hcov2⟩⟩
        · intro y₁' _ y₂' _ _ _ heq
          exact (Prod.mk.inj heq).2
      omega
    rw [hcd, hcu]
    exact hQ y₁ y₂ hy
  · by_cases hy : y₁ = y₂
    · subst hy
      have hcd : (P.prod Q).commonDownCount (x₁, y₁) (x₂, y₁) = P.commonDownCount x₁ x₂ := by
        unfold commonDownCount
        have h1 : nodupCount ((P.prod Q).downList (x₁, y₁)) (fun z => (P.prod Q).cov z (x₂, y₁)) ≤
            nodupCount (P.downList x₁) (fun x' => P.cov x' x₂) := by
          apply nodupCount_le_of_inj ((P.prod Q).downList_nodup (x₁, y₁)) Prod.fst
          · intro ⟨u, v⟩ huv hcov2
            have hcov1 : (P.prod Q).cov (u, v) (x₁, y₁) := ((P.prod Q).mem_downList).mp huv
            dsimp only [prod] at hcov1 hcov2
            rcases hcov1 with ⟨hc1, rfl⟩ | ⟨rfl, hc⟩
            · rcases hcov2 with ⟨hc2, _⟩ | ⟨_, hc'⟩
              · exact ⟨(P.mem_downList).mpr hc1, hc2⟩
              · have := Q.cov_rank hc'; omega
            · rcases hcov2 with ⟨_, heq⟩ | ⟨heq, _⟩
              · have := Q.cov_rank (heq ▸ hc); omega
              · exact absurd heq hx
          · intro ⟨u₁, v₁⟩ hu₁ ⟨u₂, v₂⟩ hu₂ hc₁ hc₂ heq
            have h1' : (P.prod Q).cov (u₁, v₁) (x₁, y₁) := ((P.prod Q).mem_downList).mp hu₁
            have h2' : (P.prod Q).cov (u₂, v₂) (x₁, y₁) := ((P.prod Q).mem_downList).mp hu₂
            dsimp only [prod] at h1' h2' hc₁ hc₂
            rcases h1' with ⟨_, rfl⟩ | ⟨rfl, hc⟩
            · rcases h2' with ⟨_, rfl⟩ | ⟨rfl, hc⟩
              · exact Prod.ext heq rfl
              · rcases hc₂ with ⟨_, heq'⟩ | ⟨heq', _⟩
                · have := Q.cov_rank (heq' ▸ hc); omega
                · exact absurd heq' hx
            · rcases hc₁ with ⟨_, heq'⟩ | ⟨heq', _⟩
              · have := Q.cov_rank (heq' ▸ hc); omega
              · exact absurd heq' hx
        have h2 : nodupCount (P.downList x₁) (fun x' => P.cov x' x₂) ≤
            nodupCount ((P.prod Q).downList (x₁, y₁)) (fun z => (P.prod Q).cov z (x₂, y₁)) := by
          apply nodupCount_le_of_inj (P.downList_nodup x₁) (fun x' => (x', y₁))
          · intro x' hx' hcov2
            exact ⟨((P.prod Q).mem_downList).mpr (Or.inl ⟨(P.mem_downList).mp hx', rfl⟩),
              Or.inl ⟨hcov2, rfl⟩⟩
          · intro x₁' _ x₂' _ _ _ heq
            exact (Prod.mk.inj heq).1
        omega
      have hcu : (P.prod Q).commonUpCount (x₁, y₁) (x₂, y₁) = P.commonUpCount x₁ x₂ := by
        unfold commonUpCount
        have h1 : nodupCount ((P.prod Q).upList (x₁, y₁)) (fun z => (P.prod Q).cov (x₂, y₁) z) ≤
            nodupCount (P.upList x₁) (fun x' => P.cov x₂ x') := by
          apply nodupCount_le_of_inj ((P.prod Q).upList_nodup (x₁, y₁)) Prod.fst
          · intro ⟨u, v⟩ huv hcov2
            have hcov1 : (P.prod Q).cov (x₁, y₁) (u, v) := ((P.prod Q).mem_upList).mp huv
            dsimp only [prod] at hcov1 hcov2
            rcases hcov1 with ⟨hc1, rfl⟩ | ⟨rfl, hc⟩
            · rcases hcov2 with ⟨hc2, _⟩ | ⟨_, hc'⟩
              · exact ⟨(P.mem_upList).mpr hc1, hc2⟩
              · have := Q.cov_rank hc'; omega
            · rcases hcov2 with ⟨_, heq⟩ | ⟨heq, _⟩
              · have := Q.cov_rank (heq ▸ hc); omega
              · exact absurd heq.symm hx
          · intro ⟨u₁, v₁⟩ hu₁ ⟨u₂, v₂⟩ hu₂ hc₁ hc₂ heq
            have h1' : (P.prod Q).cov (x₁, y₁) (u₁, v₁) := ((P.prod Q).mem_upList).mp hu₁
            have h2' : (P.prod Q).cov (x₁, y₁) (u₂, v₂) := ((P.prod Q).mem_upList).mp hu₂
            dsimp only [prod] at h1' h2' hc₁ hc₂
            rcases h1' with ⟨_, rfl⟩ | ⟨rfl, hc⟩
            · rcases h2' with ⟨_, rfl⟩ | ⟨rfl, hc⟩
              · exact Prod.ext heq rfl
              · rcases hc₂ with ⟨_, heq'⟩ | ⟨heq', _⟩
                · have := Q.cov_rank (heq' ▸ hc); omega
                · exact absurd heq'.symm hx
            · rcases hc₁ with ⟨_, heq'⟩ | ⟨heq', _⟩
              · have := Q.cov_rank (heq' ▸ hc); omega
              · exact absurd heq'.symm hx
        have h2 : nodupCount (P.upList x₁) (fun x' => P.cov x₂ x') ≤
            nodupCount ((P.prod Q).upList (x₁, y₁)) (fun z => (P.prod Q).cov (x₂, y₁) z) := by
          apply nodupCount_le_of_inj (P.upList_nodup x₁) (fun x' => (x', y₁))
          · intro x' hx' hcov2
            exact ⟨((P.prod Q).mem_upList).mpr (Or.inl ⟨(P.mem_upList).mp hx', rfl⟩),
              Or.inl ⟨hcov2, rfl⟩⟩
          · intro x₁' _ x₂' _ _ _ heq
            exact (Prod.mk.inj heq).1
        omega
      rw [hcd, hcu]
      exact hP x₁ x₂ hx
    · -- Case 3: x₁ ≠ x₂ and y₁ ≠ y₂
      have hdown_char : ∀ u v, ((P.prod Q).cov (u, v) (x₁, y₁) ∧ (P.prod Q).cov (u, v) (x₂, y₂)) ↔
          ((P.cov x₂ x₁ ∧ Q.cov y₁ y₂ ∧ u = x₂ ∧ v = y₁) ∨
           (P.cov x₁ x₂ ∧ Q.cov y₂ y₁ ∧ u = x₁ ∧ v = y₂)) := by
        intro u v
        constructor
        · rintro ⟨h1, h2⟩
          dsimp only [prod] at h1 h2
          rcases h1 with ⟨hc1, rfl⟩ | ⟨rfl, hc1⟩
          · rcases h2 with ⟨hc2, hy'⟩ | ⟨rfl, hc2⟩
            · exact absurd hy' hy
            · exact Or.inl ⟨hc1, hc2, rfl, rfl⟩
          · rcases h2 with ⟨hc2, rfl⟩ | ⟨heq, hc2⟩
            · exact Or.inr ⟨hc2, hc1, rfl, rfl⟩
            · exact absurd heq hx
        · rintro (⟨hc1, hc2, rfl, rfl⟩ | ⟨hc1, hc2, rfl, rfl⟩)
          · exact ⟨Or.inl ⟨hc1, rfl⟩, Or.inr ⟨rfl, hc2⟩⟩
          · exact ⟨Or.inr ⟨rfl, hc2⟩, Or.inl ⟨hc1, rfl⟩⟩
      have hup_char : ∀ u v, ((P.prod Q).cov (x₁, y₁) (u, v) ∧ (P.prod Q).cov (x₂, y₂) (u, v)) ↔
          ((P.cov x₂ x₁ ∧ Q.cov y₁ y₂ ∧ u = x₁ ∧ v = y₂) ∨
           (P.cov x₁ x₂ ∧ Q.cov y₂ y₁ ∧ u = x₂ ∧ v = y₁)) := by
        intro u v
        constructor
        · rintro ⟨h1, h2⟩
          dsimp only [prod] at h1 h2
          rcases h1 with ⟨hc1, rfl⟩ | ⟨rfl, hc1⟩
          · rcases h2 with ⟨hc2, hy'⟩ | ⟨rfl, hc2⟩
            · exact absurd hy'.symm hy
            · exact Or.inr ⟨hc1, hc2, rfl, rfl⟩
          · rcases h2 with ⟨hc2, rfl⟩ | ⟨heq, hc2⟩
            · exact Or.inl ⟨hc2, hc1, rfl, rfl⟩
            · exact absurd heq.symm hx
        · rintro (⟨hc1, hc2, rfl, rfl⟩ | ⟨hc1, hc2, rfl, rfl⟩)
          · exact ⟨Or.inr ⟨rfl, hc2⟩, Or.inl ⟨hc1, rfl⟩⟩
          · exact ⟨Or.inl ⟨hc1, rfl⟩, Or.inr ⟨rfl, hc2⟩⟩
      have hdown_le1 : (P.prod Q).commonDownCount (x₁, y₁) (x₂, y₂) ≤ 1 := by
        unfold commonDownCount
        rw [nodupCount_le_one_iff ((P.prod Q).downList_nodup (x₁, y₁))]
        intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hc₁ hc₂
        have hc₁' := (hdown_char u₁ v₁).mp ⟨((P.prod Q).mem_downList).mp h1, hc₁⟩
        have hc₂' := (hdown_char u₂ v₂).mp ⟨((P.prod Q).mem_downList).mp h2, hc₂⟩
        rcases hc₁' with ⟨hca, _, hx1, hy1⟩ | ⟨hca, _, hx1, hy1⟩ <;>
        rcases hc₂' with ⟨hcb, _, hx2, hy2⟩ | ⟨hcb, _, hx2, hy2⟩
        · exact Prod.ext (hx1.trans hx2.symm) (hy1.trans hy2.symm)
        · exfalso; have := P.cov_rank hca; have := P.cov_rank hcb; omega
        · exfalso; have := P.cov_rank hca; have := P.cov_rank hcb; omega
        · exact Prod.ext (hx1.trans hx2.symm) (hy1.trans hy2.symm)
      have hup_le1 : (P.prod Q).commonUpCount (x₁, y₁) (x₂, y₂) ≤ 1 := by
        unfold commonUpCount
        rw [nodupCount_le_one_iff ((P.prod Q).upList_nodup (x₁, y₁))]
        intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hc₁ hc₂
        have hc₁' := (hup_char u₁ v₁).mp ⟨((P.prod Q).mem_upList).mp h1, hc₁⟩
        have hc₂' := (hup_char u₂ v₂).mp ⟨((P.prod Q).mem_upList).mp h2, hc₂⟩
        rcases hc₁' with ⟨hca, _, hx1, hy1⟩ | ⟨hca, _, hx1, hy1⟩ <;>
        rcases hc₂' with ⟨hcb, _, hx2, hy2⟩ | ⟨hcb, _, hx2, hy2⟩
        · exact Prod.ext (hx1.trans hx2.symm) (hy1.trans hy2.symm)
        · exfalso; have := P.cov_rank hca; have := P.cov_rank hcb; omega
        · exfalso; have := P.cov_rank hca; have := P.cov_rank hcb; omega
        · exact Prod.ext (hx1.trans hx2.symm) (hy1.trans hy2.symm)
      have hpos_iff : 0 < (P.prod Q).commonDownCount (x₁, y₁) (x₂, y₂) ↔
          0 < (P.prod Q).commonUpCount (x₁, y₁) (x₂, y₂) := by
        unfold commonDownCount commonUpCount
        rw [nodupCount_pos_iff, nodupCount_pos_iff]
        constructor
        · rintro ⟨⟨u, v⟩, hmem, hc⟩
          rcases (hdown_char u v).mp ⟨((P.prod Q).mem_downList).mp hmem, hc⟩ with
            ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
          · refine ⟨(x₁, y₂), ((P.prod Q).mem_upList).mpr (Or.inr ⟨rfl, h2⟩), Or.inl ⟨h1, rfl⟩⟩
          · refine ⟨(x₂, y₁), ((P.prod Q).mem_upList).mpr (Or.inl ⟨h1, rfl⟩), Or.inr ⟨rfl, h2⟩⟩
        · rintro ⟨⟨u, v⟩, hmem, hc⟩
          rcases (hup_char u v).mp ⟨((P.prod Q).mem_upList).mp hmem, hc⟩ with
            ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
          · refine ⟨(x₂, y₁), ((P.prod Q).mem_downList).mpr (Or.inl ⟨h1, rfl⟩), Or.inr ⟨rfl, h2⟩⟩
          · refine ⟨(x₁, y₂), ((P.prod Q).mem_downList).mpr (Or.inr ⟨rfl, h2⟩), Or.inl ⟨h1, rfl⟩⟩
      omega

theorem prod_S3_eq {α β : Type} (P : GradedPoset α) (Q : GradedPoset β) (p : α × β) :
    (((P.prod Q).upList p).length : Int) - (((P.prod Q).downList p).length : Int) =
      (((P.upList p.1).length : Int) - ((P.downList p.1).length : Int)) +
      (((Q.upList p.2).length : Int) - ((Q.downList p.2).length : Int)) := by
  dsimp only [prod]
  rw [List.length_append, List.length_append, List.length_map, List.length_map,
      List.length_map, List.length_map]
  omega

/-- Closure under Cartesian products: arithmetic-progression r-vectors with the same Delta
    yield an arithmetic-progression sequentially differential product with the same Delta. -/
theorem prod_isSeqDiff_of_arithProg {α β : Type} {P : GradedPoset α} {Q : GradedPoset β}
    {r s : Nat → Int} {r0 s0 delta : Int}
    (hP : P.IsSeqDiff r) (hQ : Q.IsSeqDiff s)
    (hr : ∀ i, (∃ x, P.rank x = i) → r i = r0 + (i : Int) * delta)
    (hs : ∀ j, (∃ y, Q.rank y = j) → s j = s0 + (j : Int) * delta) :
    (P.prod Q).IsSeqDiff (fun k => (r0 + s0) + (k : Int) * delta) := by
  refine ⟨prod_S2 hP.1 hQ.1, fun ⟨x, y⟩ => ?_⟩
  rw [prod_S3_eq]
  dsimp only [prod]
  have hp1 := hP.2 x
  have hq1 := hQ.2 y
  have hr1 := hr (P.rank x) ⟨x, rfl⟩
  have hs1 := hs (Q.rank y) ⟨y, rfl⟩
  have hmul : ((P.rank x + Q.rank y : Nat) : Int) * delta =
      (P.rank x : Int) * delta + (Q.rank y : Int) * delta := by
    have : ((P.rank x + Q.rank y : Nat) : Int) = (P.rank x : Int) + (Q.rank y : Int) := by omega
    rw [this, Int.add_mul]
  omega

/-- Converse for Cartesian products: if P and Q each have at least two ranks (rank 0 and rank 1)
    and P × Q is sequentially t-differential, then r, s, t are all arithmetic progressions
    with the same difference Delta = r 1 - r 0 = s 1 - s 0. -/
theorem prod_converse_arithProg {α β : Type} {P : GradedPoset α} {Q : GradedPoset β}
    {r s t : Nat → Int}
    (hP : P.IsSeqDiff r) (hQ : Q.IsSeqDiff s) (hPQ : (P.prod Q).IsSeqDiff t)
    (hP1 : ∃ x₁, P.rank x₁ = 1) (hQ1 : ∃ y₁, Q.rank y₁ = 1) :
    let delta := r 1 - r 0
    delta = s 1 - s 0 ∧
    (∀ i, (∃ x, P.rank x = i) → r i = r 0 + (i : Int) * delta) ∧
    (∀ j, (∃ y, Q.rank y = j) → s j = s 0 + (j : Int) * delta) ∧
    (∀ k, (∃ p, (P.prod Q).rank p = k) → t k = (r 0 + s 0) + (k : Int) * delta) := by
  intro delta
  obtain ⟨x₁, hx₁⟩ := hP1
  obtain ⟨y₁, hy₁⟩ := hQ1
  have hsum_eq : ∀ x y, r (P.rank x) + s (Q.rank y) = t (P.rank x + Q.rank y) := by
    intro x y
    have h1 := hPQ.2 (x, y)
    rw [prod_S3_eq] at h1
    dsimp only [prod] at h1
    have hp := hP.2 x
    have hq := hQ.2 y
    omega
  have hdelta_eq : delta = s 1 - s 0 := by
    have h1 := hsum_eq x₁ Q.bot
    have h2 := hsum_eq P.bot y₁
    rw [hx₁, Q.bot_rank, Nat.add_zero] at h1
    rw [P.bot_rank, hy₁, Nat.zero_add] at h2
    dsimp only [delta]
    omega
  have hP_reach : ∀ i, (∃ x, P.rank x = i) → ∀ i', i' ≤ i → ∃ x', P.rank x' = i' := by
    intro i ⟨x, hx⟩ i' hle
    suffices h : ∀ d x, P.rank x = i' + d → ∃ x', P.rank x' = i' by
      exact h (i - i') x (by omega)
    intro d
    induction d with
    | zero => intro x hx'; exact ⟨x, by omega⟩
    | succ d ih =>
      intro x hx'
      have hpos : 0 < P.rank x := by omega
      obtain ⟨y, hcov⟩ := P.rank_pred hpos
      have := P.cov_rank hcov
      exact ih y (by omega)
  have hQ_reach : ∀ j, (∃ y, Q.rank y = j) → ∀ j', j' ≤ j → ∃ y', Q.rank y' = j' := by
    intro j ⟨y, hy⟩ j' hle
    suffices h : ∀ d y, Q.rank y = j' + d → ∃ y', Q.rank y' = j' by
      exact h (j - j') y (by omega)
    intro d
    induction d with
    | zero => intro y hy'; exact ⟨y, by omega⟩
    | succ d ih =>
      intro y hy'
      have hpos : 0 < Q.rank y := by omega
      obtain ⟨z, hcov⟩ := Q.rank_pred hpos
      have := Q.cov_rank hcov
      exact ih z (by omega)
  have hr_ap : ∀ i, (∃ x, P.rank x = i) → r i = r 0 + (i : Int) * delta := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨xi1, hxi1⟩ := hi
      obtain ⟨xi, hxi⟩ := hP_reach (i + 1) ⟨xi1, hxi1⟩ i (Nat.le_succ i)
      have hih := ih ⟨xi, hxi⟩
      have h1 := hsum_eq xi1 Q.bot
      have h2 := hsum_eq xi y₁
      rw [hxi1, Q.bot_rank, Nat.add_zero] at h1
      rw [hxi, hy₁] at h2
      have hmul : ((i + 1 : Nat) : Int) * delta = (i : Int) * delta + delta := by
        have : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
        rw [this, Int.add_mul]
        omega
      omega
  have hs_ap : ∀ j, (∃ y, Q.rank y = j) → s j = s 0 + (j : Int) * delta := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨yj1, hyj1⟩ := hj
      obtain ⟨yj, hyj⟩ := hQ_reach (j + 1) ⟨yj1, hyj1⟩ j (Nat.le_succ j)
      have hih := ih ⟨yj, hyj⟩
      have h1 := hsum_eq P.bot yj1
      have h2 := hsum_eq x₁ yj
      rw [P.bot_rank, hyj1, Nat.zero_add] at h1
      rw [hx₁, hyj, Nat.add_comm 1 j] at h2
      have hmul : ((j + 1 : Nat) : Int) * delta = (j : Int) * delta + delta := by
        have : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
        rw [this, Int.add_mul]
        omega
      omega
  refine ⟨hdelta_eq, hr_ap, hs_ap, ?_⟩
  rintro k ⟨⟨x, y⟩, hk⟩
  have hrk : (P.prod Q).rank (x, y) = P.rank x + Q.rank y := rfl
  have heq := hsum_eq x y
  have hr1 := hr_ap (P.rank x) ⟨x, rfl⟩
  have hs1 := hs_ap (Q.rank y) ⟨y, rfl⟩
  have hk_eq : k = P.rank x + Q.rank y := by omega
  rw [hk_eq]
  have hmul : ((P.rank x + Q.rank y : Nat) : Int) * delta =
      (P.rank x : Int) * delta + (Q.rank y : Int) * delta := by
    have : ((P.rank x + Q.rank y : Nat) : Int) = (P.rank x : Int) + (Q.rank y : Int) := by omega
    rw [this, Int.add_mul]
  omega

end GradedPoset

end CartesianProducts

end SeqDiffDistributive

