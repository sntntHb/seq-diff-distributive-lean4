# Complete Classification of Arithmetic-Progression Sequentially `r`-Differential Distributive Lattices (`ARXM-30092` Problem 44)

[![Verify Lean 4](https://github.com/sntntHb/seq-diff-distributive-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/seq-diff-distributive-lean4/actions/workflows/verify.yml)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24767108.svg)](https://doi.org/10.5281/zenodo.24767108)
[![Version DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24767109.svg)](https://doi.org/10.5281/zenodo.24767109)
[![unsolved-science PR #4088](https://img.shields.io/badge/unsolved--science-PR%20%234088-informational.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4088)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository resolves **Problem 44** of Dale R. Worley's *On the combinatorics of tableaux -- A notebook of open problems* ([arXiv:2509.25446v3](https://arxiv.org/abs/2509.25446v3), April 2026), originally posed by Richard P. Stanley (*Variations on differential posets*, 1990, Section 2 & Example 2.5), backed by a standalone pure Lean 4 (`v4.36.0`) core formalization and exhaustive pure-stdlib verification.

---

## Main Results

Let $L = J_{\mathrm{fin}}(Q)$ be a non-empty finitary distributive lattice ($Q \neq \emptyset$) that is sequentially $\mathbf{r}$-differential with an arithmetic-progression vector $r_k = r_0 + k\Delta$:

1. **Universal Bounds ($-2 \le \Delta \le 0$):** Via an exact covering-count step identity for order ideals and a canonical rank $4$ obstruction ruling out $\Delta \ge 1$, every such lattice satisfies $-2 \le \Delta \le 0$.
2. **No Other Finite Arithmetic-Progression Distributive Lattices ($\Delta < 0$):** Whenever $\Delta < 0$, $Q$ must be finite, $\Delta \in \{-2, -1\}$, and:
   * $\Delta = -2$ holds if and only if $Q$ is a finite antichain of size $m = r_0 \ge 1$, so $L \cong C_2^m = B_m$ with $r_k = m - 2k$ for $0 \le k \le m$.
   * $\Delta = -1$ holds if and only if $Q$ is a finite disjoint union of $m = r_0 \ge 1$ copies of the $2$-element chain $\mathbf{2}$, so $L \cong C_3^m$ with $r_k = m - k$ for $0 \le k \le 2m$.
   * Together with the rank $0$ lattice $C_1$ ($Q = \emptyset$), there are **no** other finite arithmetic-progression distributive differential posets — even under the strict-interior relaxation ($r_k = r_0 + k\Delta$ for $0 \le k \le N - 1$ with top-rank $r_N$ unconstrained).
3. **Zero Difference and Cartesian Products:** $\Delta = 0$ forces $Q$ to be infinite with $L \cong \mathbb{Y}^{r_0}$. Closure under Cartesian products (at common $\Delta$) and the converse when both factors have ranks $0$ and $1$ are proved in full generality.

---

## Key Covering-Count Step Identity

For any $I \in J_{\mathrm{fin}}(Q)$ and $x \in \min(Q \setminus I)$, set $I' = I \cup \{x\}$, let $A(I, x)$ be the set of upper covers $y \gtrdot x$ outside $I'$ whose strict lower elements all lie in $I'$, and let $B(I, x)$ be the set of maximal elements of $I$ strictly below $x$. Then

$$\big(c^+(I') - c^-(I')\big) - \big(c^+(I) - c^-(I)\big) = |A(I, x)| + |B(I, x)| - 2.$$

Evaluating at $I = \emptyset$ immediately gives $\Delta \ge -2$, evaluating at $I = \Lambda_x \setminus \{x\}$ forces $|\mathrm{cov}^-(x)| + |\mathrm{cov}^+(x)| = 1$ when $\Delta = -1$ (producing $C_3^m$), and tracking six disjoint addable-element subsets at rank $4$ contradicts $r_4 = r_0 + 4\Delta$ whenever $\Delta \ge 1$.

---

## Repository Contents

* [SeqDiffDistributive.lean](SeqDiffDistributive.lean) — Pure Lean 4 (`v4.36.0`) core formalization (3,489 lines, 620 declarations, zero external imports, standard axioms `[propext, Classical.choice, Quot.sound]` only).
* [verify_all.py](verify_all.py) — Independent pure-stdlib Python verifier checking all 2,451 non-isomorphic posets of size $0 \le n \le 7$, 103,656 step-identity triples, $C_2^m$ ($m \le 12$), $C_3^m$ ($m \le 8$), the rank $4$ obstruction, and 64 poset products.
* [paper/seq_diff_distributive.tex](paper/seq_diff_distributive.tex) — Standalone LaTeX manuscript with full proofs and 1990–2026 literature audit.
* `lean-toolchain`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Reproducibility and archival metadata.

## Reproducibility

```bash
lean SeqDiffDistributive.lean
python verify_all.py
```
