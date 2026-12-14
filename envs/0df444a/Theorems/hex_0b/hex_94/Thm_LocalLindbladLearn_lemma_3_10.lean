-- Prove2me | Theorems.hex_0b.hex_94.Thm_LocalLindbladLearn_lemma_3_10
-- name    : LocalLindbladLearn.lemma_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:07.909266+00:00
-- url     : https://prove2.me/theorems/0b949cbf-285d-59e6-a70a-78fa1a891f7e
-- title:
--   Running time of coefficient recovery
-- statement:
--   There are absolute constants $C>0$ and $c_0$ such that for all $n,k\ge1$ and all PTM generator estimates $\hat L$: Algorithm 2 uses at most
--   $$C\,3^{c_0k}\,n^k$$
--   operations, and Algorithm 3, with any degree input $D$ and accuracy parameter $\eta$, uses at most
--   $$C\,3^{c_0k}\,(1+D)\,n^k$$
--   operations. With $D=\mathfrak d_{\mathrm{dis}}$ these are the bounds $\tilde O(3^{O(k)}n^k)$ and $\tilde O(3^{O(k)}(1+\mathfrak d_{\mathrm{dis}})n^k)$ of the paper.
--
--   Differences from the source:
--   - reading: classical running time → the unit-cost operation counts `alg2Cost`, `alg3Cost` (Eq. (22) evaluated per candidate over $4^{|S|}$ labels; aliases enumerated directly; hash-table steps for Algorithm 3); reason: the paper fixes no machine model; the counts follow the proof of Lemma 3.10
--   - reading: $\tilde O(3^{O(k)}n^k)$, $\tilde O(3^{O(k)}(1+\mathfrak d_{\mathrm{dis}})n^k)$ → $\le C\,3^{c_0k}n^k$, $\le C\,3^{c_0k}(1+D)n^k$ with absolute $C,c_0$; reason: no polylogarithmic factor arises in this operation count; the stated bound implies the $\tilde O$ form
--   - generalization: Algorithm 3 with input $\mathfrak d_{\mathrm{dis}}$ → any degree input $D$ and any $\eta$; reason: the bound is stated for every input; $D=\mathfrak d_{\mathrm{dis}}$ is the paper's case
--   - encoding: an $n$-qubit, $k$-local Lindbladian (with $n,k\ge1$ implicit) → hypotheses `1 ≤ n`, `1 ≤ k`; reason: nondegeneracy: excludes only the empty system and the Lindbladian with no terms
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Lemma 3.10, p. 33 (PDF 35)

import Mathlib
import Definitions.hex_b0.hex_4e.Def_LocalLindbladLearn_Recovery

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing

namespace LocalLindbladLearn

/-- Lemma 3.10 (Running time of coefficient recovery, p. 33, PDF 35), arXiv:2606.20535v3: there are
absolute constants `C > 0` and `c₀` such that, on any estimates `L̂`, Algorithm 2 uses at most
`C 3^{c₀k} nᵏ` operations and Algorithm 3 (with any degree input `D` and accuracy `η`) at most
`C 3^{c₀k} (1 + D) nᵏ` operations. -/
theorem lemma_3_10 :
    ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℕ, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      (alg2Cost n k : ℝ) ≤ C * (3 : ℝ) ^ (c₀ * k) * (n : ℝ) ^ k ∧
        ∀ (D : ℕ) (η : ℝ) (Lhat : Pauli n → Pauli n → ℝ),
          (alg3Cost k D η Lhat : ℝ) ≤ C * (3 : ℝ) ^ (c₀ * k) * (1 + (D : ℝ)) * (n : ℝ) ^ k := by sorry

end LocalLindbladLearn
