-- Prove2me | Theorems.hex_18.hex_af.Thm_TrotterError_lemma_F_1
-- name    : TrotterError.lemma_F_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:57.927942+00:00
-- url     : https://prove2.me/theorems/18afe35f-b029-5771-8c74-28b900843dbc
-- title:
--   Lemma F.1 — power-law lattice sums Σ‖j‖^{−α} = O(n^{1−α/d}), O(log n), O(1); tail Σ_{‖j‖≥x} = O(x^{−(α−d)})
-- statement:
--   Let $d\ge1$ and $\alpha\ge0$. There are constants depending only on $d,\alpha$ such that for every finite $\Lambda\subseteq\mathbb Z^d$ with $n=|\Lambda|$: $\sum_{j\in\Lambda\setminus\{0\}}\|j\|_2^{-\alpha}\le Cn^{1-\alpha/d}$ if $\alpha<d$; $\le C\log n$ if $\alpha=d$ and $n\ge2$; $\le C$ if $\alpha>d$; and, for $\alpha>d$, $\sum_{j\in\Lambda,\|j\|_2\ge x}\|j\|_2^{-\alpha}\le C/x^{\alpha-d}$ for every $x>0$.
--
--   Differences from the source:
--   - generalization: Λ ⊆ R^d a d-dimensional square lattice of n qubits → Λ any finite subset of ℤ^d (one qubit per site); reason: a finite square lattice is such a set; the statement is required for each of them
--   - reading: O(n^{1−α/d}), O(log n), O(1), O(1/x^{α−d}) → for each clause one constant C depending only on (d, α), valid for all Λ (and all x > 0 in (230)); reason: the paper's O is uniform over lattices; d and α are fixed
--   - reading: O(log n) for α = d → for n ≥ 2; reason: log 1 = 0 while Λ = {j}, j ≠ 0, gives a positive sum; the asymptotic O(log n) is read for n ≥ 2
--   - encoding: 1/‖j‖₂^α → ‖j‖₂^{−α} as a real power; reason: same value for j ≠ 0, the only j summed
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Lemma F.1, p. 60

import Definitions.hex_fe.hex_e9.Def_TrotterError_PowerLaw

namespace TrotterError

/-- **Lemma F.1**, arXiv:1912.08854v3, p. 60. For an `n`-qubit `d`-dimensional lattice
`Λ ⊆ ℤ^d` (`n = |Λ|`), with constants depending only on `d` and `α`:
`Σ_{j ∈ Λ∖{0}} 1/‖j‖₂^α = O(n^{1−α/d})` for `0 ≤ α < d`, `O(log n)` for `α = d`, `O(1)` for
`α > d` (229); and for `α > d` and `x > 0`, `Σ_{j ∈ Λ, ‖j‖₂ ≥ x} 1/‖j‖₂^α = O(1/x^{α−d})` (230). -/
theorem lemma_F_1 (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 ≤ α) :
    (α < d → ∃ C : ℝ, ∀ Λ : Finset (Fin d → ℤ),
        ∑ j ∈ Λ.filter (fun j => j ≠ 0), l2 j ^ (-α) ≤ C * (Λ.card : ℝ) ^ (1 - α / d)) ∧
      (α = d → ∃ C : ℝ, ∀ Λ : Finset (Fin d → ℤ), 2 ≤ Λ.card →
        ∑ j ∈ Λ.filter (fun j => j ≠ 0), l2 j ^ (-α) ≤ C * Real.log Λ.card) ∧
      ((d : ℝ) < α → ∃ C : ℝ, ∀ Λ : Finset (Fin d → ℤ),
        ∑ j ∈ Λ.filter (fun j => j ≠ 0), l2 j ^ (-α) ≤ C) ∧
      ((d : ℝ) < α → ∃ C : ℝ, ∀ x : ℝ, 0 < x → ∀ Λ : Finset (Fin d → ℤ),
        ∑ j ∈ Λ.filter (fun j => x ≤ l2 j), l2 j ^ (-α) ≤ C * (1 / x ^ (α - d))) := by sorry

end TrotterError
