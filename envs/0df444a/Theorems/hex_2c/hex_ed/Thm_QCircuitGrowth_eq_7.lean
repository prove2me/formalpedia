-- Prove2me | Theorems.hex_2c.hex_ed.Thm_QCircuitGrowth_eq_7
-- name    : QCircuitGrowth.eq_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:43.207707+00:00
-- url     : https://prove2.me/theorems/2cedfb69-61d1-52bf-a693-be857bccf1a4
-- title:
--   Eq. (7) — $d^B(k_1+k_2)\le d^B(k_1)+d^B(k_2)$
-- statement:
--   For every $n$, every architecture $B$ and all $k_1,k_2\ge0$, since a $(k_1+k_2)$-block circuit is the product of a $k_1$-block and a $k_2$-block circuit,
--
--   $$d^B(k_1+k_2)\le d^B(k_1)+d^B(k_2).$$
--
--   Subadditivity, together with monotonicity, drives the lower bound of Eq. (9).
--
--   Differences from the source:
--   - encoding: semialgebraic dimension of a set A ⊆ SU(2^n) → Krull dimension of ℝ[X]/I(A), I(A) the real polynomials in the real and imaginary parts of the entries vanishing on A, valued in WithBot ℕ∞; reason: this is the dimension of a semialgebraic set (Bochnak–Coste–Roy, Def. 2.8.1) and equals the dimension of its Zariski closure, as the paper notes citing [5]; same values
--   - generalization: n-qubit gates built from two-qubit gates, so n ≥ 2 (standing assumption, p. 1) → every n ∈ ℕ; reason: for n ≤ 1 there are no two-qubit gates, every architecture has no slots and U^B(k) = U(0) = {𝟙}; the statement holds there as well and specializes to the source for n ≥ 2
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Eq. (7), p. 1

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

namespace QCircuitGrowth

/-- Eq. (7) (arXiv:2205.05668v1, p. 1): `d^B(k₁ + k₂) ≤ d^B(k₁) + d^B(k₂)`. -/
theorem eq_7 {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) :
    dimB B (k₁ + k₂) ≤ dimB B k₁ + dimB B k₂ := by sorry

end QCircuitGrowth
