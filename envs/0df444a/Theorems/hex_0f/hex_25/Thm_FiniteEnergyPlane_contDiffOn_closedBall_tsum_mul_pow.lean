-- Prove2me | Theorems.hex_0f.hex_25.Thm_FiniteEnergyPlane_contDiffOn_closedBall_tsum_mul_pow
-- name    : FiniteEnergyPlane.contDiffOn_closedBall_tsum_mul_pow
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T14:46:35.631083+00:00
-- url     : https://prove2.me/theorems/0f258964-20a8-46f9-a5c8-befe1d4ddc9f
-- title:
--   Power series with rapidly decreasing coefficients are smooth on the closed unit disk
-- statement:
--   Let $(a_n)_{n\ge 0}$ be complex numbers decaying faster than every power of $n$: for every $m\in\mathbb{N}$ there is $C_m$ with $|a_n|\,n^m\le C_m$ for all $n$. Then
--   $$F(z)=\sum_{n\ge0}a_n z^n$$
--   is smooth (as a function of the real variables $s,t$, $z=s+it$) on the closed unit disk $\overline{D}$, with derivatives at boundary points taken within $\overline{D}$, and holomorphic in the open disk $D$.
--
--   Role: boundary data with rapidly decreasing Fourier coefficients give holomorphic functions on the disk that are smooth up to the boundary.
--
--   **Formalization Note** The sum is `tsum`; smoothness is `ContDiffOn ℝ ∞ _ (closedBall 0 1)` and holomorphy is `DifferentiableOn ℂ _ (ball 0 1)`.
-- source:
--   Standard; used for the disk Riemann–Hilbert problem in U. Hryniewicz, J. Symplectic Geom. 12 (2014), § 3

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- If the coefficients `aₙ` decay faster than every power of `n`, the power series `∑ aₙ zⁿ` is
smooth on the closed unit disk and holomorphic in the open disk. -/
theorem contDiffOn_closedBall_tsum_mul_pow (a : ℕ → ℂ)
    (ha : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ * (n : ℝ) ^ m ≤ C) :
    ContDiffOn ℝ ∞ (fun z : ℂ => ∑' n, a n * z ^ n) (closedBall 0 1) ∧
      DifferentiableOn ℂ (fun z : ℂ => ∑' n, a n * z ^ n) (ball 0 1) := by
  sorry

end FiniteEnergyPlane
