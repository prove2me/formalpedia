-- Prove2me | Theorems.hex_11.hex_15.Thm_NullConeJT_multiplier_stationarity_implies_constant_curvature
-- name    : NullConeJT.multiplier_stationarity_implies_constant_curvature
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:56:26.9195+00:00
-- url     : https://prove2.me/theorems/111548ca-c26a-5b42-a475-b3976c965b54
-- title:
--   JT gravity §2.1 — Torsion and curvature from the multiplier variations
-- statement:
--   In an oriented chart, take a nondegenerate coframe, positive AdS radius $L$, continuous constraint coefficients and integrable action density on an open domain. Hold the boundary contribution fixed and vary each of $Y_0$, $Y_1$, and $\Phi$ separately against every smooth compactly supported test. If these first variations vanish, both torsion components vanish and the spin curvature satisfies $\mathrm d\omega=-L^{-2}e^0\wedge e^1$. Its two-dimensional coframe contraction is $R=-2/L^2$. The scalar matter field can be arbitrary subject to the indicated integrability of the action density.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.2) and its Euler–Lagrange consequences. https://arxiv.org/html/2611.34924v1#S2.E2

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Function NullConeJT
open scoped Topology ContDiff

theorem NullConeJT.multiplier_stationarity_implies_constant_curvature (D : Set Point) (openD : IsOpen D) (e0 e1 spin : OneForm)
    (L : ℝ) (radius : 0 < L) (multipliers : Fin 3 → Point → ℝ)
    (φ : Point → ℝ) (boundary : ℝ)
    (nondegenerate : ∀ p ∈ D, wedge (e0 p) (e1 p) ≠ 0)
    (continuousConstraints : ∀ i, ContinuousOn (fun p => constraints e0 e1 spin L p i) D)
    (integrableDensity : IntegrableOn (density e0 e1 spin L multipliers φ) D)
    (stationary : ∀ (i : Fin 3) (test : Point → ℝ), ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ D →
      HasDerivAt (fun t => action D e0 e1 spin L
        (Function.update multipliers i (fun p => multipliers i p + t * test p)) φ boundary) 0 0) :
    ∀ p ∈ D, (∀ i, constraints e0 e1 spin L p i = 0) ∧
      scalarCurvature e0 e1 spin p = -2 / L^2 := by sorry
