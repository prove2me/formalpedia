-- Prove2me | Theorems.hex_29.hex_af.Thm_NullConeJT_stationary_action_determines_spin_and_curvature
-- name    : NullConeJT.stationary_action_determines_spin_and_curvature
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T05:02:58.963869+00:00
-- url     : https://prove2.me/theorems/29af81ee-24f9-5191-83da-811621d4d1b4
-- title:
--   JT gravity §2.1 — Eliminate the spin connection in the stationary action
-- statement:
--   For the oriented coordinate action in Eq. (2.2), assume a nondegenerate coframe, positive AdS radius, continuous constraints, and vanishing first variations under independent compactly supported tests of each multiplier. At every point in the domain the spin curvature equals $-2/L^2$, and a pair of connection coefficients satisfies the two torsion equations if and only if it is the original stationary connection at that point. This combines the interior variational result with the pointwise elimination of the spin variable.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.2), pointwise elimination of the connection. https://arxiv.org/html/2611.34924v1#S2.E2

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Set Function NullConeJT
open scoped Topology ContDiff

theorem NullConeJT.stationary_action_determines_spin_and_curvature (D : Set Point) (openD : IsOpen D) (e0 e1 spin : OneForm)
    (L : ℝ) (radius : 0 < L) (multipliers : Fin 3 → Point → ℝ) (φ : Point → ℝ)
    (boundary : ℝ) (nondegenerate : ∀ p ∈ D, wedge (e0 p) (e1 p) ≠ 0)
    (continuousConstraints : ∀ i, ContinuousOn (fun p => constraints e0 e1 spin L p i) D)
    (integrableDensity : IntegrableOn (density e0 e1 spin L multipliers φ) D)
    (stationary : ∀ (i : Fin 3) (test : Point → ℝ), ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ D →
      HasDerivAt (fun t => action D e0 e1 spin L
        (Function.update multipliers i (fun p => multipliers i p + t * test p)) φ boundary) 0 0) :
    ∀ p ∈ D, scalarCurvature e0 e1 spin p = -2 / L ^ 2 ∧
      ∀ connection : ℝ × ℝ,
        (exterior e0 p + wedge connection (e1 p) = 0 ∧
          exterior e1 p + wedge connection (e0 p) = 0) ↔ connection = spin p := by sorry
