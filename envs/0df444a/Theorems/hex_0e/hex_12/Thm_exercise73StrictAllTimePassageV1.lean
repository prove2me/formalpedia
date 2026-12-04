-- Prove2me | Theorems.hex_0e.hex_12.Thm_exercise73StrictAllTimePassageV1
-- name    : exercise73StrictAllTimePassageV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:15:37.505248+00:00
-- url     : https://prove2.me/theorems/0e1289c5-bdbf-5263-b828-47358d55874c
-- title:
--   Strict passage probabilities and maximal root for Exercise 7.3
-- statement:
--   For the exact source process of Exercise 7.3, the largest nonnegative exponent root is zero exactly when the extended right derivative is nonnegative, and strict passage across x has probability exp(-Phi0*x).
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.3

import Theorems.hex_71.hex_ce.Thm_Kyprianou_Ch03_upwardPassageProbabilityAndDrift
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.WithTop
import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem exercise73StrictAllTimePassageV1
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (psi : ℝ → ℝ) (Phi0 : ℝ) (drift : WithBot ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralNegative : Pi (Ioi 0) = 0)
    (hNotNegativeSubordinator : ¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w))
    (hLaplace : ∀ theta : ℝ, 0 ≤ theta →
      (∫ w, Real.exp (theta * X 1 w) ∂P) = Real.exp (psi theta))
    (hPsi0 : psi 0 = 0)
    (hDerivative : Tendsto
      (fun theta : ℝ => (((psi theta - psi 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds drift))
    (hPhi : 0 ≤ Phi0 ∧ psi Phi0 = 0 ∧
       ∀ theta : ℝ, 0 ≤ theta → psi theta = 0 → theta ≤ Phi0) :
    (Phi0 = 0 ↔ 0 ≤ drift) ∧ ∀ x : ℝ, 0 ≤ x →
      (P {w | ∃ t : NNReal, x < X t w}).toReal = Real.exp (-Phi0 * x) := by sorry
