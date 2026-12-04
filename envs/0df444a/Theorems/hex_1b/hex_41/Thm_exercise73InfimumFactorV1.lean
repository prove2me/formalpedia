-- Prove2me | Theorems.hex_1b.hex_41.Thm_exercise73InfimumFactorV1
-- name    : exercise73InfimumFactorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:08:49.053542+00:00
-- url     : https://prove2.me/theorems/1b411413-9ac8-5ea2-93bb-ca4bcc3e0432
-- title:
--   Exercise 7.3(i): the perpetual infimum transform
-- statement:
--   For the exact spectrally negative source process of Exercise 7.3, the lower-bounded perpetual infimum reward has expectation zero for negative extended derivative, and d beta divided by psi(beta) for nonnegative finite derivative d.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.3

import Theorems.hex_7f.hex_a0.Thm_Kyprianou_Ch07_allTimeInfimumLaplaceLimit
import Theorems.hex_5a.hex_50.Thm_Kyprianou_Ch07_clippedSecantInfimumFromExtendedDerivative
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_e8.hex_b2.Thm_Kyprianou_Ch04_runningInfimumExpRewardProperties
import Theorems.hex_b3.hex_ee.Thm_Kyprianou_Ch04_lowerBoundIffPositiveInfimumReward
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.WithTop
import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology
open Classical
set_option autoImplicit false

theorem exercise73InfimumFactorV1
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (psi : ℝ → ℝ) (drift : WithBot ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralNegative : Pi (Ioi 0) = 0)
    (hNotNegativeSubordinator : ¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w))
    (hLaplace : ∀ theta : ℝ, 0 ≤ theta →
      (∫ w, Real.exp (theta * X 1 w) ∂P) = Real.exp (psi theta))
    (hPsi0 : psi 0 = 0)
    (hDerivative : Tendsto
      (fun theta : ℝ => (((psi theta - psi 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds drift)) :
    let infFinite : Omega → Prop := fun w => ∃ M : ℝ, ∀ t : NNReal, -M ≤ X t w
    let infimum : Omega → ℝ := fun w => sInf {x : ℝ | ∃ t : NNReal, x = X t w}
    ∀ beta : ℝ, 0 < beta →
     ((drift < 0 →
        (∫ w, if infFinite w then Real.exp (beta * infimum w) else 0 ∂P) = 0) ∧
      (∀ d : ℝ, drift = (d : WithBot ℝ) → 0 ≤ d →
        (∫ w, if infFinite w then Real.exp (beta * infimum w) else 0 ∂P) =
          d * beta / psi beta)) := by sorry
