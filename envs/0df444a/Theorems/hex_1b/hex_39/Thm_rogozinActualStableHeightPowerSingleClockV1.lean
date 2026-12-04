-- Prove2me | Theorems.hex_1b.hex_39.Thm_rogozinActualStableHeightPowerSingleClockV1
-- name    : rogozinActualStableHeightPowerSingleClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:50:17.985875+00:00
-- url     : https://prove2.me/theorems/1b39be00-16d5-5448-bcad-ed0130703f82
-- title:
--   Actual stable ladder height power from one independent clock
-- statement:
--   The time power of an actual ladder exponent and stable finite-dimensional scaling give the height power from one rate-one independent exponential clock. Divide that clock by each discount rate, transport the path supremum, and take the continuous zero time-discount boundary.
-- source:
--   Kyprianou (2006), Chapter 7, Exercises 7.4 and 7.7

import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
import Mathlib
import Theorems.hex_e2.hex_23.Thm_Kyprianou_Ch03_expClockRationalBetweenV1
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_09.hex_ca.Thm_Kyprianou_Ch06_expClockSupremumActualLadderRatio
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem rogozinActualStableHeightPowerSingleClockV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (kappa : ℝ → ℝ → ℝ)
    (alpha rho c : ℝ) (ha : 0 < alpha) (hc : 0 < c)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ) ^ (1/alpha)) * X 1 w ∈ B})
    (hNonSub : ¬ IsSubordinatorProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hK : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℝ)
        else Real.exp (-a * ((tau.untopD 0 : NNReal):ℝ) -
          b * runningMaximum X (tau.untopD 0) w) ∂P) =
      Real.exp (-(t:ℝ) * kappa a b))
    (hTimePower : ∀ q : ℝ, 0 < q → kappa q 0 = c*q^rho)
    (hBoundary : ∀ l : ℝ, 0 < l →
      Tendsto (fun q => kappa q l) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (kappa 0 l)))
    (e : Omega → NNReal) (he : Measurable e)
    (hInd : IndepFun e (fun w t => X t w) P)
    (hExpOne : ∀ t : NNReal, P {w | t < e w} = ENNReal.ofReal (Real.exp (-(t:ℝ)))) :
    ∀ l : ℝ, 0 < l → kappa 0 l = l^(alpha*rho)*kappa 0 1 := by sorry
