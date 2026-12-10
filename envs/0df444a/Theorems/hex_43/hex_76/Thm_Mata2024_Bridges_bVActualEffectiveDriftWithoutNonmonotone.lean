-- Prove2me | Theorems.hex_43.hex_76.Thm_Mata2024_Bridges_bVActualEffectiveDriftWithoutNonmonotone
-- name    : Mata2024.Bridges.bVActualEffectiveDriftWithoutNonmonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:42:52.228382+00:00
-- url     : https://prove2.me/theorems/43765ddb-4ca9-56db-a5f3-6d4cdf05bd21
-- title:
--   BV Actual Effective Drift Without Nonmonotone
-- statement:
--   BV Actual Effective Drift Without Nonmonotone. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_ae.hex_41.Thm_Noba2021_Bridges_bvActualResidualDriftSeries
import Theorems.hex_08.hex_70.Thm_Noba2021_Bridges_bvScaledMarginalConvergesToDrift
import Theorems.hex_b9.hex_0a.Thm_Noba2021_Bridges_locallySummableJumpPathDerivative
import Theorems.hex_aa.hex_d1.Thm_Noba2021_Bridges_residualDriftFromPathDerivative
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.bVActualEffectiveDriftWithoutNonmonotone {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hBV : Noba2021.BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν) :
    let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
    let J (ω : Ω) (s : ℝ≥0) := M.X s ω-Function.leftLim (fun u => M.X u ω) s
    ∀ᵐ ω ∂P,
      (∀ T : ℝ≥0, Summable (fun s : Ioc (0:ℝ≥0) T => |J ω s|)) ∧
      ∀ T : ℝ≥0, M.X T ω=b*(T:ℝ)+∑' s : Ioc (0:ℝ≥0) T,J ω s := by sorry
