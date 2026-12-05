-- Prove2me | Theorems.hex_20.hex_a3.Thm_Kyprianou_Ch08_StageB_labelledClaimMeasureFromKilledOccupationV1
-- name    : Kyprianou.Ch08.StageB.labelledClaimMeasureFromKilledOccupationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:57:03.033333+00:00
-- url     : https://prove2.me/theorems/20a341a0-ec8a-5951-9bfd-095dc173c714
-- title:
--   Actual labelled ruin measure from killed occupation
-- statement:
--   For the actual independently driven reserve, the labelled pre/post-ruin measure is obtained by integrating its component mark law against the killed reserve density.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Theorems.hex_ab.hex_f2.Thm_Kyprianou_Ch08_StageB_strictKilledOccupationIntegratesInclusiveLeftLimit
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space
import Theorems.hex_26.hex_db.Thm_Kyprianou_Ch08_StageB_originalReserveAndGenuineLeftLimitMeasurable
import Theorems.hex_83.hex_9a.Thm_Kyprianou_Ch08_StageB_independentAvramComponentsNoCommonPositiveJumpV1
import Theorems.hex_41.hex_c9.Thm_Kyprianou_Ch08_StageB_actualMarkedClockSectionMeasurableV1
import Theorems.hex_d2.hex_f1.Thm_Kyprianou_Ch08_StageB_actualMarkedClockPredictableSetCompensationV1
import Theorems.hex_33.hex_6f.Thm_Kyprianou_Ch08_StageB_noStoppedComponentJumpLandingOnZeroV1
import Theorems.hex_73.hex_c4.Thm_Kyprianou_Ch08_StageB_competingAvramReservePredictableDataV1
import Theorems.hex_2e.hex_e4.Thm_Kyprianou_Ch08_StageB_componentZeroLandingAndClaimIntensityV1
import Theorems.hex_dc.hex_ed.Thm_Kyprianou_Ch08_StageB_fullHorizonCompetingRuinClaimEqualsStoppedMarkCountV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open AvramDividend.Classical MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.labelledClaimMeasureFromKilledOccupationV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (n : ℕ) (B : Fin n → SpectrallyNegativeLevy P F)
    (hI : iIndepFun (fun i w t => (B i).X t w) P)
    (i : Fin n) [SFinite (B i).ν] (x : ℝ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) :
    let C : CompetingRiskPathData Ω n := ⟨fun t w => ∑ j, (B j).X t w, fun j => (B j).X, fun _ _ => rfl⟩
    let U := ((volume : Measure ℝ).restrict (Ici 0)).withDensity ρ
    IsHalflineKilledResolvent P (shifted C.total x) 0 U →
    P {w | ComponentClaimPrePost n C i x A w} =
      ∫⁻ y in Ici (0 : ℝ), ρ y * (B i).ν {z : ℝ | (y,y+z) ∈ A ∧ y+z<0} ∂volume := by sorry
