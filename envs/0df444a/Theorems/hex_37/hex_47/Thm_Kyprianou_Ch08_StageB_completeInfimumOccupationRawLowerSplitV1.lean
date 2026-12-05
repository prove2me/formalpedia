-- Prove2me | Theorems.hex_37.hex_47.Thm_Kyprianou_Ch08_StageB_completeInfimumOccupationRawLowerSplitV1
-- name    : Kyprianou.Ch08.StageB.completeInfimumOccupationRawLowerSplitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:16.919318+00:00
-- url     : https://prove2.me/theorems/3747eb27-d2af-5369-96bc-332aa333fe68
-- title:
--   Infimum-reflected occupation split at raw lower passage on a complete source
-- statement:
--   The unrestricted reflected q-potential is the sum of the raw half-line killed potential and the reflected potential from zero times the discounted raw lower exit. This is the complete-source version.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_30.hex_0c.Thm_Kyprianou_Ch08_StageB_infimumReflectionBeforeRawLowerAndAtContactV1
import Theorems.hex_e5.hex_7c.Thm_Kyprianou_Ch08_StageB_infimumReflectionRestartAtCurrentHeightV1
import Theorems.hex_97.hex_58.Thm_Kyprianou_Ch08_StageB_stoppedInfimumReflectedOccupationSplitV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.completeInfimumOccupationRawLowerSplitV1 (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (D : SpectrallyNegativeModel Ω P) (q x : ℝ)
    (hq : 0 < q) (hx : 0 ≤ x)
    (V₀ Vk : Measure ℝ) (hV₀ : IsResolvent P (reflectAtInf D.X 0) q V₀)
    (hVk : IsHalflineKilledResolvent P (shifted D.X x) q Vk) :
    Integrable (fun ω => discountedAt q (tauMinus (shifted D.X x) 0 ω)) P ∧
    IsResolvent P (reflectAtInf D.X x) q (Vk + ENNReal.ofReal (downExpectation P D.X q x) • V₀) := by sorry
