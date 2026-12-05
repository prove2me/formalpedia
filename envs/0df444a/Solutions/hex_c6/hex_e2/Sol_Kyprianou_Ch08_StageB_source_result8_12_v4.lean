-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_result8_12_v4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:07:17.975483+00:00
-- url     : https://prove2.me/submissions/3b2f5eb9-2aa1-4359-8afb-fc88b16ca929
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_73.hex_10.Def_Kyprianou_Ch08_GOUCompletion_v4
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_98.hex_96.Thm_Kyprianou_Ch08_StageB_source_gou_construction_on_complete_v1
import Theorems.hex_72.hex_2f.Thm_Kyprianou_Ch08_StageB_source_gou_conditional_transform_v1

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : sourceCertificate_result8_12_v4 := by
  intro Ω _ P _ D reversion a y hrev ha hy hlog hBV
  letI : IsProbabilityMeasure P.completion := ⟨by change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
  obtain ⟨Dc, hX, htr, hσ⟩ := sourceSNModelCompletionV1 Ω P D
  refine ⟨Dc, hX, htr, hσ,
    source_gou_construction_on_complete_v1 (NullMeasurableSpace Ω P) P.completion Dc reversion hrev, ?_⟩
  intro M hMd hMrev
  have hMl : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure := by
    rwa [hMd, htr]
  have hMBV :
      ¬ HasBoundedVariationTriplet M.driver.gaussianCoefficient M.driver.triplet.levyMeasure ∨
      (HasBoundedVariationTriplet M.driver.gaussianCoefficient M.driver.triplet.levyMeasure ∧
        M.meanReversion * a < bvDrift (-M.driver.triplet.drift) M.driver.triplet.levyMeasure) := by
    rwa [hMd, hMrev, htr, hσ]
  have h := source_gou_conditional_transform_v1
    (NullMeasurableSpace Ω P) P.completion M a y ha hy hMl hMBV
  simpa only [hMd, htr, hσ] using h
