-- Prove2me | Theorems.hex_37.hex_bd.Thm_Kyprianou_Ch08_StageB_actualSourceGouGrowthV1
-- name    : Kyprianou.Ch08.StageB.actualSourceGouGrowthV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:46:11.929951+00:00
-- url     : https://prove2.me/theorems/37bdcdd8-fe48-5b81-b762-92a934315794
-- title:
--   Actual source Laplace exponent exceeds every admissible linear bound eventually
-- statement:
--   The stated bound for the actual source process and OU transform.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_2e.hex_4a.Def_Kyprianou_Ch08_OriginDriftSign_v3
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_bd.hex_50.Thm_Kyprianou_Ch08_StageB_scaleOriginGivesLargeSlopeV1
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualSourceGouGrowthV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (b : ℝ) (hb : 0 < b)
    (hCase : ¬ HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure ∨
      (HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure ∧
        b < bvDrift (-D.triplet.drift) D.triplet.levyMeasure)) :
    ∀ᶠ θ : ℝ in atTop, b <
      tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure θ / θ := by sorry
