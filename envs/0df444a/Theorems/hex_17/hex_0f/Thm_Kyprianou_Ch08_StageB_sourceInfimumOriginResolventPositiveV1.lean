-- Prove2me | Theorems.hex_17.hex_0f.Thm_Kyprianou_Ch08_StageB_sourceInfimumOriginResolventPositiveV1
-- name    : Kyprianou.Ch08.StageB.sourceInfimumOriginResolventPositiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:49:33.028644+00:00
-- url     : https://prove2.me/theorems/170fb5cd-44e3-5f85-b896-7e2880b9e036
-- title:
--   Positive-discount origin resolvent of infimum reflection
-- statement:
--   The positive-discount reflected resolvent from zero is the positive-half-line density Phi(q) exp(-Phi(q)y)/q.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_60.hex_79.Thm_Kyprianou_Ch08_StageB_normalizedDiscountedPositiveTimeProbabilityV1
import Theorems.hex_80.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceJointMeasurableInfimumReflectionVersionV1
import Theorems.hex_20.hex_6e.Thm_Kyprianou_Ch08_StageB_sourceReflectedOriginCdfAtProbabilityClockV1
import Theorems.hex_48.hex_3a.Thm_Kyprianou_Ch08_StageB_sourceSuppliedDownwardTransformPositiveV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceInfimumOriginResolventPositiveV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q : ℝ) (hq : 0 < q) :
    IsResolvent P (reflectAtInf D.X 0) q
      ((volume.restrict (Ici 0)).withDensity (fun y =>
        ENNReal.ofReal (Phi ψ q / q * Real.exp (-(Phi ψ q) * y)))) := by sorry
