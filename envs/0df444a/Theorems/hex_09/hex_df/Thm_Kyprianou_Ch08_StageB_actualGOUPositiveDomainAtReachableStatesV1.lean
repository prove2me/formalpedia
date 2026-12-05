-- Prove2me | Theorems.hex_09.hex_df.Thm_Kyprianou_Ch08_StageB_actualGOUPositiveDomainAtReachableStatesV1
-- name    : Kyprianou.Ch08.StageB.actualGOUPositiveDomainAtReachableStatesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:50:24.705699+00:00
-- url     : https://prove2.me/theorems/09df0545-6afd-5f16-9c21-d6961f4d036a
-- title:
--   Positive H domain and room at each reachable actual OU state
-- statement:
--   The stated bound for the actual source process and OU transform.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_37.hex_bd.Thm_Kyprianou_Ch08_StageB_actualSourceGouGrowthV1
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_8e.hex_72.Thm_Kyprianou_Ch08_StageB_source_gou_log_jumps_give_local_psi_quotient
import Theorems.hex_fc.hex_a6.Thm_Kyprianou_Ch08_StageB_exponentPrimitiveEventuallyAffineLowerV1
import Theorems.hex_99.hex_c5.Thm_Kyprianou_Ch08_StageB_mellinHIntegrableOfAffineExponentV1
import Theorems.hex_32.hex_cb.Thm_Kyprianou_Ch08_StageB_gouHStrictlyPositiveOnDomainV1
import Theorems.hex_94.hex_20.Thm_Kyprianou_Ch08_StageB_actualGouBVReachableUpperBoundV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualGOUPositiveDomainAtReachableStatesV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) (a y : ℝ) (ha : 0 < a) (hy : y ≤ a)
    (hLog : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure)
    (hCase : ¬ HasBoundedVariationTriplet M.driver.gaussianCoefficient M.driver.triplet.levyMeasure ∨
      (HasBoundedVariationTriplet M.driver.gaussianCoefficient M.driver.triplet.levyMeasure ∧
        M.meanReversion*a < bvDrift (-M.driver.triplet.drift) M.driver.triplet.levyMeasure))
    (q : ℝ) (hq : 0 < q) :
    let ψ := tripletLaplace (-M.driver.triplet.drift) M.driver.gaussianCoefficient M.driver.triplet.levyMeasure
    let r := M.meanReversion
    IsGOUPositiveHDomain ψ r q y a ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, ∃ b > GOUPath M y t w, HIsIntegrable ψ r (q/r) b) := by sorry
