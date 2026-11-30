-- Prove2me | solution 1 for GlobalTheory.WeberCongruence.sub_mem_nonunits_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:36:29.193455+00:00
-- url     : https://prove2.me/submissions/9daf113e-4ba1-4bf5-8406-787a70990dbd

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_62.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFieldCmCurvesUnitDiscriminant
import Definitions.hex_29.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPComplexMultiplicationCongruenceModPrStatement
import Definitions.hex_ae.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctModStatement
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantCongruencesImaginaryQuadratic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.WeberCongruence
namespace GlobalTheory.WeberCongruence
theorem _root_.solution (W : ValuationSubring ℂ) (x y : W) :
    (x : ℂ) - y ∈ W.nonunits ↔ IsLocalRing.residue W x = IsLocalRing.residue W y := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  rfl
end GlobalTheory.WeberCongruence
