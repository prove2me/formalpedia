-- Prove2me | Theorems.hex_03.hex_1c.Thm_GlobalTheory_EtC_RedExists_nsmul_mod_of
-- name    : GlobalTheory.EtC.RedExists.nsmul_mod_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:51:15.657981+00:00
-- url     : https://prove2.me/theorems/031c4581-974f-54cd-ae15-68ed16bdd5e7
-- title:
--   Red Exists: nsmul mod of
-- statement:
--   The Red Exists construction uses the nsmul mod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistReductionResolutionMapGenerator.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistReductionResolutionMapGenerator.lean#L66-L73

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_d2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorThroughExtendScalarsZmod
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendChainMapAlongQuasiIsoKInjectiveStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_fc.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoExtendScalarsTateTwistAugmentationStatement
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_23.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistReductionResolutionMapGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RedExists

theorem GlobalTheory.EtC.RedExists.nsmul_mod_of {q : ℕ} {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M] (x : M) (n : ℕ) :
    n • x = (n % q) • x := by sorry
