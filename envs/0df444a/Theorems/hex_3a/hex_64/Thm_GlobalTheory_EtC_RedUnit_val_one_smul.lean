-- Prove2me | Theorems.hex_3a.hex_64.Thm_GlobalTheory_EtC_RedUnit_val_one_smul
-- name    : GlobalTheory.EtC.RedUnit.val_one_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T00:37:42.449211+00:00
-- url     : https://prove2.me/theorems/3a648a7e-4dc7-5f47-adda-554f4f0bdb40
-- title:
--   Red Unit: val one smul
-- statement:
--   The Red Unit construction uses the val one smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCoefficientReductionUnitClass.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCoefficientReductionUnitClass.lean#L26-L33

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_de.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistUnitClassRootClassSpecStatement
import Definitions.hex_be.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImageCocycleSemilinearSheafComplexMapStatement
import Definitions.hex_9b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdPropertiesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_05.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistReductionResolutionMapGeneratorStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_aa.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCoefficientReductionUnitClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RedUnit

theorem GlobalTheory.EtC.RedUnit.val_one_smul {q : ℕ} [NeZero q] {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M] (y : M) :
    (1 : ZMod q).val • y = y := by sorry
