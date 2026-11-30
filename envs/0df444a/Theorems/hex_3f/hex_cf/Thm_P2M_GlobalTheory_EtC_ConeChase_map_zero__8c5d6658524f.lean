-- Prove2me | Theorems.hex_3f.hex_cf.Thm_P2M_GlobalTheory_EtC_ConeChase_map_zero__8c5d6658524f
-- name    : P2M_GlobalTheory_EtC_ConeChase_map_zero__8c5d6658524f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:39:37.814797+00:00
-- url     : https://prove2.me/theorems/3fcff46c-8659-587a-9362-107ebf9a6db3
-- title:
--   P2 M Global Theory Et C Cone Chase map zero  8c5d6658524f: P2 M Global Theory Et C Cone Chase map zero  8c5d6658524f
-- statement:
--   The P2 M Global Theory Et C Cone Chase map zero  8c5d6658524f construction uses the P2 M Global Theory Et C Cone Chase map zero  8c5d6658524f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeResolutionLocalChaseOnSupport.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeResolutionLocalChaseOnSupport.lean#L30-L31

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExactStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_ae.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppoStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeResolutionLocalChaseOnSupport
import Theorems.hex_07.hex_c8.Thm_P2M_GlobalTheory_EtC_SuppAcyc_map_zero__19ed899b4c98

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeChase
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_ConeChase_map_zero__8c5d6658524f {F G : Shv R} (a : F ⟶ G) {U : Scheme.{0}} :
    Sec.map a (0 : Sec F U) = 0 := by sorry

alias «GlobalTheory».«EtC».«ConeChase».«map_zero'» := P2M_GlobalTheory_EtC_ConeChase_map_zero__8c5d6658524f
