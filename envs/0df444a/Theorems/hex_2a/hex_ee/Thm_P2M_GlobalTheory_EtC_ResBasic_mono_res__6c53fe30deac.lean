-- Prove2me | Theorems.hex_2a.hex_ee.Thm_P2M_GlobalTheory_EtC_ResBasic_mono_res__6c53fe30deac
-- name    : P2M_GlobalTheory_EtC_ResBasic_mono_res__6c53fe30deac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:49.652351+00:00
-- url     : https://prove2.me/theorems/2aee1183-a3e4-545c-92d9-b4d2c653f330
-- title:
--   P2 M Global Theory Et C Res Basic mono res  6c53fe30deac: P2 M Global Theory Et C Res Basic mono res  6c53fe30deac
-- statement:
--   The P2 M Global Theory Et C Res Basic mono res  6c53fe30deac construction uses the P2 M Global Theory Et C Res Basic mono res  6c53fe30deac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafProperties.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafProperties.lean#L20-L24

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_28.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ResBasic
variable (R : Type) [CommRing R]

theorem P2M_GlobalTheory_EtC_ResBasic_mono_res__6c53fe30deac (F : Shv R) : Mono (resι R F) := by sorry

alias «GlobalTheory».«EtC».«ResBasic».«mono_resι» := P2M_GlobalTheory_EtC_ResBasic_mono_res__6c53fe30deac
