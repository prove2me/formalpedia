-- Prove2me | Theorems.hex_25.hex_55.Thm_P2M_GlobalTheory_EtC_PicSpec_res__d_919fc726c91a
-- name    : P2M_GlobalTheory_EtC_PicSpec_res__d_919fc726c91a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:35:52.336165+00:00
-- url     : https://prove2.me/theorems/2555b17b-4c38-5ec6-942e-68a561a06601
-- title:
--   P2 M Global Theory Et C Pic Spec res  d 919fc726c91a: P2 M Global Theory Et C Pic Spec res  d 919fc726c91a
-- statement:
--   The P2 M Global Theory Et C Pic Spec res  d 919fc726c91a construction uses the P2 M Global Theory Et C Pic Spec res  d 919fc726c91a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneralLinearGroupDetMapFinOne.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneralLinearGroupDetMapFinOne.lean#L29-L32

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_38.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneralLinearGroupDetMapFinOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PicSpec

theorem P2M_GlobalTheory_EtC_PicSpec_res__d_919fc726c91a {R : Type} [CommRing R] (F : Shv R) : resι R F ≫ (res R F).d 0 1 = 0 := by sorry

alias «GlobalTheory».«EtC».«PicSpec».«resι_d» := P2M_GlobalTheory_EtC_PicSpec_res__d_919fc726c91a
