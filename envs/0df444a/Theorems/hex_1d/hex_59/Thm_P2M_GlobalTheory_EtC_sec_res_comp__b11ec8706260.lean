-- Prove2me | Theorems.hex_1d.hex_59.Thm_P2M_GlobalTheory_EtC_sec_res_comp__b11ec8706260
-- name    : P2M_GlobalTheory_EtC_sec_res_comp__b11ec8706260
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:39.87568+00:00
-- url     : https://prove2.me/theorems/1d59ca8b-5e21-54b7-9161-cf795c00c78b
-- title:
--   P2 M Global Theory Et C sec res comp  b11ec8706260: P2 M Global Theory Et C sec res comp  b11ec8706260
-- statement:
--   The P2 M Global Theory Et C sec res comp  b11ec8706260 construction uses the P2 M Global Theory Et C sec res comp  b11ec8706260 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleModuleSheafSectionsCoprodBijective.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleModuleSheafSectionsCoprodBijective.lean#L8-L10

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecSigmaBijectiveStatement
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleModuleSheafSectionsCoprodBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem P2M_GlobalTheory_EtC_sec_res_comp__b11ec8706260 {R : Type} [CommRing R] {F : Shv R} {W V U : Scheme.{0}} (f : W ⟶ V) (g : V ⟶ U) (x : Sec F U) :
    Sec.res (f ≫ g) x = Sec.res f (Sec.res g x) := by sorry

alias «GlobalTheory».«EtC».«sec_res_comp'» := P2M_GlobalTheory_EtC_sec_res_comp__b11ec8706260
