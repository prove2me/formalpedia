-- Prove2me | Theorems.hex_0b.hex_10.Thm_GlobalTheory_EtaProduct_proj_three
-- name    : GlobalTheory.EtaProduct.proj_three
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:06:19.287701+00:00
-- url     : https://prove2.me/theorems/0b1084e9-72f8-549d-9e8c-e84e747cac94
-- title:
--   Eta Product: proj three
-- statement:
--   The Eta Product construction uses the proj three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaTildeHeckeCharSplitMulSignOfNormFormula.lean#L146-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaTildeHeckeCharSplitMulSignOfNormFormula.lean#L146-L152

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct

theorem GlobalTheory.EtaProduct.proj_three {A : Type} [CommRing A] {r f : A} (hr : r * r = r) (hf : f * f = f) (hrf : r * f = 0)
    (h : (1 - r - f) * (1 - r - f) = 1 - r - f) (x : Aˣ) :
    x = GlobalTheory.InertTrivial.proj f hf x * GlobalTheory.InertTrivial.proj _ h x * GlobalTheory.InertTrivial.proj r hr x := by sorry
