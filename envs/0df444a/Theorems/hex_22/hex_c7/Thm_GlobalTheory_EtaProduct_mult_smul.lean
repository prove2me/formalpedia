-- Prove2me | Theorems.hex_22.hex_c7.Thm_GlobalTheory_EtaProduct_mult_smul
-- name    : GlobalTheory.EtaProduct.mult_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:03:17.0816+00:00
-- url     : https://prove2.me/theorems/22c756e9-d5fa-53e8-b27c-8700c0a80e7d
-- title:
--   Eta Product: mult smul
-- statement:
--   The Eta Product construction uses the mult smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaTildeHeckeCharSplitMulSignOfNormFormula.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaTildeHeckeCharSplitMulSignOfNormFormula.lean#L23-L26

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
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
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.EtaProduct.mult_smul (s : E ≃ₐ[ℚ] E) (Q : HeightOneSpectrum (𝓞 E)) (hQ : s • Q.asIdeal = Q.asIdeal) (B : Ideal (𝓞 E)) :
    multiplicity Q.asIdeal (s • B) = multiplicity Q.asIdeal B := by sorry
