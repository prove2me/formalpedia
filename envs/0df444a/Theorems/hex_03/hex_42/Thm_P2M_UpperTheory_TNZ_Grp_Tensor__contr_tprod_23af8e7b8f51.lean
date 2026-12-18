-- Prove2me | Theorems.hex_03.hex_42.Thm_P2M_UpperTheory_TNZ_Grp_Tensor__contr_tprod_23af8e7b8f51
-- name    : P2M_UpperTheory_TNZ_Grp_Tensor__contr_tprod_23af8e7b8f51
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:22:57.207484+00:00
-- url     : https://prove2.me/theorems/03421f81-a324-5327-b7e1-f20a6b72a3b3
-- title:
--   P2 M Upper Theory TNZ Grp Tensor  contr tprod 23af8e7b8f51: P2 M Upper Theory TNZ Grp Tensor  contr tprod 23af8e7b8f51
-- statement:
--   The P2 M Upper Theory TNZ Grp Tensor  contr tprod 23af8e7b8f51 construction uses the P2 M Upper Theory TNZ Grp Tensor  contr tprod 23af8e7b8f51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Tensor2.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Tensor2.lean#L51-L54

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_e6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivPiExteriorTensorBlockLevi
import Definitions.hex_c6.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Tensor2
import Theorems.hex_fc.hex_4c.Thm_Formalism_L2_FormalSeriesBounds_Sys_contr
import Theorems.hex_b1.hex_a1.Thm_GlobalTheory_TwistDet_IsSub_erase
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct
open Module
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.Tensor₂
variable {ι : Type} [Fintype ι] [hd : DecidableEq ι] {Y : ι → Type} [∀ b, AddCommGroup (Y b)]
  [∀ b, Module ℂ (Y b)]

theorem P2M_UpperTheory_TNZ_Grp_Tensor__contr_tprod_23af8e7b8f51 (a : ι) (φ : ∀ b, Module.Dual ℂ (Y b)) (x : ∀ b, Y b) :
    contr a φ (PiTensorProduct.tprod ℂ x) = (∏ b ∈ Finset.univ.erase a, φ b (x b)) • x a := by sorry

alias «UpperTheory».«TNZ».«Grp».«Tensor₂».«contr_tprod» := P2M_UpperTheory_TNZ_Grp_Tensor__contr_tprod_23af8e7b8f51
