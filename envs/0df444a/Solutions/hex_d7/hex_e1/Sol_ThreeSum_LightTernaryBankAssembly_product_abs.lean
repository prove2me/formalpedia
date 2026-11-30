-- Prove2me | solution 1 for ThreeSum.LightTernaryBankAssembly.product_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:50:56.859001+00:00
-- url     : https://prove2.me/submissions/a084e391-5913-4d38-96d9-5ccf361fe700

import Definitions.hex_1f.hex_88.Def_Submission_ThreeSum_LightTernaryBankStages
import Definitions.hex_e8.hex_cb.Def_Submission_ThreeSum_LightTernaryProduct
import Definitions.hex_44.hex_21.Def_Submission_ThreeSum_LightTernaryBankAssembly
import Theorems.hex_6d.hex_b9.Thm_ThreeSum_LightTernaryBankAssembly_program_length
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_fe.hex_e1.Thm_ThreeSum_LightTernaryBankStages_forward_bound
import Theorems.hex_3a.hex_2c.Thm_ThreeSum_LightTernaryBankStages_program_length
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_a5.hex_07.Thm_ThreeSum_TernaryBankEnumeration_wordList_length
import Theorems.hex_42.hex_be.Thm_ThreeSum_TernaryBankEnumeration_wordList_sum
import Theorems.hex_06.hex_2e.Thm_ThreeSum_TernaryBankStageModel_forwardStage_zero
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_16.hex_60.Thm_ThreeSum_TernaryFrozenQueryStages_coords_zero
import Theorems.hex_0a.hex_61.Thm_ThreeSum_TernaryFrozenQueryStages_stageValue_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightTernaryBankStages.program_length
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_length
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_sum
attribute [local simp] ThreeSum.TernaryBankStageModel.forwardStage_zero
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.TernaryFrozenQueryStages.coords_zero
attribute [local simp] ThreeSum.TernaryFrozenQueryStages.stageValue_zero


attribute [local simp] ThreeSum.LightTernaryBankAssembly.program_length

set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryBankAssembly
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBankStageModel
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryQuery ThreeSum.TernaryFrozenQueryStages
open ThreeSum.LightTernaryBankSweep
set_option maxHeartbeats 6000000
variable {lim : Limits}
namespace ThreeSum.LightTernaryBankAssembly
theorem _root_.solution {N : ℕ} (F G : TritWord N→ℤ) (V : ℕ)
    (hF : ∀ R, |F R|≤(V : ℤ)) (hG : ∀ R, |G R|≤(V : ℤ)) (R : TritWord N) :
    |product F G R|≤(valueBound N V : ℤ) := by
  rw [product,abs_mul]
  have h1 := LightTernaryBankStages.forward_bound N le_rfl F V hF R
  have h2 := LightTernaryBankStages.forward_bound N le_rfl G V hG R
  simpa [valueBound,Nat.cast_mul] using mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
end ThreeSum.LightTernaryBankAssembly
