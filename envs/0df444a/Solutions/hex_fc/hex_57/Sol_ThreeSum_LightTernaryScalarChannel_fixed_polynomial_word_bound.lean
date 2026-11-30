-- Prove2me | solution 1 for ThreeSum.LightTernaryScalarChannel.fixed_polynomial_word_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:38:00.73523+00:00
-- url     : https://prove2.me/submissions/98919d9b-23f2-4780-9567-922f4a4c7159

import Definitions.hex_55.hex_b7.Def_Submission_ThreeSum_TernaryWeightChannels
import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Definitions.hex_12.hex_74.Def_Submission_ThreeSum_LightTernaryScalarChannel
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_71.hex_be.Thm_ThreeSum_LightFixedArithmetic_Circuit_bound_polynomial
import Theorems.hex_82.hex_33.Thm_ThreeSum_LightFixedArithmetic_Circuit_coefficient_pos
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_2e.hex_aa.Thm_ThreeSum_LightTernaryWeightedHistogram_total_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_19.hex_7f.Thm_ThreeSum_TernaryWeightChannels_leftMoment_eval
import Theorems.hex_42.hex_20.Thm_ThreeSum_TernaryWeightChannels_powerCircuit_eval
import Theorems.hex_f3.hex_a6.Thm_ThreeSum_TernaryWeightChannels_rightMoment_eval
import Theorems.hex_b3.hex_98.Thm_ThreeSum_TernaryWeightChannels_scalarPower_eval
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightHistogram.count_zero
attribute [local simp] ThreeSum.LightTernaryWeightedHistogram.total_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryWeightChannels.leftMoment_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.powerCircuit_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.rightMoment_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.scalarPower_eval



set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryScalarChannel
open Light LightFixedArithmetic TernaryWeightChannels
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightTernaryScalarChannel
theorem _root_.solution (e : Circuit) (U : ℕ) :
    max (U : ℤ) (e.bound U)≤(e.coefficient+1)*((U : ℤ)+1)^(e.degree+1) := by
  have hU : (0 : ℤ)≤U := by positivity
  have hb : (1 : ℤ)≤U+1 := by omega
  have hc := e.coefficient_pos
  have hp : ((U : ℤ)+1)^e.degree≤((U : ℤ)+1)^(e.degree+1) :=
    pow_le_pow_right₀ hb (by omega)
  have hp1 : (U : ℤ)+1≤((U : ℤ)+1)^(e.degree+1) := by
    simpa using (pow_le_pow_right₀ hb (show 1≤e.degree+1 by omega))
  have hpow0 : (0 : ℤ)≤((U : ℤ)+1)^(e.degree+1) := by positivity
  apply max_le
  · nlinarith
  · exact (e.bound_polynomial hU).trans
      ((mul_le_mul_of_nonneg_left hp (by omega)).trans (by nlinarith))
end ThreeSum.LightTernaryScalarChannel
