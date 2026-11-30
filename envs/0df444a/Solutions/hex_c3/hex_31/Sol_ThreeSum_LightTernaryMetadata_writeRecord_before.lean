-- Prove2me | solution 1 for ThreeSum.LightTernaryMetadata.writeRecord_before
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:24:35.808369+00:00
-- url     : https://prove2.me/submissions/31fac384-aff9-457b-acee-924538cc8027

import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_46.hex_a4.Def_Submission_ThreeSum_LightTernaryMetadata
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_ed.hex_5e.Thm_ThreeSum_SubsetAddress_IsMask_high
import Theorems.hex_ec.hex_ec.Thm_ThreeSum_SubsetAddress_IsMask_low
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero



set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryMetadata
open Light ThreeSum.LightSubsetAddress ThreeSum.MaskErase
set_option maxHeartbeats 3000000
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightTernaryMetadata
theorem _root_.solution {μ : ℕ → ℤ} {base n j k W low high m : ℕ}
    {q z0 z1 v : ℤ} (hk : k < j) (hj : j < n)
    (h : RecordAt μ base n k W low high m) :
    RecordAt (writeRecord μ base n j q z0 z1 v) base n k W low high m := by
  rcases h with ⟨h0,h1,h2,h3⟩
  unfold RecordAt writeRecord
  simp only [Function.update_apply]
  split_ifs <;> omega
end ThreeSum.LightTernaryMetadata
