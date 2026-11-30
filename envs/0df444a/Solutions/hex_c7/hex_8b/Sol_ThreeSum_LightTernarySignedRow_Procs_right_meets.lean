-- Prove2me | solution 1 for ThreeSum.LightTernarySignedRow.Procs.right_meets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:36:56.246369+00:00
-- url     : https://prove2.me/submissions/de20a0af-157c-4196-b439-34cd8e914bab

import Definitions.hex_db.hex_b2.Def_Submission_ThreeSum_LightOutputDecodeDigits
import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Definitions.hex_94.hex_27.Def_Submission_ThreeSum_TernarySignedModes
import Definitions.hex_3f.hex_a8.Def_Submission_ThreeSum_LightTernarySignedRow
import Theorems.hex_ed.hex_ee.Thm_ThreeSum_LightTernarySignedRow_Procs_meets
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_58.hex_18.Thm_Light_Limits_Addr_abs_le
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_2c.hex_eb.Def_WeightedCache3SUM_Alias_54f2bf19dfb01d66
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Definitions.hex_bf.hex_5e.Def_WeightedCache3SUM_Alias_5d4b5ec466dc091a
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_a0.hex_d9.Thm_ThreeSum_TernarySignedDigits_carryNat_zero
import Theorems.hex_42.hex_e9.Thm_ThreeSum_TernarySignedReduction_mem_carryCatalog
import Theorems.hex_ca.hex_97.Thm_ThreeSum_TernarySignedReduction_shiftTwo_cast
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernarySignedDigits.carryNat_zero
attribute [local simp] ThreeSum.TernarySignedReduction.mem_carryCatalog



set_option autoImplicit false
open ThreeSum ThreeSum.LightTernarySignedRow
open Light TernarySignedDigits TernarySignedReduction
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightTernarySignedRow
namespace Procs
theorem _root_.solution {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ→ℤ} {J radix dst work U : ℕ} {c : ℤ}
    (hw : (lim.space : ℤ)≤lim.word) (hd : d+2<lim.depth) (hb : 1≤radix)
    (hC : |c|≤(U : ℤ)) (hsep : dst+J+2≤work)
    (hspace : space work (3*U)≤lim.space) (hword : (word (3*U) radix J : ℤ)≤lim.word) :
    Meets lim P pMain d [c,2*U,1,J,radix,dst,work,0,1] μ (time J (3*U))
      (fun _ ν => Row ν dst J (rightRaw U radix J c) ∧ Kept μ ν dst) := by
  have hs := shiftTwo_cast hC
  have hU : (0 : ℤ)≤U := by positivity
  have hbounds := abs_le.mp hC
  have hv : shiftTwo U c≤3*U := by exact_mod_cast (by omega : (shiftTwo U c : ℤ)≤3*U)
  have hh := S.meets (μ := μ) hw hd hb hv (by push_cast; omega) (hC.trans (by omega))
    (by omega : 2*U≤3*U) (by norm_num : |(1 : ℤ)|≤1)
    (by norm_num : |(0 : ℤ)|≤1) (by norm_num : |(1 : ℤ)|≤1) hsep hspace hword
  apply hh.mono le_rfl
  rintro r ν ⟨hread,ht0,ht1,hkeep⟩
  refine ⟨⟨?_,ht0,ht1⟩,hkeep⟩
  intro j
  have hj : J-1-j.val<J := by omega
  have he : dst+(J-1-j.val)=dst+J-1-j.val := by omega
  rw [← he,hread _ hj,OutputDecodeOrder.indices_getD_reverse radix J (shiftTwo U c) j.isLt]
  simp only [rightRaw,one_mul,TernarySignedDigits.digit,TernarySignedDigits.quotient]
end Procs
end ThreeSum.LightTernarySignedRow
