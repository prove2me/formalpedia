-- Prove2me | solution 1 for ThreeSum.LightScales.time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:02:25.785941+00:00
-- url     : https://prove2.me/submissions/d2bc4a91-7041-435b-99df-842814b1a342

import Definitions.hex_96.hex_36.Def_Submission_ThreeSum_Scales
import Definitions.hex_f5.hex_6d.Def_Submission_ThreeSum_LightSmallDivide
import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Definitions.hex_5d.hex_cf.Def_Submission_ThreeSum_LightScales
import Theorems.hex_2f.hex_e1.Thm_Light_cbrtLeast_le_self
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices



set_option autoImplicit false
open ThreeSum ThreeSum.LightScales
open Light ThreeSum.Scales
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightScales
theorem _root_.solution (n : ℕ) : time n ≤ 500*(inputBits n+1) := by
  have hu := cbrtLeast_le_self (inputBits n+1)
  have hh := Nat.div_le_self (cbrtLeast (inputBits n+1)+1) 2
  have hq := Nat.div_le_self (inputBits n) (100*muZero n)
  unfold time log2Time cbrtCeilTime halfTime LightSmallDivide.time
  simp only [inputBits,Nat.log2_eq_log_two] at *
  omega
end ThreeSum.LightScales
