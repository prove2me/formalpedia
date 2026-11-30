-- Prove2me | solution 1 for ThreeSum.LightReportingFilter.selected_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:29:59.097771+00:00
-- url     : https://prove2.me/submissions/75ce58ae-410a-4487-811c-9ad89f93cb09

import Definitions.hex_86.hex_9e.Def_Submission_ThreeSum_LightReportingAffine
import Definitions.hex_ed.hex_e2.Def_Submission_ThreeSum_LightReportingFilter
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast



set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingFilter
open Light
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightReportingFilter
theorem _root_.solution (count : ℕ → ℕ) : selected count 0 = [] := by
  simp [selected]
end ThreeSum.LightReportingFilter
