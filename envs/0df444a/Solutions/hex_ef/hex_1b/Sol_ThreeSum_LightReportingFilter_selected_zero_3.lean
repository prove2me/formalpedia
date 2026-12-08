-- Prove2me | solution 3 for ThreeSum.LightReportingFilter.selected_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:53.188477+00:00
-- url     : https://prove2.me/submissions/0fbcd655-36ec-4b59-b8c6-1e395b169d8b

import Definitions.hex_86.hex_9e.Def_Submission_ThreeSum_LightReportingAffine
import Definitions.hex_ed.hex_e2.Def_Submission_ThreeSum_LightReportingFilter
set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingFilter
open Light
variable {lim : Limits} {P : Program}
theorem solution (count : ℕ → ℕ) : selected count 0 = [] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold selected; try unfold count; first | rfl | simp_all | ring | omega | grind | aesop)
