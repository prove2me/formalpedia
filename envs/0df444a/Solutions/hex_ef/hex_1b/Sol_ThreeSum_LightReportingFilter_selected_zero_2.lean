-- Prove2me | solution 2 for ThreeSum.LightReportingFilter.selected_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:21.407481+00:00
-- url     : https://prove2.me/submissions/708eb16c-5e5d-48f6-a962-99555ad2b998

import Definitions.hex_86.hex_9e.Def_Submission_ThreeSum_LightReportingAffine
import Definitions.hex_ed.hex_e2.Def_Submission_ThreeSum_LightReportingFilter
set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingFilter
open Light
variable {lim : Limits} {P : Program}
theorem solution (count : ℕ → ℕ) : selected count 0 = [] := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
