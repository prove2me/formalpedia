-- Prove2me | solution 2 for ThreeSum.LightSourceBucketSetup.program_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:30.069184+00:00
-- url     : https://prove2.me/submissions/bc5b20e0-9c6e-45d5-99a2-c934bfac72b2

import Definitions.hex_4d.hex_af.Def_Submission_ThreeSum_LightSourceBucketBuild
import Definitions.hex_e2.hex_d9.Def_Submission_ThreeSum_SourceBucketView
import Definitions.hex_08.hex_8d.Def_Submission_ThreeSum_LightSourceBucketSetup
import Theorems.hex_5f.hex_d1.Thm_ThreeSum_LightSourceBucketBuild_program_length

set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceBucketSetup
open Light SourceBuckets LightHistogram
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {lim : Limits} {P : Program} {d : ℕ}
theorem solution : program.length = 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
