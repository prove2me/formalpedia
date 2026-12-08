-- Prove2me | solution 2 for CommunityPrecision.profile_precision_charge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:54:55.266109+00:00
-- url     : https://prove2.me/submissions/88a7c1b8-ed42-448d-8b92-3eff7b5a3af6

import Std
import Definitions.hex_93.hex_9c.Def_CommunityPrecisionProfile
set_option autoImplicit true
open CommunityPrecision
theorem solution : precisionCharge profile 1 = 211345564248 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
