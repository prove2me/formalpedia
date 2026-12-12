-- Prove2me | solution 1 for OAI.MatroidProphet.oneSample_matroid_prophet_improved_v2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-12T20:47:31.828616+00:00
-- url     : https://prove2.me/submissions/be014aeb-7d8c-4388-bf7e-a5aefecf5e52

import Definitions.hex_15.hex_43.Def_MTightCornerChenFixedVector
set_option autoImplicit false
set_option maxHeartbeats 2000000

open OAI.MatroidProphet in
theorem solution : OneSampleAt.{0} (TightCorner.improvedRatio : ℝ) :=
  oneSampleAt_of_fixedVectorAt (TightCorner.ChenPolicy.fixedVectorAt_of_reward_bound
    (fun _ M hE w hw => TightCorner.ChenPolicy.improved_fixed_vector_reward M hE w hw))
