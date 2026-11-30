-- Prove2me | Theorems.hex_25.hex_d0.Thm_ThreeSum_LightTernarySourceKeys_time_bound
-- name    : ThreeSum.LightTernarySourceKeys.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:39:25.539368+00:00
-- url     : https://prove2.me/theorems/25d0956c-0cc8-448a-8399-ab6e72347ffc
-- title:
--   Light Ternary Source Keys: time bound
-- statement:
--   The Light Ternary Source Keys construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernarySourceKeys.lean#L125-L127
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernarySourceKeys.lean#L125-L127

import Definitions.hex_dc.hex_db.Def_Submission_ThreeSum_LightTernaryLookup
import Definitions.hex_13.hex_dd.Def_Submission_ThreeSum_LightHistogram
import Definitions.hex_c4.hex_cd.Def_Submission_ThreeSum_LightTernarySourceKeys
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound

set_option autoImplicit false
open ThreeSum ThreeSum.LightTernarySourceKeys
open Light ThreeSum.LightSubsetAddress
set_option maxHeartbeats 2000000
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightTernarySourceKeys.time_bound (L count : ℕ) : time L count ≤ 500*(L+1)*(count+1) := by sorry
