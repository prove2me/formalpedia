-- Prove2me | Theorems.hex_06.hex_78.Thm_ThreeSum_LightWeightedEnumerationSetup_time_bound
-- name    : ThreeSum.LightWeightedEnumerationSetup.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:42:23.517815+00:00
-- url     : https://prove2.me/theorems/0678c65e-cabf-4f1f-8dac-687e9747e777
-- title:
--   Light Weighted Enumeration Setup: time bound
-- statement:
--   The Light Weighted Enumeration Setup construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/EnumerationSetup.lean#L93-L99
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/EnumerationSetup.lean#L93-L99

import Definitions.hex_03.hex_b8.Def_Submission_Weighted_LightEnumeration
import Definitions.hex_06.hex_dc.Def_Submission_Weighted_BankEnumeration
import Definitions.hex_5c.hex_90.Def_Submission_Weighted_EnumerationSetup
import Theorems.hex_07.hex_54.Thm_ThreeSum_LightCacheEnumeration_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound

set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedEnumerationSetup
open Light ThreeSum.LightSubsetAddress ThreeSum.WeightedAddresses
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightWeightedEnumerationSetup.time_bound (N T : ℕ) :
    time N T ≤ 500*(N+1)*((codes N T).length+1) := by sorry
