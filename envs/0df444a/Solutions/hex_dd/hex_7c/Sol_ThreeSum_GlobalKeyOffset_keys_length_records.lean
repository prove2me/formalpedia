-- Prove2me | solution 1 for ThreeSum.GlobalKeyOffset.keys_length_records
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:51:59.475819+00:00
-- url     : https://prove2.me/submissions/ed2de3ee-c155-4827-ad3d-78d2d2626e72

import Definitions.hex_05.hex_25.Def_Submission_ThreeSum_GlobalKeyEnumeration
import Definitions.hex_c9.hex_7c.Def_Submission_ThreeSum_LightOriginalOffset
import Definitions.hex_cb.hex_56.Def_Submission_ThreeSum_RawReporting
import Definitions.hex_ba.hex_79.Def_Submission_ThreeSum_GlobalKeyOffset
import Theorems.hex_9e.hex_47.Thm_ThreeSum_GlobalKeyEnumeration_globalKeys_eq_map


set_option autoImplicit false
open ThreeSum ThreeSum.GlobalKeyOffset
open GlobalEncoding GlobalKeyEnumeration
open scoped BigOperators
set_option maxHeartbeats 1800000
namespace ThreeSum.GlobalKeyOffset
theorem _root_.solution (h J : ℕ) : (globalKeys h J).length=(globalRecords h J).length := by
  rw [globalKeys_eq_map,List.length_map]
end ThreeSum.GlobalKeyOffset
