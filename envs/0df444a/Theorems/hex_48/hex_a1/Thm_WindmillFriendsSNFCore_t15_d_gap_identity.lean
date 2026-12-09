-- Prove2me | Theorems.hex_48.hex_a1.Thm_WindmillFriendsSNFCore_t15_d_gap_identity
-- name    : WindmillFriendsSNFCore.t15_d_gap_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:39:08.094938+00:00
-- url     : https://prove2.me/theorems/48a10a57-78bf-53ef-baf7-8e95ed78f034
-- title:
--   T15 d gap identity (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t15_d_gap_identity` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L73-L79

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t15_d_gap_identity (t m : Nat) (hm : m >= 1) :
    (t * m) * (m + 1) - (t * m) * (m - 1) = 2 * (t * m) := by sorry
