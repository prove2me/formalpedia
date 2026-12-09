-- Prove2me | Theorems.hex_34.hex_ef.Thm_WindmillFriendsSNFCore_t02_w3_counts
-- name    : WindmillFriendsSNFCore.t02_w3_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:37:21.498731+00:00
-- url     : https://prove2.me/theorems/34ef52a8-9337-5353-8863-3176b14eb032
-- title:
--   T02 w3 counts (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t02_w3_counts` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L12-L14

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t02_w3_counts :
    windOrder 3 3 = 10 ∧ 3 * 3 * 2 = 18 ∧ 3 * 3 * 4 = 36 ∧
    windOrder 3 5 = 16 ∧ 3 * 5 * 4 = 60 ∧ 3 * 5 * 6 = 90 := by sorry
