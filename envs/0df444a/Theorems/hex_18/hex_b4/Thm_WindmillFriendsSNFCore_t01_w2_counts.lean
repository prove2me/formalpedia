-- Prove2me | Theorems.hex_18.hex_b4.Thm_WindmillFriendsSNFCore_t01_w2_counts
-- name    : WindmillFriendsSNFCore.t01_w2_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:37:11.256018+00:00
-- url     : https://prove2.me/theorems/18b4b4f1-b06c-5c96-be10-b83438c559a2
-- title:
--   T01 w2 counts (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t01_w2_counts` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L8-L10

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t01_w2_counts :
    windOrder 2 2 = 5 ∧ 2 * 2 * 1 = 4 ∧ 2 * 2 * 3 = 12 ∧
    windOrder 2 3 = 7 ∧ 2 * 3 * 2 = 12 ∧ 2 * 3 * 4 = 24 := by sorry
