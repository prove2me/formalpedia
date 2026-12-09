-- Prove2me | Theorems.hex_33.hex_26.Thm_WindmillFriendsSNFCore_t04_w5_counts
-- name    : WindmillFriendsSNFCore.t04_w5_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:37:44.489162+00:00
-- url     : https://prove2.me/theorems/33262968-50a8-5de6-bcb1-ab5742091ab7
-- title:
--   T04 w5 counts (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t04_w5_counts` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L20-L22

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t04_w5_counts :
    windOrder 5 3 = 16 ∧ 5 * 3 * 2 = 30 ∧ 5 * 3 * 4 = 60 ∧
    windOrder 5 5 = 26 ∧ 5 * 5 * 4 = 100 ∧ 5 * 5 * 6 = 150 := by sorry
