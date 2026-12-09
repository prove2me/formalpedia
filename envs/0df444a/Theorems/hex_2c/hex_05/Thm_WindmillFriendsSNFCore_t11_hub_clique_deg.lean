-- Prove2me | Theorems.hex_2c.hex_05.Thm_WindmillFriendsSNFCore_t11_hub_clique_deg
-- name    : WindmillFriendsSNFCore.t11_hub_clique_deg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:38:44.333023+00:00
-- url     : https://prove2.me/theorems/2c055390-77b2-519d-ba39-822d96c55638
-- title:
--   T11 hub clique deg (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t11_hub_clique_deg` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L66-L68

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t11_hub_clique_deg (t m : Nat) :
    t * m + t * (m * m) = t * m * (1 + m) := by sorry
