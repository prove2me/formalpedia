-- Prove2me | Theorems.hex_29.hex_5a.Thm_Prove2MeUpperLowerLurothInterval_setSum_subset_Ioc
-- name    : Prove2MeUpperLowerLurothInterval.setSum_subset_Ioc
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:07:36.711963+00:00
-- url     : https://prove2.me/theorems/295a3edd-7b8b-51d4-837e-ed39100c6aee
-- title:
--   Sumset inclusion into (diameter k, 1 + diameter k]
-- statement:
--   For $k \ge 2$, the Minkowski sum of the upper and lower digit sets is contained in $(\mathrm{diameter}(k), 1 + \mathrm{diameter}(k)]$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (forward inclusion)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.setSum_subset_Ioc (k : ℕ) (hk : 2 ≤ k) : setSum (upperDigitSet k) (lowerDigitSet k) ⊆ Set.Ioc (diameter k) (1 + diameter k) := by sorry
