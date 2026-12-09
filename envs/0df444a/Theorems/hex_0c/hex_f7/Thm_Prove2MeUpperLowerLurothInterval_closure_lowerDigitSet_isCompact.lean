-- Prove2me | Theorems.hex_0c.hex_f7.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_isCompact
-- name    : Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_isCompact
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:29:19.934763+00:00
-- url     : https://prove2.me/theorems/0cf7b250-5ece-5c9a-8277-64c486600563
-- title:
--   Closure of lowerDigitSet k is compact
-- statement:
--   For $k \ge 2$, $\overline{\mathrm{lowerDigitSet}(k)}$ is compact, being a closed subset of $[0, \mathrm{diameter}(k)]$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 2, compactness of S)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.closure_lowerDigitSet_isCompact (k : ℕ) (hk : 2 ≤ k) : IsCompact (closure (lowerDigitSet k)) := by sorry
