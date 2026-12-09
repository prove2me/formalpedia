-- Prove2me | Theorems.hex_32.hex_2c.Thm_Prove2MeUpperLowerLurothInterval_Icc_subset_closure_sum
-- name    : Prove2MeUpperLowerLurothInterval.Icc_subset_closure_sum
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:26:47.108992+00:00
-- url     : https://prove2.me/theorems/322c68ba-3244-5c4c-a06a-b7833ef13bb8
-- title:
--   Reverse inclusion for closure sumset via oriented gap lemma
-- statement:
--   For $k \ge 3$, every point $t \in [\mathrm{diameter}(k), 1 + \mathrm{diameter}(k)]$ belongs to $L_{\le k} + \overline{L_{\ge k}}$ by applying the oriented gap lemma to $L_{\le k}$ and $t - \overline{L_{\ge k}}$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 1 & 2, eq. 5)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.Icc_subset_closure_sum (k : ℕ) (hk : 3 ≤ k) : Set.Icc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (closure (lowerDigitSet k)) := by sorry
