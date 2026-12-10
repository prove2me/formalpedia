-- Prove2me | Theorems.hex_33.hex_c0.Thm_Prove2MeUpperLowerLurothInterval_Ioc_subset_setSum_of_closure
-- name    : Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_of_closure
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:16:31.356462+00:00
-- url     : https://prove2.me/theorems/33c03b43-e315-52ab-9a3b-e6af33e9511b
-- title:
--   Removing finite-prefix endpoints from the closure sumset
-- statement:
--   For $k \ge 3$, given $L_{\le k} + \overline{L_{\ge k}} = [a, 1 + a]$, every point in $(a, 1 + a]$ admits a representation avoiding the finite-prefix endpoints of $\overline{L_{\ge k}}$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 3)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_of_closure (k : ℕ) (hk : 3 ≤ k) (hclos : setSum (upperDigitSet k) (closure (lowerDigitSet k)) = Set.Icc (diameter k) (1 + diameter k)) : Set.Ioc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (lowerDigitSet k) := by sorry
