-- Prove2me | Theorems.hex_21.hex_2e.Thm_Prove2MeUpperLowerLurothInterval_closure_sum_eq_Icc
-- name    : Prove2MeUpperLowerLurothInterval.closure_sum_eq_Icc
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:16:30.066888+00:00
-- url     : https://prove2.me/theorems/212e42ef-3383-5ce5-91b5-5213ed438b84
-- title:
--   Sumset with closure equals [diameter k, 1 + diameter k]
-- statement:
--   For $k \ge 3$, the sumset of $\mathrm{upperDigitSet}(k)$ and the topological closure $\overline{\mathrm{lowerDigitSet}(k)}$ equals the closed interval $[\mathrm{diameter}(k), 1 + \mathrm{diameter}(k)]$ via the oriented gap lemma.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 2, eq. 5)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.closure_sum_eq_Icc (k : ℕ) (hk : 3 ≤ k) : setSum (upperDigitSet k) (closure (lowerDigitSet k)) = Set.Icc (diameter k) (1 + diameter k) := by sorry
