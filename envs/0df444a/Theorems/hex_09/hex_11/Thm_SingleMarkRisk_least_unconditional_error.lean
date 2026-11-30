-- Prove2me | Theorems.hex_09.hex_11.Thm_SingleMarkRisk_least_unconditional_error
-- name    : SingleMarkRisk.least_unconditional_error
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:37:16.81297+00:00
-- url     : https://prove2.me/theorems/09119c6f-404d-594b-8bed-0b2c675ddb87
-- title:
--   Exact minimax error with abstentions and an expected probe budget in the single-mark decision model
-- statement:
--   In the abstract all-zero versus exactly-one-mark decision model on n>0 coordinates, each input is subject to the same expected query limit q and abstention limit δ. The smallest worst-case unconditional error is max(0,1−q/n−δ)/2 over finite mixtures of deterministic adaptive decision trees. Abstentions do not count as errors and the denominator is not conditioned on answering.
-- source:
--   Formalized research result, inventory entry S02-02.

import Definitions.hex_c5.hex_56.Def_B66S0202
open SingleMarkRisk

theorem SingleMarkRisk.least_unconditional_error (n : Nat) (hn : 0<n) (q δ : ℝ) (hq : 0≤q) (hd : 0≤δ) : IsLeast {e : ℝ | SingleMarkRisk.feasible n q δ e} (max 0 (1-q/n-δ)/2) := by sorry
