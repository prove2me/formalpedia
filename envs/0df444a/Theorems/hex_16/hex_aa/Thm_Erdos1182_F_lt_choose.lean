-- Prove2me | Theorems.hex_16.hex_aa.Thm_Erdos1182_F_lt_choose
-- name    : Erdos1182.F_lt_choose
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:57:04.123822+00:00
-- url     : https://prove2.me/theorems/16aaa0b7-6047-5a71-b322-c461027ea53f
-- title:
--   F n < n.choose 2 for n ≥ 3
-- statement:
--   `F n < n.choose 2` for `n ≥ 3`.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L406-L413

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.F_lt_choose {n : ℕ} (hn : 3 ≤ n) : F n < n.choose 2 := by sorry
