-- Prove2me | Theorems.hex_06.hex_72.Thm_Erdos528_f_le_two_mul
-- name    : Erdos528.f_le_two_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:46.400804+00:00
-- url     : https://prove2.me/theorems/0672ad19-bc8b-5eab-a42c-95fd121af3e5
-- title:
--   A crude form used for the limit
-- statement:
--   A crude form used for the limit: `f(n, k) ≤ 2 (2k - 1)ⁿ` when `k ≥ 1`.
--
--   _Role:_ part of the known results on Erdős Problem 528 (erdosproblems.com/528, open): the connective constant C_k of self-avoiding walks in ℤ^k exists and k ≤ C_k ≤ 2k − 1 (Hammersley–Morton), with rigorous upper bounds from exact walk counts and lower bounds from bridge counts. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem528/Erdos528/Basic.lean#L226-L236

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.f_le_two_mul (n : ℕ) (hk : 1 ≤ k) : f n k ≤ 2 * (2 * k - 1) ^ n := by sorry
