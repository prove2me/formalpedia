-- Prove2me | Theorems.hex_46.hex_28.Thm_Erdos528_b_supermul
-- name    : Erdos528.b_supermul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:47.969801+00:00
-- url     : https://prove2.me/theorems/4628c5a0-02fa-519f-9f00-42e5c116eec8
-- title:
--   Bridges are supermultiplicative
-- statement:
--   Bridges are supermultiplicative: `b(m) b(n) ≤ b(m + n)`.
--
--   _Role:_ part of the known results on Erdős Problem 528 (erdosproblems.com/528, open): the connective constant C_k of self-avoiding walks in ℤ^k exists and k ≤ C_k ≤ 2k − 1 (Hammersley–Morton), with rigorous upper bounds from exact walk counts and lower bounds from bridge counts. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem528/Erdos528/Basic.lean#L405-L419

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.b_supermul (i : Fin k) (m n : ℕ) : b i m * b i n ≤ b i (m + n) := by sorry
