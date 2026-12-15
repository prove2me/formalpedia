-- Prove2me | Theorems.hex_3d.hex_78.Thm_Erdos881_not_statement_of_private_targets
-- name    : Erdos881.not_statement_of_private_targets
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:30:23.554933+00:00
-- url     : https://prove2.me/theorems/3d78e3f1-bb42-550d-8985-1f50ad4b1a10
-- title:
--   So, to answer Problem 881 negatively, it suffices to build one set with private targets
-- statement:
--   So, to answer Problem 881 negatively, it suffices to build one set with private targets.
--
--   _Role:_ a step towards Erdős Problem 881 (erdosproblems.com/881), which others settled in December 2026 (yes for k ≤ 2, no for k ≥ 3); this formalises the k = 1 case and the private-target reduction. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem881/Erdos881/Basic.lean#L121-L129

import Mathlib
import Definitions.hex_0a.hex_d2.Def_E881_Basic

open Filter
open Erdos881

theorem Erdos881.not_statement_of_private_targets
    (h : ∃ (k : ℕ) (A : Set ℕ), IsAsymptoticAddBasisOfOrder A k ∧
      ∀ a ∈ A, {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    ¬ Statement := by sorry
