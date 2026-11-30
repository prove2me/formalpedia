-- Prove2me | solution 1 for CliqueCounting.countingStatement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:29:24.052062+00:00
-- url     : https://prove2.me/submissions/735c65c7-9128-47db-b88d-a35d1434e271

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Theorems.hex_d8.hex_b2.Thm_CliqueCounting_countingStatement_of_le_one
public import Theorems.hex_7b.hex_b3.Thm_CliqueCounting_countingStatement_succ

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace CliqueCounting
theorem _root_.solution (r : ℕ) : CountingStatement G r := by
  rcases Nat.lt_or_ge r 1 with hr | hr
  · exact countingStatement_of_le_one G (by omega)
  induction r, hr using Nat.le_induction with
  | base => exact countingStatement_of_le_one G le_rfl
  | succ r hr ih => exact countingStatement_succ G hr ih
end CliqueCounting
