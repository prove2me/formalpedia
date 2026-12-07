-- Prove2me | solution 2 for Lean4LPD.satLadder_cumulation_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:18:02.00406+00:00
-- url     : https://prove2.me/submissions/91811e16-fda4-472b-aeab-4acd94c6969f

module
public import Definitions.hex_44.hex_2c.Def_LeanPool_LowWeightPauliDynamics_Ladder_HockeyStick
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Definitions.hex_49.hex_32.Def_LeanPool_LowWeightPauliDynamics_Ladder_Weighted
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Finset
theorem solution {c : ℕ → ℝ} {M : ℝ} (hc : ∀ j, 0 ≤ c j) (hM : 0 ≤ M) (m g : ℕ) :
    (satLadder hc hM).N m g = (g.choose m : ℝ) * (∏ j ∈ Icc 1 m, c j) * M := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
