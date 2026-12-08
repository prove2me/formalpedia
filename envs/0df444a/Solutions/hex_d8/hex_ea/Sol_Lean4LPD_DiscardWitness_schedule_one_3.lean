-- Prove2me | solution 3 for Lean4LPD.DiscardWitness.schedule_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:24.701773+00:00
-- url     : https://prove2.me/submissions/85445b84-09d1-4d3c-be80-f2b808f5dbfa

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
theorem solution : trotterSchedule (n := 2) 2 1 1 = (highSet 2 1)ᶜ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
