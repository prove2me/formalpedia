-- Prove2me | solution 2 for Lean4LPD.DiscardWitness.schedule_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:32.403919+00:00
-- url     : https://prove2.me/submissions/7790342b-75a6-4c73-a7e6-a2641fde85e5

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
theorem solution : trotterSchedule (n := 2) 2 1 1 = (highSet 2 1)ᶜ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
