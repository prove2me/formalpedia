-- Prove2me | solution 2 for Lean4LPD.DiscardWitness.weight_Q
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:43.554353+00:00
-- url     : https://prove2.me/submissions/3b6e38f3-62c0-4bb3-94c6-fc39261322fc

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
theorem solution : weight Q = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
