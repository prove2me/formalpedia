-- Prove2me | solution 3 for Lean4LPD.DiscardWitness.weight_Q
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:22:16.637297+00:00
-- url     : https://prove2.me/submissions/c3ef1891-07b5-4dfd-8d91-dc0266938a59

module
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Definitions.hex_03.hex_03.Def_LeanPool_LowWeightPauliDynamics_Pauli_DiscardWitness
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.DiscardWitness
open Finset PauliString
theorem solution : weight Q = 2 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold weight; first | rfl | ring | abel | norm_num | simp_all | grind)
