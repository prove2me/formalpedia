-- Prove2me | solution 3 for Lean4LPD.PauliString.wt_cls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:41.394537+00:00
-- url     : https://prove2.me/submissions/b200f97b-1688-42b4-b88f-f2f6a7200f25

module
public import Definitions.hex_1c.hex_16.Def_LeanPool_LowWeightPauliDynamics_Pauli_Trace
public import Definitions.hex_3f.hex_9d.Def_LeanPool_LowWeightPauliDynamics_Pauli_Weight
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Definitions.hex_dd.hex_ab.Def_LeanPool_LowWeightPauliDynamics_Pauli_Coeff
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Finset
open Lean4LPD.PauliString
variable {n : ℕ}
theorem solution (s : PauliString n) : wt (cls s) = weight s := by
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
  | (try unfold cls; try unfold weight; first | rfl | ring | abel | norm_num | simp_all | grind)
