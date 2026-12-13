-- Prove2me | solution 2 for Lean4LPD.PauliString.cls_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:20.914367+00:00
-- url     : https://prove2.me/submissions/86363571-139d-4e1b-bdff-fbf5a5e994f1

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
theorem solution (s : PauliString n) : (cls s).2 = s.z := by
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
  | (try unfold cls; try unfold s.z; first | rfl | simp_all | ring | omega | grind | aesop)
