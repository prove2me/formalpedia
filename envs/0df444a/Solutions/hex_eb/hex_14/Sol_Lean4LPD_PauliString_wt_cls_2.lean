-- Prove2me | solution 2 for Lean4LPD.PauliString.wt_cls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:13.161553+00:00
-- url     : https://prove2.me/submissions/0dee7976-d5a4-4724-9a5e-da815a76409f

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
