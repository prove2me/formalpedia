-- Prove2me | solution 2 for Lean4LPD.PauliString.star_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:44.932475+00:00
-- url     : https://prove2.me/submissions/8e186975-de32-44f7-99c2-85da24982e74

module
public import Definitions.hex_06.hex_56.Def_LeanPool_LowWeightPauliDynamics_Pauli_Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_1c.hex_16.Def_LeanPool_LowWeightPauliDynamics_Pauli_Trace
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n : ℕ} {s t u : PauliString n}
theorem solution (s t : PauliString n) : (star s * t).z = s.z + t.z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
