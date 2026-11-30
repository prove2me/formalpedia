-- Prove2me | solution 1 for Lean4LPD.PauliString.rot_toMatrix_neg_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:20:36.721788+00:00
-- url     : https://prove2.me/submissions/fa903630-4107-41e4-9318-22a3de318990

module
public import Mathlib.Topology.Instances.Matrix
public import Definitions.hex_1a.hex_b2.Def_LeanPool_LowWeightPauliDynamics_Rotation
public import Definitions.hex_06.hex_56.Def_LeanPool_LowWeightPauliDynamics_Pauli_Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Definitions.hex_db.hex_80.Def_LeanPool_LowWeightPauliDynamics_RotationExp
public import Theorems.hex_98.hex_24.Thm_Lean4LPD_rot_neg_eq_exp
public import Theorems.hex_a9.hex_3a.Thm_Lean4LPD_PauliString_toMatrix_mul_self_of_isSelfAdjoint


set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open scoped Nat
open Lean4LPD.PauliString
variable {n : ℕ} {G : PauliString n}
namespace Lean4LPD.PauliString
theorem _root_.solution (hG : IsSelfAdjoint G) (θ : ℝ) :
    rot (toMatrix G) (-θ) =
      NormedSpace.exp ((-Complex.I * (θ / 2 : ℝ)) • toMatrix G) :=
  rot_neg_eq_exp (toMatrix_mul_self_of_isSelfAdjoint hG) θ
end Lean4LPD.PauliString
