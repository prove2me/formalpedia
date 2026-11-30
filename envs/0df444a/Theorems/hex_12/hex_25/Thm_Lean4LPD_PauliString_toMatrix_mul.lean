-- Prove2me | Theorems.hex_12.hex_25.Thm_Lean4LPD_PauliString_toMatrix_mul
-- name    : Lean4LPD.PauliString.toMatrix_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:07:00.00392+00:00
-- url     : https://prove2.me/theorems/12256cec-7233-4e17-892e-3dc3c0ad790d
-- title:
--   Pauli String: to Matrix mul
-- statement:
--   **The representation is multiplicative.** Exactly, with no phase ambiguity: this is what
--   `phase : ZMod 4` was carried for.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LowWeightPauliDynamics/Pauli/Matrix.lean#L257-L272
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LowWeightPauliDynamics/Pauli/Matrix.lean#L257-L272

module
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Definitions.hex_60.hex_5e.Def_LeanPool_LowWeightPauliDynamics_Pauli_Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Definitions.hex_06.hex_56.Def_LeanPool_LowWeightPauliDynamics_Pauli_Matrix
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n : ℕ} {G s t : PauliString n}

theorem Lean4LPD.PauliString.toMatrix_mul (s t : PauliString n) :
    toMatrix s * toMatrix t = toMatrix (s * t) := by sorry
