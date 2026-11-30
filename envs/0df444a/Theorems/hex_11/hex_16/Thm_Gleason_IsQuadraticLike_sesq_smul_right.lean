-- Prove2me | Theorems.hex_11.hex_16.Thm_Gleason_IsQuadraticLike_sesq_smul_right
-- name    : Gleason.IsQuadraticLike.sesq_smul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:17:44.353482+00:00
-- url     : https://prove2.me/theorems/1116891a-7d05-5ea9-abc9-fc872b9fc15b
-- title:
--   Is Quadratic Like: sesq smul right
-- statement:
--   **Complex homogeneity in the second slot:** `sesq q u (c • v) = c · sesq q u v`. Split
--   `c = Re c + i · Im c`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L315-L324
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L315-L324

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
open Gleason.IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq

theorem Gleason.IsQuadraticLike.sesq_smul_right (c : ℂ) (u v : EuclideanSpace ℂ (Fin N)) :
    sesq q u (c • v) = c * sesq q u v := by sorry
