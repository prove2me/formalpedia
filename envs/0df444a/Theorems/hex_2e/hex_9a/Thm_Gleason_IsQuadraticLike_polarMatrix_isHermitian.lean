-- Prove2me | Theorems.hex_2e.hex_9a.Thm_Gleason_IsQuadraticLike_polarMatrix_isHermitian
-- name    : Gleason.IsQuadraticLike.polarMatrix_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:25.025349+00:00
-- url     : https://prove2.me/theorems/2e9ac1e1-1a96-4eef-9832-03a09f546dde
-- title:
--   Is Quadratic Like: polar Matrix is Hermitian
-- statement:
--   **`polarMatrix q` is Hermitian**, directly from `sesq_conj_symm`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L393-L397
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L393-L397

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

theorem Gleason.IsQuadraticLike.polarMatrix_isHermitian : (polarMatrix q).IsHermitian := by sorry
