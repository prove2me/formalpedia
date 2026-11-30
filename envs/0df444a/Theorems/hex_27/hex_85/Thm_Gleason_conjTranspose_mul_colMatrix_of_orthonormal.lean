-- Prove2me | Theorems.hex_27.hex_85.Thm_Gleason_conjTranspose_mul_colMatrix_of_orthonormal
-- name    : Gleason.conjTranspose_mul_colMatrix_of_orthonormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:46:51.572103+00:00
-- url     : https://prove2.me/theorems/27858e25-d244-5701-9c20-d1b5c9103b8b
-- title:
--   Gleason: conj Transpose mul col Matrix of orthonormal
-- statement:
--   An orthonormal family has Gram matrix `1`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L83-L86
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L83-L86

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ}

theorem Gleason.conjTranspose_mul_colMatrix_of_orthonormal {e : Fin k → EuclideanSpace 𝕜 (Fin N)}
    (he : Orthonormal 𝕜 e) : (colMatrix e)ᴴ * colMatrix e = 1 := by sorry
