-- Prove2me | Theorems.hex_42.hex_f7.Thm_Gleason_rankOne_mul_rankOne_of_orthonormal
-- name    : Gleason.rankOne_mul_rankOne_of_orthonormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:40:33.227305+00:00
-- url     : https://prove2.me/theorems/42f7d19a-fd3d-4165-9e26-66baf909ee1d
-- title:
--   Gleason: rank One mul rank One of orthonormal
-- statement:
--   The rank-one projections of an orthonormal family are pairwise orthogonal.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L159-L161
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L159-L161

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
variable {N : ℕ}

theorem Gleason.rankOne_mul_rankOne_of_orthonormal {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {i j : Fin k} (hij : i ≠ j) : rankOne (e i) * rankOne (e j) = 0 := by sorry
