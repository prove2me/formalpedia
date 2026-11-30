-- Prove2me | Theorems.hex_29.hex_8a.Thm_Gleason_ProjectionPackage_sum_frame_orthonormalBasis
-- name    : Gleason.ProjectionPackage.sum_frame_orthonormalBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:42:03.547181+00:00
-- url     : https://prove2.me/theorems/298aaf87-ef5b-4f54-82fe-77281435c615
-- title:
--   Projection Package: sum frame orthonormal Basis
-- statement:
--   **A1.** The frame function sums to `1` over every orthonormal basis.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L260-L262
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L260-L262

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
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.sum_frame_orthonormalBasis (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    ∑ i, OP.frame (b i) = 1 := by sorry
