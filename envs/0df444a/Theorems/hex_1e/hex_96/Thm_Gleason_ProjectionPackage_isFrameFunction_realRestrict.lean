-- Prove2me | Theorems.hex_1e.hex_96.Thm_Gleason_ProjectionPackage_isFrameFunction_realRestrict
-- name    : Gleason.ProjectionPackage.isFrameFunction_realRestrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:33:16.409213+00:00
-- url     : https://prove2.me/theorems/1e966366-4c22-4fec-aab0-9fd360fe3720
-- title:
--   Projection Package: is Frame Function real Restrict
-- statement:
--   **A2.** For a complex-orthonormal `e : Fin k → ℂᴺ`, the restriction is a real frame function
--   on `ℝᵏ` with weight `p (∑ᵢ |eᵢ⟩⟨eᵢ|)` — for `k = 3`, a frame function on the sphere `S²`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L362-L368
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L362-L368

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

theorem Gleason.ProjectionPackage.isFrameFunction_realRestrict {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) :
    IsFrameFunction ℝ (OP.realRestrict e) (OP.p (∑ i, rankOne (e i))) := by sorry
