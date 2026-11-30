-- Prove2me | Theorems.hex_40.hex_06.Thm_Gleason_sum_rankOne_eq
-- name    : Gleason.sum_rankOne_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:26:27.665746+00:00
-- url     : https://prove2.me/theorems/40062511-9839-4116-b467-6eb32ef8a357
-- title:
--   Gleason: sum rank One eq
-- statement:
--   `∑ᵢ |eᵢ⟩⟨eᵢ| = E Eᴴ` for the column matrix `E` of the family.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L164-L166
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L164-L166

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

theorem Gleason.sum_rankOne_eq (e : Fin N → EuclideanSpace ℂ (Fin N)) :
    ∑ i, rankOne (e i) = colMatrix e * (colMatrix e)ᴴ := by sorry
