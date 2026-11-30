-- Prove2me | Theorems.hex_42.hex_06.Thm_Gleason_rankOne_mul_rankOne_of_inner_eq_zero
-- name    : Gleason.rankOne_mul_rankOne_of_inner_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:46:57.324803+00:00
-- url     : https://prove2.me/theorems/42066d9b-5ef7-45f9-a7d1-c0b31c28631b
-- title:
--   Gleason: rank One mul rank One of inner eq zero
-- statement:
--   The Gleason construction uses the rank One mul rank One of inner eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L136-L138
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L136-L138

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

theorem Gleason.rankOne_mul_rankOne_of_inner_eq_zero {v w : EuclideanSpace ℂ (Fin N)}
    (h : ⟪v, w⟫_ℂ = 0) : rankOne v * rankOne w = 0 := by sorry
