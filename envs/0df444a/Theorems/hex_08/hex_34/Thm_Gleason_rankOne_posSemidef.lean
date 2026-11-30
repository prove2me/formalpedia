-- Prove2me | Theorems.hex_08.hex_34.Thm_Gleason_rankOne_posSemidef
-- name    : Gleason.rankOne_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:23:52.233016+00:00
-- url     : https://prove2.me/theorems/083470e0-ae64-4b84-b1e0-c1898e829fe4
-- title:
--   Gleason: rank One pos Semidef
-- statement:
--   The Gleason construction uses the rank One pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L119-L120
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L119-L120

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

theorem Gleason.rankOne_posSemidef (v : EuclideanSpace ℂ (Fin N)) : (rankOne v).PosSemidef := by sorry
