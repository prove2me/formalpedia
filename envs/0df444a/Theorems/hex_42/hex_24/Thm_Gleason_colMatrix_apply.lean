-- Prove2me | Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
-- name    : Gleason.colMatrix_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:26:09.007721+00:00
-- url     : https://prove2.me/theorems/42245fdb-d8dd-5a6c-af40-bb9fe4754662
-- title:
--   Gleason: col Matrix apply
-- statement:
--   The Gleason construction uses the col Matrix apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L73-L74
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L73-L74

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
omit [RCLike 𝕜]

theorem Gleason.colMatrix_apply (e : Fin k → EuclideanSpace 𝕜 (Fin N)) (a : Fin N) (i : Fin k) :
    colMatrix e a i = e i a := by sorry

attribute [defeq] Gleason.colMatrix_apply
