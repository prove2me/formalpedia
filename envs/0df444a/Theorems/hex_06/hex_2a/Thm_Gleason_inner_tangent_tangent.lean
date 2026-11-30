-- Prove2me | Theorems.hex_06.hex_2a.Thm_Gleason_inner_tangent_tangent
-- name    : Gleason.inner_tangent_tangent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:33:50.326262+00:00
-- url     : https://prove2.me/theorems/062a959d-d421-5954-a418-c6d1f6e82c3f
-- title:
--   Gleason: inner tangent tangent
-- statement:
--   The Gleason construction uses the inner tangent tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L238-L246
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L238-L246

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he

theorem Gleason.inner_tangent_tangent (z w : ℂ) :
    ⟪tangent e₁ e₂ z, tangent e₁ e₂ w⟫_ℝ = (z * conj w).re := by sorry
