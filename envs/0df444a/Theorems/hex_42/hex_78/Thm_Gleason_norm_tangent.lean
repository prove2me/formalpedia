-- Prove2me | Theorems.hex_42.hex_78.Thm_Gleason_norm_tangent
-- name    : Gleason.norm_tangent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:34:08.991904+00:00
-- url     : https://prove2.me/theorems/4278d75d-cab2-4fdc-9939-c98223d0d4d2
-- title:
--   Gleason: norm tangent
-- statement:
--   The Gleason construction uses the norm tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L252-L256
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L252-L256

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

theorem Gleason.norm_tangent (z : ℂ) : ‖tangent e₁ e₂ z‖ = ‖z‖ := by sorry
