-- Prove2me | Theorems.hex_05.hex_17.Thm_Gleason_lift_tangent_mem
-- name    : Gleason.lift_tangent_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:01:45.126827+00:00
-- url     : https://prove2.me/theorems/0517299e-05f0-4ed6-9547-a6805ae13298
-- title:
--   Gleason: lift tangent mem
-- statement:
--   The Gleason construction uses the lift tangent mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L455-L459
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L455-L459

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

theorem Gleason.lift_tangent_mem (z : ℂ) (hz : z ≠ 0) :
    lift p (tangent e₁ e₂ z) ∈ northern p ∧ lift p (tangent e₁ e₂ z) ≠ p := by sorry
