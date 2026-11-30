-- Prove2me | Theorems.hex_1f.hex_ce.Thm_Gleason_inner_lift
-- name    : Gleason.inner_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:19:52.31674+00:00
-- url     : https://prove2.me/theorems/1fce9619-579e-5fbf-8d6f-bafc31d3b33a
-- title:
--   Gleason: inner lift
-- statement:
--   The Gleason construction uses the inner lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L132-L134
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L132-L134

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
variable {p v w : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.inner_lift (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) : ⟪p, lift p v⟫_ℝ = ‖p + v‖⁻¹ := by sorry
