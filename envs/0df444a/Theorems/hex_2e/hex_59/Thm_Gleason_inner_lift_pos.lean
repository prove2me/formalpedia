-- Prove2me | Theorems.hex_2e.hex_59.Thm_Gleason_inner_lift_pos
-- name    : Gleason.inner_lift_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:16:57.997213+00:00
-- url     : https://prove2.me/theorems/2e596f79-bfd6-5d7b-ba4f-4af174f73775
-- title:
--   Gleason: inner lift pos
-- statement:
--   The Gleason construction uses the inner lift pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L136-L137
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L136-L137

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

theorem Gleason.inner_lift_pos (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) : 0 < ⟪p, lift p v⟫_ℝ := by sorry
