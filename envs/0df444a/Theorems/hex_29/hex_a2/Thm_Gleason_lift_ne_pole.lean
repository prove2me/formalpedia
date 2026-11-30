-- Prove2me | Theorems.hex_29.hex_a2.Thm_Gleason_lift_ne_pole
-- name    : Gleason.lift_ne_pole
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:17:24.156839+00:00
-- url     : https://prove2.me/theorems/29a2b97b-0442-4d55-b00b-3af36a3e07e5
-- title:
--   Gleason: lift ne pole
-- statement:
--   The Gleason construction uses the lift ne pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L142-L149
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L142-L149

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

theorem Gleason.lift_ne_pole (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) (hv0 : v ≠ 0) : lift p v ≠ p := by sorry
