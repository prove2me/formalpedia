-- Prove2me | Theorems.hex_25.hex_dd.Thm_Gleason_lift_mem_northern
-- name    : Gleason.lift_mem_northern
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:55:20.769241+00:00
-- url     : https://prove2.me/theorems/25ddacc6-4422-4b61-b33d-1afad9fba141
-- title:
--   Gleason: lift mem northern
-- statement:
--   The Gleason construction uses the lift mem northern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L139-L140
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L139-L140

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

theorem Gleason.lift_mem_northern (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) : lift p v ∈ northern p := by sorry
