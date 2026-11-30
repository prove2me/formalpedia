-- Prove2me | Theorems.hex_44.hex_73.Thm_Gleason_lift_mem_descent_iff
-- name    : Gleason.lift_mem_descent_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:20:40.992855+00:00
-- url     : https://prove2.me/theorems/4473a7e0-95a4-481c-afba-80f090dbe4cc
-- title:
--   Gleason: lift mem descent iff
-- statement:
--   **The gnomonic dictionary.** `lift p w` lies on the descent through `lift p v` iff
--   `⟪w, v⟫ = ‖v‖²`: the descent is the tangent line to the latitude circle.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L178-L221
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L178-L221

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

theorem Gleason.lift_mem_descent_iff (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) (hw : ⟪p, w⟫_ℝ = 0)
    (hv0 : v ≠ 0) : lift p w ∈ descent p (lift p v) ↔ ⟪w, v⟫_ℝ = ‖v‖ ^ 2 := by sorry
