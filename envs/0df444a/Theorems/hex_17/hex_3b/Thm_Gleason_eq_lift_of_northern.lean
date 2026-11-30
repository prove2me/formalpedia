-- Prove2me | Theorems.hex_17.hex_3b.Thm_Gleason_eq_lift_of_northern
-- name    : Gleason.eq_lift_of_northern
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:20:14.732254+00:00
-- url     : https://prove2.me/theorems/173b1a39-3628-47b0-b8ff-823ed999a6dd
-- title:
--   Gleason: eq lift of northern
-- statement:
--   Every point of the open northern hemisphere is the lift of `⟪p, s⟫⁻¹ s − p`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L164-L174
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L164-L174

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

theorem Gleason.eq_lift_of_northern (hp : ‖p‖ = 1) {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1)
    (hps : 0 < ⟪p, s⟫_ℝ) :
    ⟪p, (⟪p, s⟫_ℝ)⁻¹ • s - p⟫_ℝ = 0 ∧ s = lift p ((⟪p, s⟫_ℝ)⁻¹ • s - p) := by sorry
