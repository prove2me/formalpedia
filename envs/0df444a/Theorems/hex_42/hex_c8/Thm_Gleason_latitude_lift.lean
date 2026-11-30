-- Prove2me | Theorems.hex_42.hex_c8.Thm_Gleason_latitude_lift
-- name    : Gleason.latitude_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:55:23.717336+00:00
-- url     : https://prove2.me/theorems/42c8a6c4-b267-5ef1-a7bb-69ec0657df2e
-- title:
--   Gleason: latitude lift
-- statement:
--   The Gleason construction uses the latitude lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L151-L153
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L151-L153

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

theorem Gleason.latitude_lift (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) :
    latitude p (lift p v) = 1 / (1 + ‖v‖ ^ 2) := by sorry
