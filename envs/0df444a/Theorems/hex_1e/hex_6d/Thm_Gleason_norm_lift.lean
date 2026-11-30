-- Prove2me | Theorems.hex_1e.hex_6d.Thm_Gleason_norm_lift
-- name    : Gleason.norm_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:16:55.188051+00:00
-- url     : https://prove2.me/theorems/1e6daf80-ede9-56e7-8501-56db19da629e
-- title:
--   Gleason: norm lift
-- statement:
--   The Gleason construction uses the norm lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L128-L130
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L128-L130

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

theorem Gleason.norm_lift (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) : ‖lift p v‖ = 1 := by sorry
