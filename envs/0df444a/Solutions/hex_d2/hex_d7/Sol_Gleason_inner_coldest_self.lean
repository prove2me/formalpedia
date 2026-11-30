-- Prove2me | solution 1 for Gleason.inner_coldest_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:47:30.383255+00:00
-- url     : https://prove2.me/submissions/fca8667c-fc04-4796-abdb-0006da840118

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
namespace Gleason
theorem _root_.solution (p : EuclideanSpace ℝ (Fin 3)) {s : EuclideanSpace ℝ (Fin 3)}
    (hs : ‖s‖ = 1) : ⟪s, coldest p s⟫_ℝ = 0 := by
  rw [coldest, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    hs, real_inner_comm]
  ring
end Gleason
