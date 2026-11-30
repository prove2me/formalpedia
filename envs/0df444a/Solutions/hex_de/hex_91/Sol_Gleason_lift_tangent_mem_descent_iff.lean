-- Prove2me | solution 1 for Gleason.lift_tangent_mem_descent_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:44:42.804068+00:00
-- url     : https://prove2.me/submissions/fc033d03-a167-495b-ae39-7be011b6dcaa

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_44.hex_73.Thm_Gleason_lift_mem_descent_iff
public import Theorems.hex_06.hex_2a.Thm_Gleason_inner_tangent_tangent
public import Theorems.hex_9b.hex_60.Thm_Gleason_norm_sq_tangent
public import Theorems.hex_ff.hex_25.Thm_Gleason_inner_pole_tangent
public import Theorems.hex_c6.hex_a8.Thm_Gleason_tangent_ne_zero
public import Theorems.hex_fc.hex_46.Thm_Gleason_orthonormal_triple_iff


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
namespace Gleason
theorem _root_.solution {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he : Orthonormal ℝ ![p, e₁, e₂]) {z w : ℂ} (hz : z ≠ 0) :
    lift p (tangent e₁ e₂ w) ∈ descent p (lift p (tangent e₁ e₂ z))
      ↔ (w * conj z).re = ‖z‖ ^ 2 := by
  have hp : ‖p‖ = 1 := (orthonormal_triple_iff.mp he).1
  rw [lift_mem_descent_iff hp (inner_pole_tangent he z) (inner_pole_tangent he w)
    (tangent_ne_zero he hz), inner_tangent_tangent he, norm_sq_tangent he]
end Gleason
