-- Prove2me | solution 1 for Gleason.tangent_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:29:13.176087+00:00
-- url     : https://prove2.me/submissions/b606af52-996a-4949-a3bf-3dca079fbcc0

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_42.hex_78.Thm_Gleason_norm_tangent

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he
namespace Gleason
theorem _root_.solution {z : ℂ} (hz : z ≠ 0) : tangent e₁ e₂ z ≠ 0 := by
  intro h
  have := norm_tangent he z
  rw [h, norm_zero] at this
  exact hz (norm_eq_zero.mp this.symm)
end Gleason
