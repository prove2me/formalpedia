-- Prove2me | solution 1 for Gleason.spiral_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:19:03.963978+00:00
-- url     : https://prove2.me/submissions/6274ea6a-ea51-4abf-bdcd-c9a1e55c9fc4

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
theorem _root_.solution {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {θ : ℝ} (hcos : 0 < Real.cos θ) (k : ℕ) :
    spiral z₀ θ k ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero hz₀ (pow_ne_zero _ ?_)) (Complex.exp_ne_zero _)
  exact_mod_cast (inv_pos.mpr hcos).ne'
end Gleason
