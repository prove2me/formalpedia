-- Prove2me | solution 1 for Annulus.volume_ball_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:45.886266+00:00
-- url     : https://prove2.me/submissions/52b6948a-3e5e-4b86-95f1-ca117f66b359

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Theorems.hex_88.hex_83.Thm_Annulus_volume_strip_inter_ball_le


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (z : Plane) (r : ℝ) :
    volume (ball z r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  set e : Plane := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hsub : ball z r ⊆ {x : Plane | |inner ℝ x e - inner ℝ z e| ≤ r} ∩ closedBall z r := by
    intro x hx
    refine ⟨?_, ball_subset_closedBall hx⟩
    simp only [mem_setOf_eq]
    rw [← inner_sub_left]
    have := abs_real_inner_le_norm (x - z) e
    rw [he, mul_one, ← dist_eq_norm] at this
    exact this.trans (mem_ball.1 hx).le
  refine (measure_mono hsub).trans ((volume_strip_inter_ball_le he _ r z r).trans ?_)
  apply ENNReal.ofReal_le_ofReal; nlinarith
end Annulus
