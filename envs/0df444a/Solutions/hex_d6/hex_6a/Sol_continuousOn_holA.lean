-- Prove2me | solution 1 for continuousOn_holA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:10.373221+00:00
-- url     : https://prove2.me/submissions/b1889acd-7bce-45eb-b0e7-76fcbd237f45

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_43.hex_39.Thm_norm_holA_sub_le


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) :
    ContinuousOn (holA G k) (Ico 0 1) := by
  intro r₀ hr₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨η, hη, h⟩ := norm_holA_sub_le k hG hr₀ (half_pos hε)
  refine ⟨η, hη, fun s hs hsη => ?_⟩
  rw [dist_eq_norm]
  rw [Real.dist_eq] at hsη
  exact lt_of_le_of_lt (h s hs hsη k (by simpa using hη)) (half_lt_self hε)
