-- Prove2me | solution 1 for scale_hyps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:20.781077+00:00
-- url     : https://prove2.me/submissions/aefdc770-bedf-49f9-9b4c-f4deabb1f63a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric
theorem _root_.solution {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : Set.InjOn G (ball 0 1))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    closedBall (0 : ℂ) 1 ⊆ ball 0 (1 / s) ∧
      DifferentiableOn ℂ (fun z => G ((s : ℂ) * z)) (ball 0 (1 / s)) ∧
      Set.InjOn (fun z => G ((s : ℂ) * z)) (ball 0 (1 / s)) := by
  have hmem : ∀ x ∈ ball (0 : ℂ) (1 / s), (s : ℂ) * x ∈ ball (0 : ℂ) 1 := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    calc s * ‖x‖ < s * (1 / s) := by gcongr
      _ = 1 := by field_simp
  refine ⟨closedBall_subset_ball (by rw [lt_div_iff₀ hs0]; linarith), ?_, ?_⟩
  · intro z hz
    exact (hG.differentiableAt (isOpen_ball.mem_nhds (hmem z hz))).comp z
      ((differentiableAt_id.const_mul _)) |>.differentiableWithinAt
  · intro z hz w hw hzw
    have := hinj (hmem z hz) (hmem w hw) hzw
    exact mul_left_cancel₀ (by exact_mod_cast hs0.ne') this
