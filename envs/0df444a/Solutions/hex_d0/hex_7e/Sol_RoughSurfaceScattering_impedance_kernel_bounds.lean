-- Prove2me | solution 1 for RoughSurfaceScattering.impedance_kernel_bounds
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T22:48:35.969823+00:00
-- url     : https://prove2.me/submissions/44dbfcda-5d58-4455-bd2c-81b75dc0df8d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2


open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (a : ℝ) (ha : a < finf f) (x0 : R2) (hx0 : x0 ∈ Dplus f) :
    ∃ r > (0 : ℝ), Metric.closedBall x0 r ⊆ Dplus f ∧ ∃ C : ℝ,
      ∀ x ∈ Metric.closedBall x0 r, ∀ t : ℝ,
        ‖Gimp k a 1 x (gpt f t)‖ ≤ C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun y => Gimp k a 1 x y) (gpt f t) (normalUp f t)‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x‖ ≤ C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)) x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) := by
  have hge : ∀ t, finf f ≤ f t := by
    obtain ⟨-, -, ⟨C, hC⟩, -, -⟩ := hf
    exact fun t => ciInf_le ⟨-C, by rintro _ ⟨s, rfl⟩; have := hC s; rw [abs_le] at this; linarith⟩ t
  have hx0' : f (x0 0) < x0 1 := hx0
  obtain ⟨r0, hr0, C, hC⟩ := Gimp_kernel_decay_c2 f hf k hk a 1 (Or.inl rfl)
    (fun t => by have := hge t; linarith) x0 (by have := hge (x0 0); linarith) (ne_of_gt hx0')
  have hopen : IsOpen (Dplus f) := by
    have hfc : Continuous f := hf.1.continuous
    exact isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨r1, hr1, hsub⟩ := Metric.isOpen_iff.1 hopen x0 hx0
  refine ⟨min r0 r1 / 2, by positivity, ?_, C, fun x hx t => ?_⟩
  · intro x hx
    apply hsub
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    have : min r0 r1 ≤ r1 := min_le_right _ _
    linarith [half_lt_self (lt_min hr0 hr1)]
  · have hxb : x ∈ Metric.ball x0 r0 := by
      rw [Metric.mem_closedBall] at hx
      rw [Metric.mem_ball]
      have : min r0 r1 ≤ r0 := min_le_left _ _
      linarith [half_lt_self (lt_min hr0 hr1)]
    obtain ⟨⟨s0, s1, -⟩, ⟨d0, d1, -⟩⟩ := hC x hxb t
    exact ⟨s0, d0, s1, d1⟩
