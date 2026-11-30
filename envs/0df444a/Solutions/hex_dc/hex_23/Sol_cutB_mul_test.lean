-- Prove2me | solution 1 for cutB_mul_test
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:24.950478+00:00
-- url     : https://prove2.me/submissions/7171dd72-7770-4065-beb4-3ab4be88630b

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_25.hex_26.Thm_contDiff_cutB
public import Theorems.hex_0b.hex_5f.Thm_cutB_eq_zero


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    {t : ℝ} (ht : 0 < t) : (fun x => cutB t x * g x) ∈ testFunctions (ball (0 : ℂ) 1) := by
  have hsupp : Function.support (fun x => cutB t x * g x) ⊆ {z : ℂ | ‖z‖ ^ 2 ≤ 1 - t} := by
    intro z hz
    by_contra h
    simp only [mem_setOf_eq, not_le] at h
    exact hz (by simp [cutB_eq_zero ht (by linarith)])
  have hcl : IsClosed {z : ℂ | ‖z‖ ^ 2 ≤ 1 - t} :=
    isClosed_le (continuous_norm.pow 2) continuous_const
  refine ⟨(contDiff_cutB t).mul hg, hgc.mul_left, (closure_minimal hsupp hcl).trans ?_⟩
  intro z hz
  simp only [mem_setOf_eq] at hz
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg z]
