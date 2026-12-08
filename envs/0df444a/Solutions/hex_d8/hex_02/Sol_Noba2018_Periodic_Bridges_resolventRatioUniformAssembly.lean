-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.resolventRatioUniformAssembly
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:52:17.783392+00:00
-- url     : https://prove2.me/submissions/3df6df6a-9ef1-4f45-b736-b2e35e54ec82

import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
open Filter Set
set_option autoImplicit false

theorem solution (A C H : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (b₀ b₁ x : ℝ)
    (hW : 0 < W b₀) (hMn : ∀ b ∈ Icc b₀ b₁, W b₀ ≤ W b)
    (hA : ∀ r > 0, ∀ b ∈ Icc b₀ b₁, A r b = W x-H r b+W b*C r b)
    (hH : ∀ δ > 0, ∀ᶠ r in atTop, ∀ b ∈ Icc b₀ b₁, |H r b-W x| < δ)
    (hC : ∀ δ > 0, ∀ᶠ r in atTop, ∀ b ∈ Icc b₀ b₁, |C r b-1| < δ) :
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ b ∈ Icc b₀ b₁, |A r b/W b-1| < ε := by
  intro ε hε
  have hh : 0 < ε/2 := half_pos hε
  filter_upwards [eventually_gt_atTop (0:ℝ),hH (ε/2 * W b₀) (mul_pos hh hW),hC (ε/2) hh]
    with r hr hhr hcr
  intro b hb
  have hWb : 0 < W b := hW.trans_le (hMn b hb)
  have he : A r b/W b-1 = (W x-H r b)/W b+(C r b-1) := by
    rw [hA r hr b hb]
    field_simp [hWb.ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans_lt ?_
  have h₁ : |(W x-H r b)/W b| < ε/2 := by
    rw [abs_div,abs_of_pos hWb,abs_sub_comm]
    exact (div_lt_iff₀ hWb).mpr ((hhr b hb).trans_le (mul_le_mul_of_nonneg_left (hMn b hb) hh.le))
  have h₂ := hcr b hb
  linarith
