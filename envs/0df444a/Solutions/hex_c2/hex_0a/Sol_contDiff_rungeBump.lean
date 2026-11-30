-- Prove2me | solution 1 for contDiff_rungeBump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:34:32.616848+00:00
-- url     : https://prove2.me/submissions/77077b49-7e72-490c-a831-4453d3af674d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (ρ1 : ℝ) {n : ℕ∞} : ContDiff ℝ n (rungeBump ρ1) := by
  have : rungeBump ρ1 = fun y : ℂ => Real.smoothTransition (1 - ‖y‖ ^ 2 / ρ1 ^ 2) := rfl
  rw [this]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
