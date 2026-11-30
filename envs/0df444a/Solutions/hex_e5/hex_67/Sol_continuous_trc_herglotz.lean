-- Prove2me | solution 1 for continuous_trc_herglotz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:37.847337+00:00
-- url     : https://prove2.me/submissions/8ba86a67-0337-445b-96a2-9229af648bbd

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_28.hex_5c.Thm_continuous_herglotzWave
public import Theorems.hex_99.hex_a8.Thm_continuous_circleCurve

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) {U : Set ℂ} (hDU : closedBall (0 : ℂ) 1 ⊆ U)
    (hF : DifferentiableOn ℂ F U) (k : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (a : CircFun) :
    Continuous (trc F (herglotzWave k a) r) :=
  (continuous_herglotzWave k a).comp (continuous_circleCurve F hDU hF hr)
