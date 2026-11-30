-- Prove2me | solution 1 for integral_norm_mul_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:49:23.521938+00:00
-- url     : https://prove2.me/submissions/67978d17-eb40-41e2-9286-3190f52a5336

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℂ → E} {g : ℂ → F} (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ t, ‖f t‖ * ‖g t‖ ≤ Real.sqrt (∫ t, ‖f t‖ ^ 2) * Real.sqrt (∫ t, ‖g t‖ ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (f := fun t => ‖f t‖) (g := fun t => ‖g t‖)
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _)
    (by rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact hf.norm)
    (by rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact hg.norm)
  simp only [Real.rpow_two] at h
  rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
