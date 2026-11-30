-- Prove2me | solution 1 for integral_abs_diskGreen_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:03.981106+00:00
-- url     : https://prove2.me/submissions/55c07f2e-8295-4202-9500-9c1146003d13

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
theorem _root_.solution {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ η in ball (0 : ℂ) 1, |diskGreen w η| ≤
      √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const := by
  have h1 : MemLp (fun _ : ℂ => (1 : ℝ)) 2 (volume.restrict (ball (0 : ℂ) 1)) := memLp_const 1
  have h := abs_integral_mul_le_sqrt h1 (memLp_diskGreen hw).abs
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, Pi.abs_apply, sq_abs] at h
  rw [measureReal_restrict_apply_univ] at h
  refine (le_abs_self _).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (diskGreen_sq_integrable hw).2)
    (Real.sqrt_nonneg _)
