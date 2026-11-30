-- Prove2me | solution 1 for fderiv_herglotzWave_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:25:30.258523+00:00
-- url     : https://prove2.me/submissions/1523d861-a370-4c07-841d-9ddfc8bde8a8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_5b.hex_bb.Thm_circPos_apply
public import Theorems.hex_cb.hex_0c.Thm_circCoeff_mul_fourier
public import Theorems.hex_13.hex_70.Thm_herglotzDir_mul_phase
public import Theorems.hex_dd.hex_ce.Thm_hasFDerivAt_herglotzWave

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (k : ℝ) (a : CircFun) (z w : ℂ) :
    fderiv ℝ (herglotzWave k a) z w = (-(I * k / 2)) *
      (w * herglotzVec k a z 0 + conj w * circCoeff (-1) (herglotzDir k a z)) := by
  rw [(hasFDerivAt_herglotzWave k a z).fderiv]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.coe_restrictScalars']
  rw [herglotzDir_mul_phase, map_smul, map_add, map_smul, map_smul, circCoeff_mul_fourier,
    circCoeff_mul_fourier, herglotzVec, circPos_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  norm_num
