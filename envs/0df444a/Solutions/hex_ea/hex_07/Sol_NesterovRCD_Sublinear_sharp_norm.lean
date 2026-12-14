-- Prove2me | solution 1 for NesterovRCD.Sublinear.sharp_norm
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:50.977127+00:00
-- url     : https://prove2.me/submissions/6fae078d-810a-4834-b109-48a8204e1c64

import Mathlib
import Definitions.hex_28.hex_e0.Def_NesterovRCD_Sublinear_Basic

open NesterovRCD.Sublinear

theorem solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (s : F →L[ℝ] ℝ) (v : F) (hv : IsSharp s v) :
    ‖v‖ = ‖s‖ ∧ s v = ‖s‖ ^ 2 := by
  have hzero : 0 ≤ s v - ‖v‖ ^ 2 / 2 := by simpa using hv 0
  have hop : ‖s‖ ^ 2 ≤ 2 * (s v - ‖v‖ ^ 2 / 2) := by
    apply (Real.le_sqrt (norm_nonneg s) (mul_nonneg (by norm_num) hzero)).mp
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _) ?_
    intro w hw
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    have h := hv (s w • w)
    rw [map_smul, smul_eq_mul, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs] at h
    linarith only [h]
  have hup : s v ≤ ‖s‖ * ‖v‖ := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using s.le_opNorm v)
  have heq : ‖v‖ = ‖s‖ := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [hop, hup, sq_nonneg (‖v‖ - ‖s‖)]
  rw [heq] at hop hup
  exact ⟨heq, by linarith only [hop, hup]⟩
