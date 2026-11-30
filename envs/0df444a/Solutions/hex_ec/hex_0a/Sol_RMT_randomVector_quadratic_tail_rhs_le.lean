-- Prove2me | solution 1 for RMT.randomVector_quadratic_tail_rhs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:57.637527+00:00
-- url     : https://prove2.me/submissions/36788438-9d21-43a1-9741-f4d73adc1945

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} (hn : 0 < n)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t)
    (ht_le : t ≤ √(n : ℝ)) (hK_lower : 1 / (4 * exp 1 ^ 2) ≤ K ^ 2)
    {O F : ℝ} (hO_pos : 0 < O) (hO_le : O ≤ 1) (hF_sq : F ^ 2 = (n : ℝ)) :
    2 * exp (-(1 / (4 * hdpHansonWrightConstant)) *
        min ((√(n : ℝ) * t) ^ 2 / ((2 * K) ^ 4 * F ^ 2))
          ((√(n : ℝ) * t) / ((2 * K) ^ 2 * O))) ≤
      2 * exp (-(randomVectorLowerTailConstant * t ^ 2 / K ^ 4)) := by
  let d : ℝ := t ^ 2 / (16 * exp 1 ^ 2 * K ^ 4)
  have hnR_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_sq : (√(n : ℝ)) ^ 2 = (n : ℝ) := sq_sqrt hnR_pos.le
  have hKsq_pos : 0 < K ^ 2 := sq_pos_of_pos hK
  have hK4_pos : 0 < K ^ 4 := pow_pos hK 4
  have hexp_sq_ge_one : 1 ≤ exp 1 ^ 2 := by
    have hone_exp : 1 ≤ exp 1 := by
      exact one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hfirst :
      d ≤ (√(n : ℝ) * t) ^ 2 / ((2 * K) ^ 4 * F ^ 2) := by
    have hfirst_eq :
        (√(n : ℝ) * t) ^ 2 / ((2 * K) ^ 4 * F ^ 2) =
          t ^ 2 / (16 * K ^ 4) := by
      rw [hF_sq]
      field_simp [hK.ne', ne_of_gt hnR_pos]
      nlinarith [hsqrt_sq]
    rw [hfirst_eq]
    dsimp [d]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 16 * exp 1 ^ 2 * K ^ 4)
      (by positivity : (0 : ℝ) < 16 * K ^ 4)]
    have hden_le : 16 * K ^ 4 ≤ 16 * exp 1 ^ 2 * K ^ 4 := by
      nlinarith [hexp_sq_ge_one, hK4_pos.le]
    exact mul_le_mul_of_nonneg_left hden_le (sq_nonneg t)
  have hsecond :
      d ≤ (√(n : ℝ) * t) / ((2 * K) ^ 2 * O) := by
    have hden_pos : 0 < (2 * K) ^ 2 * O := by positivity
    have hbasic : t ^ 2 / (4 * K ^ 2) ≤ (√(n : ℝ) * t) / ((2 * K) ^ 2 * O) := by
      have htO_le : t * O ≤ √(n : ℝ) := by
        calc
          t * O ≤ t * 1 := mul_le_mul_of_nonneg_left hO_le ht.le
          _ = t := by ring
          _ ≤ √(n : ℝ) := ht_le
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * K ^ 2) hden_pos]
      ring_nf
      have ht_mul : t * (t * O) ≤ t * √(n : ℝ) :=
        mul_le_mul_of_nonneg_left htO_le ht.le
      have hscaled : 4 * K ^ 2 * (t * (t * O)) ≤ 4 * K ^ 2 * (t * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left ht_mul (by positivity)
      nlinarith [hscaled]
    have hd_le_basic : d ≤ t ^ 2 / (4 * K ^ 2) := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 16 * exp 1 ^ 2 * K ^ 4)
        (by positivity : (0 : ℝ) < 4 * K ^ 2)]
      have hKlower' : 1 ≤ 4 * exp 1 ^ 2 * K ^ 2 := by
        have hden_pos' : 0 < 4 * exp 1 ^ 2 := by positivity
        have htmp := (div_le_iff₀ hden_pos').mp hK_lower
        nlinarith
      have hden_le : 4 * K ^ 2 ≤ 16 * exp 1 ^ 2 * K ^ 4 := by
        have hmul := mul_le_mul_of_nonneg_left hKlower'
          (by positivity : 0 ≤ 4 * K ^ 2)
        nlinarith [hmul]
      exact mul_le_mul_of_nonneg_left hden_le (sq_nonneg t)
    exact hd_le_basic.trans hbasic
  have hmin : d ≤
      min ((√(n : ℝ) * t) ^ 2 / ((2 * K) ^ 4 * F ^ 2))
        ((√(n : ℝ) * t) / ((2 * K) ^ 2 * O)) :=
    le_min hfirst hsecond
  have hC : 0 < hdpHansonWrightConstant := by
    unfold hdpHansonWrightConstant
    positivity
  have hcoef_nonpos : -(1 / (4 * hdpHansonWrightConstant)) ≤ 0 := by
    have hpos : 0 ≤ 1 / (4 * hdpHansonWrightConstant) := by positivity
    linarith
  have harg :
      -(1 / (4 * hdpHansonWrightConstant)) *
          min ((√(n : ℝ) * t) ^ 2 / ((2 * K) ^ 4 * F ^ 2))
            ((√(n : ℝ) * t) / ((2 * K) ^ 2 * O)) ≤
        -(randomVectorLowerTailConstant * t ^ 2 / K ^ 4) := by
    calc
      -(1 / (4 * hdpHansonWrightConstant)) *
          min ((√(n : ℝ) * t) ^ 2 / ((2 * K) ^ 4 * F ^ 2))
            ((√(n : ℝ) * t) / ((2 * K) ^ 2 * O))
          ≤ -(1 / (4 * hdpHansonWrightConstant)) * d :=
            mul_le_mul_of_nonpos_left hmin hcoef_nonpos
      _ = -(randomVectorLowerTailConstant * t ^ 2 / K ^ 4) := by
        unfold randomVectorLowerTailConstant
        dsimp [d]
        field_simp [hK.ne', hC.ne', (exp_pos 1).ne']
        ring
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr harg) (by norm_num)
end RMT
