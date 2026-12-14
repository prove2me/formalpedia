-- Prove2me | solution 1 for SutterCapApprox.lemma_E_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:22.933637+00:00
-- url     : https://prove2.me/submissions/52a7e758-3dea-4827-835a-a8371b55d58f

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous

open Matrix MeasureTheory SutterCapApprox
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

private lemma logb_two_le_tangent {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x ≤ x * (Real.logb 2 (Real.exp 1) / Real.exp 1) := by
  have he := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hx he)
  rw [Real.log_div hx.ne' he.ne', Real.log_exp] at h
  have hlog : Real.log x ≤ x / Real.exp 1 := (sub_le_sub_iff_right 1).mp h
  rw [Real.logb, Real.logb, Real.log_exp]
  calc
    Real.log x / Real.log 2 ≤ x / Real.exp 1 / Real.log 2 :=
      div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    _ = x * (1 / Real.log 2 / Real.exp 1) := by ring

theorem solution (α : ℝ) (hα : 0 ≤ α) :
    let β : ℝ := 1 + Real.logb 2 (Real.exp 1) / Real.exp 1
    ∀ ε : ℝ, 0 < ε → ε < (2 : ℝ) ^ α * β → ∀ ν : ℝ, 0 < ν →
      ν ≤ ε / (β * (α + Real.logb 2 (β * ε⁻¹))) → ν * (Real.logb 2 ν⁻¹ + α) ≤ ε := by
  clear hα -- The upper bound on ε suffices for any real α.
  intro β ε hε hεmax ν hν hbound
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hβ : 0 < β := by
    unfold β
    rw [Real.logb, Real.log_exp]
    exact add_pos zero_lt_one (div_pos (div_pos zero_lt_one (Real.log_pos h₂)) (Real.exp_pos _))
  have hy := div_pos hε hβ
  have hlog : Real.logb 2 (ε / β) < α :=
    (Real.logb_lt_iff_lt_rpow h₂ hy).mpr ((div_lt_iff₀ hβ).mpr hεmax)
  rw [← div_eq_mul_inv β ε, ← inv_div ε β, Real.logb_inv, ← sub_eq_add_neg, ← div_div] at hbound
  have hmain := (le_div_iff₀ (sub_pos.mpr hlog)).mp hbound
  calc
    ν * (Real.logb 2 ν⁻¹ + α) =
        ν * (α - Real.logb 2 (ε / β)) + ν * Real.logb 2 (ε / β / ν) := by
      rw [Real.logb_inv, Real.logb_div hy.ne' hν.ne']
      ring
    _ ≤ ε / β + ν * (ε / β / ν * (Real.logb 2 (Real.exp 1) / Real.exp 1)) :=
      add_le_add hmain (mul_le_mul_of_nonneg_left (logb_two_le_tangent (div_pos hy hν)) hν.le)
    _ = ε := by
      rw [← mul_assoc ν, mul_div_cancel₀ _ hν.ne', ← mul_one_add]
      exact div_mul_cancel₀ ε hβ.ne'
