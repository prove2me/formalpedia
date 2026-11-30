-- Prove2me | solution 1 for LiCriterion.XiGrowth.integrand_le_of_mem_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:17.928554+00:00
-- url     : https://prove2.me/submissions/3bca281f-f301-49cd-bf91-f798ab7be0b0

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_2e.hex_d3.Thm_LiCriterion_XiGrowth_rpow_mul_exp_neg_le
import Theorems.hex_58.hex_4b.Thm_LiCriterion_XiGrowth_norm_f_modif_of_lt_one
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    (w : ℂ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    ‖(x : ℂ) ^ (w - 1) • PR.f_modif x‖ ≤
      C * rexp (max (3/2 - w.re) 0 * Real.log (max (3/2 - w.re) 0 / p)) := by
  obtain ⟨hx0, hx1⟩ := hx
  set A := max (3/2 - w.re) 0 with hAdef
  have hA0 : 0 ≤ A := le_max_right _ _
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · -- at `x = 1` the modified kernel vanishes
    have h1 : PR.f_modif 1 = 0 := by
      simp [WeakFEPair.f_modif, Set.mem_Ioi, Set.mem_Ioo]
    simp only [h1, smul_zero, norm_zero]
    positivity
  · -- `0 < x < 1`
    have hnorm : ‖(x : ℂ) ^ (w - 1) • PR.f_modif x‖ = x ^ (w.re - 1) * ‖PR.f_modif x‖ := by
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
    rw [hnorm]
    have hfb := norm_f_modif_of_lt_one hker hx0 hlt
    have hstep : x ^ (w.re - 1) * ‖PR.f_modif x‖
        ≤ x ^ (w.re - 1) * (x ^ (-(1/2) : ℝ) * (C * rexp (-(p / x)))) :=
      mul_le_mul_of_nonneg_left hfb (Real.rpow_nonneg hx0.le _)
    refine le_trans hstep ?_
    -- collect the powers of `x`
    have hxx : x ^ (w.re - 1) * x ^ (-(1/2) : ℝ) = x ^ (w.re - 3/2) := by
      rw [← Real.rpow_add hx0]; ring_nf
    have hcollect : x ^ (w.re - 1) * (x ^ (-(1/2) : ℝ) * (C * rexp (-(p / x))))
        = C * (x ^ (w.re - 3/2) * rexp (-(p / x))) := by
      rw [← hxx]; ring
    rw [hcollect]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    -- `x ^ (σ - 3/2) ≤ x ^ (-A)` because `x ≤ 1` and `-A ≤ σ - 3/2`
    have hmono : x ^ (w.re - 3/2) ≤ x ^ (-A) := by
      apply Real.rpow_le_rpow_of_exponent_ge hx0 hlt.le
      have : -A ≤ w.re - 3/2 := by
        simp only [hAdef, neg_le, le_max_iff]
        left; linarith
      linarith
    refine le_trans (mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le) ?_
    -- now apply the elementary majorant with `u = 1/x`
    have hu : (0:ℝ) < 1 / x := by positivity
    have hkey := rpow_mul_exp_neg_le (u := 1/x) (A := A) (p := p) hu hA0 hp
    have h1 : x ^ (-A) = (1/x) ^ A := by
      rw [one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]
    have h2 : -(p / x) = -(p * (1/x)) := by ring
    rw [h1, h2]
    exact hkey
end LiCriterion.XiGrowth
