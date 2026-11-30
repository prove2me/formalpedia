-- Prove2me | solution 1 for LiCriterion.XiGrowth.norm_riemannXi_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:13:17.166968+00:00
-- url     : https://prove2.me/submissions/a9043fbb-d25e-425b-acd0-694e5110c06e

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_33.hex_e3.Thm_P2M_LiCriterion_XiGrowth_norm_completedRiemannZeta__le_0774a37c2291
import Theorems.hex_d6.hex_64.Thm_LiCriterion_XiGrowth_cst_pos
import Theorems.hex_1a.hex_67.Thm_LiCriterion_XiGrowth_bnd_le_exp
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
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖riemannXi z‖
      ≤ rexp (‖z‖ * (4 * Real.log ‖z‖ +
          (max (Real.log (C * (1 + 2/p) + 1)) 0 + 2 + 4 * cst p))) := by
  set r := ‖z‖ with hrdef
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le zero_lt_one hz
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hz
  have hc := cst_pos p
  set D := C * (1 + 2/p) with hD
  have hD0 : 0 < D := by rw [hD]; positivity
  -- pointwise bound on ξ
  have hΛ : ‖completedRiemannZeta₀ z‖ ≤ bnd C p r := norm_completedRiemannZeta₀_le hC hp hker z
  have hxi : ‖riemannXi z‖ ≤ (1/2) * r * (r + 1) * bnd C p r + 1/2 := by
    have hdef : riemannXi z = (1/2 : ℂ) * z * (z - 1) * completedRiemannZeta₀ z + (1/2 : ℂ) := rfl
    rw [hdef]
    refine le_trans (norm_add_le _ _) ?_
    have h1 : ‖(1/2 : ℂ) * z * (z - 1) * completedRiemannZeta₀ z‖
        = (1/2) * r * ‖z - 1‖ * ‖completedRiemannZeta₀ z‖ := by
      simp [hrdef]
    have h2 : ‖z - 1‖ ≤ r + 1 := le_trans (norm_sub_le _ _) (by simp [hrdef])
    have h3 : ‖(1/2 : ℂ)‖ = 1/2 := by simp
    rw [h1, h3]
    have hbn : 0 ≤ bnd C p r := by unfold bnd; positivity
    have hstep : (1/2) * r * ‖z - 1‖ * ‖completedRiemannZeta₀ z‖
        ≤ (1/2) * r * (r + 1) * bnd C p r := by
      apply mul_le_mul _ hΛ (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  -- collapse the majorant
  have hb := bnd_le_exp (C := C) (p := p) hC hp hz
  have hmul : (1/2) * r * (r + 1) * bnd C p r + 1/2
      ≤ (D + 1) * r ^ 2 * rexp (4 * r * (Real.log r + cst p)) := by
    have he1 : (1:ℝ) ≤ rexp (4 * r * (Real.log r + cst p)) :=
      Real.one_le_exp (by positivity)
    have hpoly : (1/2) * r * (r + 1) ≤ r ^ 2 := by nlinarith
    have hbn : 0 ≤ bnd C p r := by unfold bnd; positivity
    have h1 : (1/2) * r * (r + 1) * bnd C p r
        ≤ r ^ 2 * (D * rexp (4 * r * (Real.log r + cst p))) := by
      apply mul_le_mul hpoly hb hbn (by positivity)
    have h2 : (1:ℝ)/2 ≤ 1 * r ^ 2 * rexp (4 * r * (Real.log r + cst p)) := by
      nlinarith [sq_nonneg (r - 1), hz, Real.exp_pos (4 * r * (Real.log r + cst p))]
    nlinarith [h1, h2, Real.exp_pos (4 * r * (Real.log r + cst p))]
  -- turn the polynomial prefactor into an exponential
  have hr2 : rexp (2 * Real.log r) = r ^ 2 := by
    rw [show (2:ℝ) * Real.log r = Real.log r + Real.log r by ring, Real.exp_add,
      Real.exp_log hr0]
    ring
  have hpre : (D + 1) * r ^ 2 = rexp (Real.log (D + 1) + 2 * Real.log r) := by
    rw [Real.exp_add, Real.exp_log (by positivity), hr2]
  have hfinal : Real.log (D + 1) + 2 * Real.log r + 4 * r * (Real.log r + cst p)
      ≤ r * (4 * Real.log r + (max (Real.log (D + 1)) 0 + 2 + 4 * cst p)) := by
    have h1 : Real.log (D + 1) ≤ max (Real.log (D + 1)) 0 * r := by
      have hm : 0 ≤ max (Real.log (D + 1)) 0 := le_max_right _ _
      nlinarith [le_max_left (Real.log (D + 1)) 0]
    have h2 : 2 * Real.log r ≤ 2 * r := by
      nlinarith [Real.log_le_sub_one_of_pos hr0]
    nlinarith [hc.le]
  calc ‖riemannXi z‖ ≤ (1/2) * r * (r + 1) * bnd C p r + 1/2 := hxi
    _ ≤ (D + 1) * r ^ 2 * rexp (4 * r * (Real.log r + cst p)) := hmul
    _ = rexp (Real.log (D + 1) + 2 * Real.log r) * rexp (4 * r * (Real.log r + cst p)) := by
        rw [hpre]
    _ = rexp (Real.log (D + 1) + 2 * Real.log r + 4 * r * (Real.log r + cst p)) := by
        rw [← Real.exp_add]
    _ ≤ rexp (r * (4 * Real.log r + (max (Real.log (D + 1)) 0 + 2 + 4 * cst p))) :=
        Real.exp_le_exp.2 hfinal
end LiCriterion.XiGrowth
