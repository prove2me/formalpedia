-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.norm_hurwitz_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:38.700959+00:00
-- url     : https://prove2.me/submissions/0772f27f-5bf1-40fb-afde-4f67f9ffb0f8

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_4d.hex_a1.Thm_GlobalTheory_RealPeriodCocycle_half_le_norm_exp_sub_one
import Theorems.hex_54.hex_61.Thm_GlobalTheory_RealPeriodCocycle_radius_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle
namespace GlobalTheory.RealPeriodCocycle
theorem _root_.solution (n : ℕ) {S : ℝ} {z : ℂ} (hz : ‖z‖ ≤ S) :
    n.factorial * ‖hurwitz n z‖ ≤ 2 * Real.exp (π * S) * Real.exp (2 * π * S) ^ n := by
  set ρ : ℝ := (2 * n + 1) * π with hρ
  have hρ0 : 0 < ρ := radius_pos n
  have h1 : ‖hurwitz n z‖ ≤ ρ * (1 / ρ ^ (n + 1) * (Real.exp (ρ * S) / (1 / 2))) := by
    unfold hurwitz
    rw [← smul_eq_mul]
    apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ0.le
    intro w hw
    have hw' : ‖w‖ = ρ := by simpa using hw
    rw [norm_smul, norm_div, norm_div, norm_pow, sub_zero, hw', norm_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine div_le_div₀ (by positivity) ?_ (by norm_num) (half_le_norm_exp_sub_one n hw')
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, hw']
    exact mul_le_mul_of_nonneg_left hz hρ0.le
  have h2 : (n.factorial : ℝ) ≤ ρ ^ n := by
    have a : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    refine a.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) ?_ n)
    have := Real.pi_gt_three
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h3 : Real.exp (ρ * S) = Real.exp (π * S) * Real.exp (2 * π * S) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hρ]; congr 1; ring
  calc n.factorial * ‖hurwitz n z‖
      ≤ ρ ^ n * (ρ * (1 / ρ ^ (n + 1) * (Real.exp (ρ * S) / (1 / 2)))) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = _ := by rw [h3, pow_succ]; field_simp
end GlobalTheory.RealPeriodCocycle
