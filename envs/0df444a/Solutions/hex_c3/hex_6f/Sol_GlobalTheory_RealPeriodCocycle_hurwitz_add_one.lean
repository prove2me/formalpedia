-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.hurwitz_add_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:13.475118+00:00
-- url     : https://prove2.me/submissions/05e5bbd6-00c9-4e58-bb2b-88070e54edda

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_54.hex_61.Thm_GlobalTheory_RealPeriodCocycle_radius_pos
import Theorems.hex_89.hex_bf.Thm_GlobalTheory_RealPeriodCocycle_exp_sub_one_ne
import Theorems.hex_96.hex_12.Thm_GlobalTheory_RealPeriodCocycle_circleIntegrable_kernel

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
theorem _root_.solution (n : ℕ) (z : ℂ) :
    hurwitz n (z + 1) = hurwitz n z + (n.factorial : ℂ)⁻¹ * z ^ n := by
  have h1 := (show DifferentiableOn ℂ (fun w : ℂ => Complex.exp (w * z))
    (Metric.closedBall 0 ((2 * n + 1) * π)) by
      fun_prop).circleIntegral_one_div_sub_center_pow_smul (radius_pos n) n
  have h2 : iteratedDeriv n (fun w : ℂ => Complex.exp (w * z)) 0 = z ^ n := by
    have := congrFun (iteratedDeriv_cexp_const_mul n z) 0
    simp only [mul_comm z] at this
    simpa using this
  rw [h2] at h1
  have h3 := circleIntegral.integral_sub (circleIntegrable_kernel n (z + 1))
    (circleIntegrable_kernel n z)
  have h4 : (∮ w in C(0, (2 * n + 1) * π),
      ((1 / (w - 0) ^ (n + 1)) • (Complex.exp (w * (z + 1)) / (Complex.exp w - 1)) -
      (1 / (w - 0) ^ (n + 1)) • (Complex.exp (w * z) / (Complex.exp w - 1)))) =
      ∮ w in C(0, (2 * n + 1) * π), (1 / (w - 0) ^ (n + 1)) • Complex.exp (w * z) := by
    apply circleIntegral.integral_congr (radius_pos n).le
    intro w hw
    have := exp_sub_one_ne n hw
    simp only [smul_eq_mul, mul_add, mul_one, Complex.exp_add]
    field_simp
  rw [h4, h1] at h3
  unfold hurwitz
  rw [← sub_eq_iff_eq_add', ← mul_sub, ← h3, smul_eq_mul]
  have : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp
end GlobalTheory.RealPeriodCocycle
