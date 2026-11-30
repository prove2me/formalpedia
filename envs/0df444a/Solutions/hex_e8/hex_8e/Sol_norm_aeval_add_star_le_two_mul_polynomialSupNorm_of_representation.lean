-- Prove2me | solution 1 for norm_aeval_add_star_le_two_mul_polynomialSupNorm_of_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:38:41.248306+00:00
-- url     : https://prove2.me/submissions/7f9545b9-5ff3-409d-ab2e-f140c5652cde

import Definitions.hex_b2.hex_68.Def_Operator_Crouzeix_CircleKernel
import Definitions.hex_1b.hex_7e.Def_Operator_Crouzeix_DoubleLayer
import Definitions.hex_8f.hex_f5.Def_Operator_Crouzeix_DoubleLayerIntegral
import Definitions.hex_77.hex_98.Def_Operator_Crouzeix_SymmetrizedBound
import Definitions.hex_0d.hex_d6.Def_Operator_Crouzeix_VonNeumann
import Definitions.hex_f3.hex_5e.Def_Operator_Crouzeix_CircleCauchy
import Definitions.hex_bd.hex_0b.Def_Operator_NumericalRange_Bounded
import Definitions.hex_ed.hex_f2.Def_Operator_Crouzeix_SymmetrizedAuxiliary
import Definitions.hex_03.hex_b8.Def_Operator_Crouzeix_CircleProduct
import Definitions.hex_75.hex_74.Def_Operator_Crouzeix_Palencia
import Definitions.hex_8b.hex_e8.Def_Operator_Crouzeix_CircleAuxiliary
import Definitions.hex_c6.hex_81.Def_Operator_Crouzeix_CircleSymmetrized
import Theorems.hex_82.hex_29.Thm_norm_eval_circleMap_le_polynomialSupNorm_closedBall
import Theorems.hex_d8.hex_d0.Thm_intervalIntegrable_deriv_circleMap_smul_resolvent
import Theorems.hex_ce.hex_2a.Thm_intervalIntegrable_circleKernel_add_adjoint
import Theorems.hex_72.hex_3f.Thm_intervalIntegrable_eval_smul_circleKernel_add_adjoint
import Theorems.hex_0c.hex_f5.Thm_intervalIntegral_resolvent_doubleLayer_eq_four_pi_smul_one_of_cauchy
import Theorems.hex_72.hex_c2.Thm_isPositive_add_adjoint_smul_resolvent_circleMap
import Theorems.hex_eb.hex_bd.Thm_norm_add_star_le_two_mul_of_doubleLayer_representation
import Theorems.hex_a4.hex_12.Thm_polynomialSupNorm_nonneg
import Theorems.hex_9f.hex_1d.Thm_sphere_subset_resolventSet_of_closure_numericalRange_subset_ball


set_option autoImplicit false
open Complex Polynomial spectrum
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution (A : E →L[ℂ] E)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (hW : closure (numericalRange A) ⊆ Metric.ball c R)
    (p : ℂ[X]) (G : E →L[ℂ] E)
    (hrep : aeval A p + star G = (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
      p.eval (circleMap c R t) •
        ((-I * deriv (circleMap c R) t) • resolvent A (circleMap c R t) +
          ContinuousLinearMap.adjoint
            ((-I * deriv (circleMap c R) t) • resolvent A (circleMap c R t))))
    (hCauchy : (∫ t in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap c R) t • resolvent A (circleMap c R t)) =
        (2 * (Real.pi : ℂ) * I) • (1 : E →L[ℂ] E)) :
    ‖aeval A p + star G‖ ≤ 2 * polynomialSupNorm p (Metric.closedBall c R) := by
  have hρ : Metric.sphere c R ⊆ resolventSet ℂ A :=
    sphere_subset_resolventSet_of_closure_numericalRange_subset_ball A hW
  have hW' : numericalRange A ⊆ Metric.closedBall c R :=
    subset_closure.trans (hW.trans Metric.ball_subset_closedBall)
  refine norm_add_star_le_two_mul_of_doubleLayer_representation (aeval A p) G hrep
    (intervalIntegrable_circleKernel_add_adjoint A hρ hR)
    (intervalIntegrable_eval_smul_circleKernel_add_adjoint A hρ hR p)
    (fun t _ => (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
      (isPositive_add_adjoint_smul_resolvent_circleMap A hW' t))
    (intervalIntegral_resolvent_doubleLayer_eq_four_pi_smul_one_of_cauchy A (circleMap c R)
      (intervalIntegrable_deriv_circleMap_smul_resolvent A hρ hR) hCauchy)
    (polynomialSupNorm_nonneg p _)
    (fun t _ => norm_eval_circleMap_le_polynomialSupNorm_closedBall p c hR t)
