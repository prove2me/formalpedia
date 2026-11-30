-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.continuous_cpt_cay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:07.146961+00:00
-- url     : https://prove2.me/submissions/d814560a-a751-4fd8-b8ab-4be41309f3e1

import Definitions.hex_60.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensStepOf
import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
import Theorems.hex_ec.hex_d6.Thm_PI_UnitaryGroupMassFormula_HwConjInf_det_one_add_ne_zero
import Theorems.hex_77.hex_fc.Thm_PI_UnitaryGroupMassFormula_HwConjInf_cay_eq
import Theorems.hex_b4.hex_e0.Thm_PI_UnitaryGroupMassFormula_HwConjInf_skewOf_skew

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution :
    Continuous (fun z : Fin n → Fin n → InfinitePlace L → ℂ => cpt (fun w => cay (skewOf z w))) := by
  have hs : ∀ w : InfinitePlace L,
      Continuous fun z : Fin n → Fin n → InfinitePlace L → ℂ => skewOf z w := by
    intro w
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [skewOf, Matrix.sub_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
    have hc : ∀ a b : Fin n, Continuous fun z : Fin n → Fin n → InfinitePlace L → ℂ => z a b w :=
      fun a b => (continuous_apply w).comp ((continuous_apply b).comp (continuous_apply a))
    first
      | exact (hc i j).sub (hc j i).star
      | fun_prop
  have hA : ∀ (w : InfinitePlace L) (i j : Fin n),
      Continuous fun z : Fin n → Fin n → InfinitePlace L → ℂ => cay (skewOf z w) i j := by
    intro w i j
    have e : (fun z : Fin n → Fin n → InfinitePlace L → ℂ => cay (skewOf z w) i j) = fun z =>
        ((1 + skewOf z w).det)⁻¹ * ((1 - skewOf z w) * (1 + skewOf z w).adjugate) i j := by
      funext z
      rw [cay_eq, Matrix.smul_apply, smul_eq_mul]
    rw [e]
    have hd : Continuous fun z : Fin n → Fin n → InfinitePlace L → ℂ => (1 + skewOf z w).det :=
      (continuous_const.add (hs w)).matrix_det
    refine (hd.inv₀ fun z => det_one_add_ne_zero (skewOf_skew z w)).mul ?_
    exact (((continuous_const.sub (hs w)).matrix_mul
      (continuous_const.add (hs w)).matrix_adjugate)).matrix_elem i j
  refine continuous_pi fun p => ?_
  simp only [cpt]
  split_ifs
  · exact hA _ _ _
  · exact (hA _ _ _).star
end PI.UnitaryGroupMassFormula.HwConjInf
