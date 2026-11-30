-- Prove2me | solution 1 for GlobalTheory.LogJacobian.jac_lg_mul_jacEntry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:10:25.846323+00:00
-- url     : https://prove2.me/submissions/adde2340-5187-4330-839e-34fbd6369fc1

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLog
import Theorems.hex_3d.hex_45.Thm_GlobalTheory_LogJacobian_hasSubst_substSecondBlockZero
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_LogJacobian_subst_substSecondBlockZero_secondBlock
import Theorems.hex_18.hex_3a.Thm_GlobalTheory_LogJacobian_formalGroupLaw_subst_secondBlock_zero
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_52.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_subst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply



set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.LogJacobian
noncomputable section
variable {C : Type} [Field C] [CharZero C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.LogJacobian
theorem _root_.solution (G : LogFGL v d) (a k : Fin d) :
    ∑ l, pderiv C l (G.lg a) * jacEntry G k l = if a = k then 1 else 0 := by
  classical
  have h := congrArg (pderiv C (Sum.inr k)) (G.lg_F a)
  rw [ReciprocityTheory.ChartRestriction.G.TB.LogPf.pderiv_subst G.F_const, map_add,
    ReciprocityTheory.ChartRestriction.G.TB.LogPf.pderiv_subst (fun b => constantCoeff_X _),
    ReciprocityTheory.ChartRestriction.G.TB.LogPf.pderiv_subst (fun b => constantCoeff_X _)] at h
  simp only [pderiv_X, Pi.single_apply, reduceCtorEq, if_false, mul_zero, Finset.sum_const_zero,
    zero_add, Sum.inr.injEq, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  have h2 := congrArg (subst (substSecondBlockZero (C := C) d)) h
  rw [subst_substSecondBlockZero_secondBlock G, ← coe_substAlgHom (hasSubst_substSecondBlockZero d), map_sum] at h2
  simp only [map_mul, coe_substAlgHom] at h2
  simp only [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero G.F_const) (hasSubst_substSecondBlockZero d), formalGroupLaw_subst_secondBlock_zero,
    subst_self, id] at h2
  have hc : constantCoeff (pderiv C k (G.lg a)) = if a = k then 1 else 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, G.lg_lin]; simp
  simp only [jacEntry]
  rw [h2, hc]
  split_ifs <;> simp
end GlobalTheory.LogJacobian
