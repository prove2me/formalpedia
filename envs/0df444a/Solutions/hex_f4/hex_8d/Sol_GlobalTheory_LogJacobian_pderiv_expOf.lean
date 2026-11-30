-- Prove2me | solution 1 for GlobalTheory.LogJacobian.pderiv_expOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:22:55.231592+00:00
-- url     : https://prove2.me/submissions/d576aab4-5afd-44bc-b32b-e506fd133d4c

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLog
import Theorems.hex_d7.hex_cf.Thm_GlobalTheory_LogJacobian_jac_lg_mul_jacEntry
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_T_formalGroupExp_twoSided_inverse_unique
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
theorem _root_.solution (G : LogFGL v d) (l k : Fin d) :
    pderiv C k (expOf G l) = subst (expOf G) (jacEntry G k l) := by
  classical
  obtain ⟨⟨hE0, hlgE⟩, -, -⟩ := GlobalTheory.T.formalGroupExp_twoSided_inverse_unique C v d G
  have hE : HasSubst (expOf G) := hasSubst_of_constantCoeff_zero hE0
  let J : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d) C) :=
    Matrix.of fun a l => subst (expOf G) (pderiv C l (G.lg a))
  let M : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d) C) :=
    Matrix.of fun l k => pderiv C k (expOf G l)
  let N : Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d) C) :=
    Matrix.of fun l k => subst (expOf G) (jacEntry G k l)
  have hJM : J * M = 1 := by
    ext a k
    have h := congrArg (pderiv C k) (hlgE a)
    rw [ReciprocityTheory.ChartRestriction.G.TB.LogPf.pderiv_subst hE0, pderiv_X, Pi.single_apply] at h
    simp only [J, M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, h]
  have hJN : J * N = 1 := by
    refine Matrix.ext fun a k => ?_
    have h := congrArg (subst (expOf G)) (jac_lg_mul_jacEntry G a k)
    rw [← coe_substAlgHom hE, map_sum] at h
    simp only [map_mul, coe_substAlgHom] at h
    simp only [J, N, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, h]
    split_ifs
    · rw [← substAlgHom_apply hE, map_one]
    · rw [← substAlgHom_apply hE, map_zero]
  have hNJ : N * J = 1 := mul_eq_one_comm.mp hJN
  have hMN : M = N := by
    calc M = (N * J) * M := by rw [hNJ, Matrix.one_mul]
      _ = N * (J * M) := Matrix.mul_assoc _ _ _
      _ = N := by rw [hJM, Matrix.mul_one]
  exact congrFun (congrFun hMN l) k
end GlobalTheory.LogJacobian
