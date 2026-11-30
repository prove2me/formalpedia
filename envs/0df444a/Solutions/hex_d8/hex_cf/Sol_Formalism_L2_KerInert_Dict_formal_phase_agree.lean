-- Prove2me | solution 1 for Formalism.L2.KerInert.Dict.formal_phase_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:44:57.739623+00:00
-- url     : https://prove2.me/submissions/6b4167f2-9b07-45d9-b9bb-8576664bc78f

import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_6d.hex_77.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementW
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_28.hex_74.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_CyclicPowerClassOfExpEquiv
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_0d.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ConstantCoeffSeriesAtVariable
import Definitions.hex_a7.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsSubstitution
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_10.hex_d8.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_OneAddMulDerivLogSubst
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Theorems.hex_23.hex_cf.Thm_Formalism_L2_KerInert_Dict_ePhi1_eq
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_63.hex_63.Thm_Formalism_L2_Th1_B_constantCoeff_fExp
import Theorems.hex_95.hex_52.Thm_Formalism_L2_Th1_B_curveSigma
import Theorems.hex_81.hex_44.Thm_Formalism_L2_Th1_B_fLog_fExp
import Theorems.hex_83.hex_84.Thm_PI_FglShared_logS_eq_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Dict
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric NumberField
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Dict
theorem _root_.solution : PhAgree := by
  intro p _ g s2 hOk hR
  have he := ePhi1_eq g s2 hOk hR
  have h0 := (Formalism.L2.Th1.B.curveSigma ℂ_[p] g.W s2).1
  have hn : MvPowerSeries.constantCoeff (-(Formalism.L2.Th1.B.phW g.W s2) : MvPowerSeries Unit ℂ_[p]) = 0 := by
    rw [map_neg, neg_eq_zero]
    exact h0
  have h1 := Formalism.L2.Th1.B.constantCoeff_fExp hn
  show -logMv (ePhi1 g.lam g.abelian₂ g.C g.wq) = _
  rw [he, show logMv (Formalism.L2.Th1.B.fExp (-(Formalism.L2.Th1.B.phW g.W s2))) =
      PI.FglShared.logS (Formalism.L2.Th1.B.fExp (-(Formalism.L2.Th1.B.phW g.W s2))) from rfl,
    PI.FglShared.logS_eq_subst h1]
  change -(Formalism.L2.Th1.B.fLog (Formalism.L2.Th1.B.fExp (-(Formalism.L2.Th1.B.phW g.W s2)))) = _
  rw [Formalism.L2.Th1.B.fLog_fExp hn, neg_neg]
end Formalism.L2.KerInert.Dict
