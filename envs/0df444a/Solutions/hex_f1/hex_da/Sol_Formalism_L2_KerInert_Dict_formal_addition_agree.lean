-- Prove2me | solution 1 for Formalism.L2.KerInert.Dict.formal_addition_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:42:08.723196+00:00
-- url     : https://prove2.me/submissions/0b852fc5-87f2-4a06-892b-a8690cfd684d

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
import Theorems.hex_b6.hex_d6.Thm_Formalism_L2_KerInert_Dict_formal_logarithm_agree
import Theorems.hex_97.hex_26.Thm_Formalism_L2_KerInert_Dict_formal_exponential_agree
import Theorems.hex_4d.hex_04.Thm_Formalism_L2_KerInert_Dict_intModel_of_ok
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f7.hex_51.Thm_Formalism_L2_Th1_A_bridgeLaw
import Theorems.hex_16.hex_0b.Thm_Formalism_L2_Th1_A_expSpec
import Theorems.hex_c4.hex_02.Thm_Formalism_L2_Th1_A_logSpec
import Theorems.hex_63.hex_62.Thm_Formalism_L2_Th1_B_Jets_law_subst
import Theorems.hex_c1.hex_a9.Thm_Formalism_L2_Th1_B_law_constantCoeff_subst2
import Theorems.hex_88.hex_65.Thm_Formalism_L2_Th1_B_law_subst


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
theorem _root_.solution : AddAgree := by
  intro p _ g hOk σ a b ha hb
  have hl : flog g.W g.wq = Formalism.L2.Th1.A.logSer g.W := formal_logarithm_agree p g.W g.wq hOk.2.1
  have he : g.ex = Formalism.L2.Th1.A.expSer g.W := formal_exponential_agree p g hOk
  have hL := (Formalism.L2.Th1.A.bridgeLaw ℂ_[p] g.W (intModel_of_ok hOk)).1
  have hF : MvPowerSeries.constantCoeff (Formalism.L2.Th1.A.fgl g.W) = 0 := hL.1
  have hc := Formalism.L2.Th1.B.law_constantCoeff_subst2 (Formalism.L2.Th1.A.fgl g.W) hF a b ha hb
  have hsum := Formalism.L2.Th1.B.law_subst hL a b ha hb
  obtain ⟨hl0, -, -, -⟩ := Formalism.L2.Th1.A.logSpec ℂ_[p] g.W
  obtain ⟨-, -, -, hEL, -⟩ := Formalism.L2.Th1.A.expSpec ℂ_[p] g.W
  show PowerSeries.subst (PowerSeries.subst a (flog g.W g.wq) + PowerSeries.subst b (flog g.W g.wq)) g.ex = _
  rw [hl, he, ← hsum, ← PowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hl0)
    (HasSubst.of_constantCoeff_zero hc), hEL, PowerSeries.subst_X (HasSubst.of_constantCoeff_zero hc)]
end Formalism.L2.KerInert.Dict
