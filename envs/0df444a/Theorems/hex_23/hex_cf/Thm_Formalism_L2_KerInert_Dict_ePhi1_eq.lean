-- Prove2me | Theorems.hex_23.hex_cf.Thm_Formalism_L2_KerInert_Dict_ePhi1_eq
-- name    : Formalism.L2.KerInert.Dict.ePhi1_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:27.515133+00:00
-- url     : https://prove2.me/theorems/23cf116f-421b-556e-8cc4-f8811a0d3c84
-- title:
--   Dict: e Phi1 eq
-- statement:
--   The Dict construction uses the e Phi1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FormalExponentialAgree.lean#L153-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FormalExponentialAgree.lean#L153-L174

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

theorem Formalism.L2.KerInert.Dict.ePhi1_eq (g : G1 p) (s2 : ℂ_[p]) (hOk : g.Ok)
    (hR : PowerSeries.rescale (((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) (sgSer g.lam g.abelian₂) =
      PowerSeries.C (((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * Formalism.L2.Th1.B.sgW g.W s2) :
    ePhi1 g.lam g.abelian₂ g.C g.wq = Formalism.L2.Th1.B.fExp (-(Formalism.L2.Th1.B.phW g.W s2)) := by sorry
