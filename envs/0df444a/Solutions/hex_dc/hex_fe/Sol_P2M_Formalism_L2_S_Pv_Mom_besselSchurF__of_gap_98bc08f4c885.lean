-- Prove2me | solution 1 for P2M_Formalism_L2_S_Pv_Mom_besselSchurF__of_gap_98bc08f4c885
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:11:54.298165+00:00
-- url     : https://prove2.me/submissions/9555483e-4347-42ec-b4c3-0468755c3c33

import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Theorems.hex_43.hex_26.Thm_P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_gap_87ca5f678d94
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.Mom
theorem _root_.solution (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) (hAt : Formalism.FourierDecayAlt.ThreeDimData.AtFormAdmOne)
    (hBP : Formalism.L2.SG.BesselSplit.BesselBranching) (hPC : Formalism.L2.SG.BesselSplit.PeriodCont)
    (hSI : Formalism.L2.SG.BesselSplit.SmoothIrred)
    {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ) (hT : ParamTieGF Fm Cg cb Cu cT CT C0) :
    Formalism.MainNotions.S.Pv.Mom.BesselSchurF' Fm Cg cb Cu cT CT C0 :=
  fun Cn => Formalism.MainNotions.S.OwnEv.mono
    (fun C' Cl x i h => besselSchur'_of_gap hI hAt hBP hPC hSI _ _ _ _ _ _ _ _ _ _ Cn h) (hT Cn)
end Formalism.L2.S.Pv.Mom
