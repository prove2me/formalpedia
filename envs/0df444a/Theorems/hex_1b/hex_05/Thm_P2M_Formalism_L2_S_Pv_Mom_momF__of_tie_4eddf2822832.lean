-- Prove2me | Theorems.hex_1b.hex_05.Thm_P2M_Formalism_L2_S_Pv_Mom_momF__of_tie_4eddf2822832
-- name    : P2M_Formalism_L2_S_Pv_Mom_momF__of_tie_4eddf2822832
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:13.577104+00:00
-- url     : https://prove2.me/theorems/1b0580e6-8709-5291-83cb-46ff24d52cdd
-- title:
--   P2 M Formalism L2 S Pv Mom mom F  of tie 4eddf2822832: P2 M Formalism L2 S Pv Mom mom F  of tie 4eddf2822832
-- statement:
--   The P2 M Formalism L2 S Pv Mom mom F  of tie 4eddf2822832 construction uses the P2 M Formalism L2 S Pv Mom mom F  of tie 4eddf2822832 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchur.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchur.lean#L184-L187

import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_5b.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_BesselNVGClosed
import Definitions.hex_9b.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomNorm
import Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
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
variable [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG]

theorem P2M_Formalism_L2_S_Pv_Mom_momF__of_tie_4eddf2822832 (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) (hAt : Formalism.FourierDecayAlt.ThreeDimData.AtFormAdmOne) (hM1 : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne)
    {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ) (hT : ParamTieF Fm Cg cb Cu cT CT C0) :
    Formalism.MainNotions.S.Pv.Mom.MomF' Fm Cg cb Cu cT CT C0 := by sorry

alias «Formalism».«L2».«S».«Pv».«Mom».«momF'_of_tie» := P2M_Formalism_L2_S_Pv_Mom_momF__of_tie_4eddf2822832
