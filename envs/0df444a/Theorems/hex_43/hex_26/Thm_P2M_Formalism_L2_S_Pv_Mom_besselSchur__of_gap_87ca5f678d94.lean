-- Prove2me | Theorems.hex_43.hex_26.Thm_P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_gap_87ca5f678d94
-- name    : P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_gap_87ca5f678d94
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:53.703158+00:00
-- url     : https://prove2.me/theorems/43269073-b1e0-5a0e-894a-167196b994d4
-- title:
--   P2 M Formalism L2 S Pv Mom bessel Schur  of gap 87ca5f678d94: P2 M Formalism L2 S Pv Mom bessel Schur  of gap 87ca5f678d94
-- statement:
--   The P2 M Formalism L2 S Pv Mom bessel Schur  of gap 87ca5f678d94 construction uses the P2 M Formalism L2 S Pv Mom bessel Schur  of gap 87ca5f678d94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchurG.lean#L29-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchurG.lean#L29-L179

import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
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

theorem P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_gap_87ca5f678d94 (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) (hAt : Formalism.FourierDecayAlt.ThreeDimData.AtFormAdmOne)
    (hBP : Formalism.L2.SG.BesselSplit.BesselBranching) (hPC : Formalism.L2.SG.BesselSplit.PeriodCont) (hSI : Formalism.L2.SG.BesselSplit.SmoothIrred)
    (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ)
    (hT : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → ParamTieG D Cn) :
    Formalism.MainNotions.S.Pv.Mom.BesselSchur' D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by sorry

alias «Formalism».«L2».«S».«Pv».«Mom».«besselSchur'_of_gap» := P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_gap_87ca5f678d94
