-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.ptOfList_join_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:47:57.83598+00:00
-- url     : https://prove2.me/submissions/8045019c-e9f0-4d4d-a2c7-c6f1d72b093d

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Theorems.hex_a5.hex_0a.Thm_Formalism_L2_SG_Pf_LMK_signPt_join
import Theorems.hex_c4.hex_c7.Thm_Formalism_L2_SG_Pf_LMK_isPtL_append
import Theorems.hex_2b.hex_c8.Thm_Formalism_L2_SG_Pf_LMK_ptOfList_of
import Theorems.hex_07.hex_15.Thm_Formalism_L2_SG_Pf_LMK_ptOfList_none
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_44.hex_29.Thm_Formalism_L2_SG_DataInst_sign_list_fst
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution {m s : ℕ} {h : TB.Pt D.host.E} (hl : TB.level h = m)
    (hw : ptOfList m h = none) (t : D.host.E) : ptOfList (m + s) (TB.join h s t) = none := by
  apply ptOfList_none
  intro hP
  have hfst : ((signPt D.R.rS h).map Prod.fst).sum = m := by
    unfold signPt; rw [sign_list_fst]; exact hl
  have e1 : D.R.rS + 1 - (1 + TB.level h + s - 1) = D.R.rS + 1 - (m + s) := by rw [hl]; congr 1; omega
  rw [signPt_join, e1] at hP
  obtain ⟨w, hw', -⟩ := ptOfList_of ((isPtL_append _ s _ m hfst).1 hP).1
  rw [hw] at hw'
  cases hw'
end Formalism.L2.SG.Pf.LMK
