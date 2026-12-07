-- Prove2me | solution 1 for GlobalTheory.rowNGP_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:31:22.839623+00:00
-- url     : https://prove2.me/submissions/a4bca2ad-fb2f-4eeb-bef7-4b2e0440b860

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOnePairsBoundOfSplitFiniteRealRoStatement
import Definitions.hex_5d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowSplitFiniteArchimedeanPartsOfStepsStatement
import Definitions.hex_bb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRowLevelWithAnalyticFactsOfStepsStatement
import Definitions.hex_55.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowAnalyticFactsOfFourStepsStatement
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyStepOfFourGlobalLeavesStatement
import Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTupleNondegenerateGramStep
import Definitions.hex_3e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalNongenericBoundRecordFamily
import Definitions.hex_6f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOnePairsNonGenericRowBoundOfRemainingPremi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fb.hex_b6.Thm_Formalism_L2_SG_NGAnalytic_stepLocGenPinnedC_of_loc
import Theorems.hex_72.hex_a5.Thm_Formalism_L2_SG_NGAnalytic_stepVanishPinned_of_term
import Theorems.hex_aa.hex_ea.Thm_Formalism_L2_SG_NGAnalytic_tieOfCtx_of
import Theorems.hex_e0.hex_f8.Thm_Formalism_L2_SG_NGCut_sizes_of_hypotheses
import Theorems.hex_4a.hex_c8.Thm_Formalism_L2_SG_NGCut_stepClass_of_equiv
import Theorems.hex_f4.hex_8b.Thm_Formalism_L2_SG_NGCut_stepHeight_of_normOne
import Theorems.hex_7a.hex_cd.Thm_Formalism_L2_SG_NGLocModel_stepLocPinnedC_of_fam
import Theorems.hex_1b.hex_83.Thm_Formalism_L2_SG_NGVanish_stepTermVanish_of_form
import Theorems.hex_a6.hex_0b.Thm_GlobalTheory_RowNGClosed_closedSteps
import Theorems.hex_1c.hex_3d.Thm_GlobalTheory_T_existsRowLevelWithAnalyticFacts_of_steps
import Theorems.hex_68.hex_32.Thm_GlobalTheory_T_familyStep_of_four_globalLeaves
import Theorems.hex_f3.hex_11.Thm_GlobalTheory_T_nonGenericCorankOnePairsBound_of_splitFiniteRealRow
import Theorems.hex_c9.hex_80.Thm_GlobalTheory_T_rowAnalyticFacts_of_four_steps
import Theorems.hex_b9.hex_e0.Thm_GlobalTheory_T_rowSplitFiniteArchimedeanParts_of_steps
import Theorems.hex_7c.hex_29.Thm_GlobalTheory_local_nongeneric_bound_record_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic GlobalTheory.NGRow
namespace GlobalTheory
theorem _root_.solution (hCB : StepChoiceConstantsC) (hPin : StepPinExists) (hForm : Formalism.L2.SG.NGVanish.FormNGC)
    (hThmB : StepThmBPinnedP) (hG5 : Formalism.L2.SG.FamDefs.OrbitFamilyIdentityNonGeneric) (hW : Formalism.L2.SG.FamDefs.WeightsNG)
    (hG4 : Formalism.L2.SG.FamDefs.ProductStructureNonGeneric) (hEx : Formalism.L2.SG.FamDefs.ExistNG) : RowNGP := by
  obtain ⟨hS0, hNml, hPts, hN1, hX0⟩ := GlobalTheory.RowNGClosed.closedSteps
  have hFam : Formalism.L2.SG.NGLocModel.StepFamC := GlobalTheory.T.familyStep_of_four_globalLeaves hG5 hW hG4 hEx
  have hconds : ∀ D : Formalism.BasicNotions.D7, Formalism.MainNotions.NonGenericAndKTwoTheorems.Conclusion1 D 39 := fun D =>
    ((GlobalTheory.local_nongeneric_bound_record_family 39 le_rfl).2.1 D).1
  have hLoc : StepLocGenPinnedC :=
    stepLocGenPinnedC_of_loc (Formalism.L2.SG.NGLocModel.stepLocPinnedC_of_fam hconds hFam)
  have hVan : StepVanishPinned :=
    stepVanishPinned_of_term (Formalism.L2.SG.NGVanish.stepTermVanish_of_form hForm)
  have hAna : StepAnalyticP := GlobalTheory.T.rowAnalyticFacts_of_four_steps hPin hVan hLoc hThmB
  have hMassData : StepAnalyticConstantsP := GlobalTheory.T.existsRowLevelWithAnalyticFacts_of_steps (tieOfCtx_of hX0) hCB hAna
  exact GlobalTheory.T.nonGenericCorankOnePairsBound_of_splitFiniteRealRow (GlobalTheory.T.rowSplitFiniteArchimedeanParts_of_steps hMassData sizes_of_hypotheses (stepClass_of_equiv hS0) hNml hPts
    (stepHeight_of_normOne hN1))
end GlobalTheory
