-- Prove2me | Theorems.hex_11.hex_f2.Thm_GlobalTheory_TheoremCAdm_admissible_ranks_of_CMDatum
-- name    : GlobalTheory.TheoremCAdm.admissible_ranks_of_CMDatum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:54:27.989324+00:00
-- url     : https://prove2.me/theorems/11f24810-2e84-53bd-9402-127e57e0263b
-- title:
--   Theorem CAdm: admissible ranks of CMDatum
-- statement:
--   The Theorem CAdm construction uses the admissible ranks of CMDatum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLiftingTheoremCHypothesesAdmitted.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLiftingTheoremCHypothesesAdmitted.lean#L22-L37

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrClassFieldOfNorms
import Definitions.hex_ed.hex_3b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_HerrDescriptionH1OfHerr
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrPartAEveryRecord
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrExtensionClassFormula
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineDcrisStatement
import Definitions.hex_24.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoDimFormulaAllLocalSituationsStatement
import Definitions.hex_2a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGeneratorsAllStatement
import Definitions.hex_03.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoCrystallineExtensionCriterionStatement
import Definitions.hex_67.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fGenerationUnramifiedStatement
import Definitions.hex_3b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHoldStatement
import Definitions.hex_ae.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaSubOneDivUniformiserAtLetterOfConclusionsStatement
import Definitions.hex_3e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConstantsFromAdmittedLocalGaloisStatementsStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleLocalConclusionsUsedFormsStatement
import Definitions.hex_49.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremCHypothesesAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.TheoremCAdm

theorem GlobalTheory.TheoremCAdm.admissible_ranks_of_CMDatum : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
      RamifiedCoefficientChains.admitted D HW F Cm 10 23 32 32 := by sorry
