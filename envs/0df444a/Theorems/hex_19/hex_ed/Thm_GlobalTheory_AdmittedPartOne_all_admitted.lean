-- Prove2me | Theorems.hex_19.hex_ed.Thm_GlobalTheory_AdmittedPartOne_all_admitted
-- name    : GlobalTheory.AdmittedPartOne.all_admitted
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T08:13:21.079488+00:00
-- url     : https://prove2.me/theorems/19edba21-01b2-52da-ba14-01f9a5a3931a
-- title:
--   Admitted Part One: all admitted
-- statement:
--   The Admitted Part One construction uses the all admitted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLiftingTheoremAHypothesesAdmitted.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLiftingTheoremAHypothesesAdmitted.lean#L21-L31

import Mathlib
import Definitions.hex_02.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfLiftingTheory
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_b6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictAdm
import Definitions.hex_e1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineRestrictFiniteExtensionJumpsStatement
import Definitions.hex_72.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ElementDenominatorAdm7Statement
import Definitions.hex_85.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBounds
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftingTheoremWachModuleLemmaHypothesesAdmittedStatement
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1fStatement
import Definitions.hex_3e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConstantsFromAdmittedLocalGaloisStatementsStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleLocalConclusionsUsedFormsStatement
import Definitions.hex_fe.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisRest
import Definitions.hex_91.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremAHypothesesAdmitted
import Theorems.hex_ec.hex_c4.Thm_GlobalTheory_LiftAdmitted_all_admitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.AdmittedPartOne

theorem GlobalTheory.AdmittedPartOne.all_admitted : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
      ElementDenominator.Adm1 D HW F Cm 23 32 32 := by sorry
