-- Prove2me | Theorems.hex_22.hex_61.Thm_GlobalTheory_NLinkE_main_alt_alt
-- name    : GlobalTheory.NLinkE.main_alt_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:35:09.681201+00:00
-- url     : https://prove2.me/theorems/2261efe0-6199-578e-b4c2-67b582f64cc7
-- title:
--   NLink E: main alt alt
-- statement:
--   The NLink E construction uses the main alt alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AdmissibleParameterEventually.lean#L30-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AdmissibleParameterEventually.lean#L30-L57

import Definitions.hex_46.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceBoundLarge
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_c8.hex_26.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceFacts
import Definitions.hex_2e.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_JumpBoundOfFactsLargeFamilyStatement
import Definitions.hex_b3.hex_f9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsExtraBisStatement
import Definitions.hex_0f.hex_e2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsExtraTerStatement
import Definitions.hex_1b.hex_96.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsExtraMoreStatement
import Definitions.hex_96.hex_d9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsExtraFurtherStatement
import Definitions.hex_80.hex_ae.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsExtraExtraStatement
import Definitions.hex_12.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsExtraRestStatement
import Definitions.hex_11.hex_13.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AdmissibleParameterEventually
import Theorems.hex_98.hex_c0.Thm_GlobalTheory_AdmGThreeRest_main_alt_alt
import Theorems.hex_33.hex_a7.Thm_GlobalTheory_AdmGTwoLarge_main_alt_alt
import Theorems.hex_22.hex_68.Thm_GlobalTheory_AdmissibleSetting_main_alt_alt
import Theorems.hex_db.hex_e8.Thm_GlobalTheory_CrysFromGTwo_main_alt_alt
import Theorems.hex_82.hex_98.Thm_GlobalTheory_GTwoTheta_main_alt_alt
import Theorems.hex_a0.hex_55.Thm_GlobalTheory_QuadAtQ_main_alt_alt
import Theorems.hex_9d.hex_23.Thm_GlobalTheory_TheoremFiveAtS_main_alt_alt
import Theorems.hex_33.hex_3b.Thm_GlobalTheory_UnrNoChi_main_alt_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink GlobalTheory.Pass GlobalTheory.Cut

theorem GlobalTheory.NLinkE.main_alt_alt : Hypotheses₂ → ∀ {eps : ℝ} (Fm : FamP eps), ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), _root_.GlobalTheory.NFacts.NormChoiceFacts (Fm.D x i) (Fm.ex x hx i).nch → GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes.CongBound_at (Fm.D x i) (Fm.L x i) := by sorry
