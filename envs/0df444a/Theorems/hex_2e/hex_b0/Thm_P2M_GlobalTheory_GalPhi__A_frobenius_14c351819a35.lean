-- Prove2me | Theorems.hex_2e.hex_b0.Thm_P2M_GlobalTheory_GalPhi__A_frobenius_14c351819a35
-- name    : P2M_GlobalTheory_GalPhi__A_frobenius_14c351819a35
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:52:51.574353+00:00
-- url     : https://prove2.me/theorems/2eb025b9-775a-5230-a115-d9ba91f73e97
-- title:
--   P2 M Global Theory Gal Phi  A frobenius 14c351819a35: P2 M Global Theory Gal Phi  A frobenius 14c351819a35
-- statement:
--   The P2 M Global Theory Gal Phi  A frobenius 14c351819a35 construction uses the P2 M Global Theory Gal Phi  A frobenius 14c351819a35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusGaloisRelationFrameAinf.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusGaloisRelationFrameAinf.lean#L15-L20

import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_d8.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusGaloisRelationFrameAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.GalPhi
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_GalPhi__A_frobenius_14c351819a35 (g : GQ l) (x : Ainf l) :
    Per.σA g (WittVector.frobenius x) = WittVector.frobenius (Per.σA g x) := by sorry

alias «GlobalTheory».«GalPhi».«σA_frobenius» := P2M_GlobalTheory_GalPhi__A_frobenius_14c351819a35
