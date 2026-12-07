-- Prove2me | Theorems.hex_22.hex_23.Thm_P2M_GlobalTheory_BKLim_DRLim__A_frob_55a362c071e8
-- name    : P2M_GlobalTheory_BKLim_DRLim__A_frob_55a362c071e8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:09:42.885028+00:00
-- url     : https://prove2.me/theorems/22239475-edbc-53a1-9cb7-0d796ed4099e
-- title:
--   P2 M Global Theory BKLim DRLim  A frob 55a362c071e8: P2 M Global Theory BKLim DRLim  A frob 55a362c071e8
-- statement:
--   The P2 M Global Theory BKLim DRLim  A frob 55a362c071e8 construction uses the P2 M Global Theory BKLim DRLim  A frob 55a362c071e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDROfLinks.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDROfLinks.lean#L58-L60

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_8c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBetaBoundedDenominatorsStatement
import Definitions.hex_78.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinQuotientEisensteinCompactnessStatement
import Definitions.hex_1f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvLiftStatement
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinImagePowIdealAinfPropertiesStatement
import Definitions.hex_26.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeFrameCocyclesLinkedStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDROfLinks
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
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.DRLim
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}

theorem P2M_GlobalTheory_BKLim_DRLim__A_frob_55a362c071e8 (g : GQ l) (x : Ainf l) :
    Per.σA g (WittVector.frobenius x) = WittVector.frobenius (Per.σA g x) := by sorry

alias «GlobalTheory».«BKLim».«DRLim».«σA_frob» := P2M_GlobalTheory_BKLim_DRLim__A_frob_55a362c071e8
