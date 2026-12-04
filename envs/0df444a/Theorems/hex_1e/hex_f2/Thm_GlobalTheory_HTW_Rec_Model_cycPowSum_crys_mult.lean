-- Prove2me | Theorems.hex_1e.hex_f2.Thm_GlobalTheory_HTW_Rec_Model_cycPowSum_crys_mult
-- name    : GlobalTheory.HTW.Rec.Model.cycPowSum_crys_mult
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:54:58.597295+00:00
-- url     : https://prove2.me/theorems/1ef2d905-d72a-5b71-acdd-f987ad96c902
-- title:
--   Model: cyc Pow Sum crys mult
-- statement:
--   The Model construction uses the cyc Pow Sum crys mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNeZeroMemJumpTypeTwo.lean#L59-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNeZeroMemJumpTypeTwo.lean#L59-L83

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterOfLocalEmbedding
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardTargetJumpsEqRank
import Definitions.hex_d1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpIffMultNeZero
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAdd
import Definitions.hex_32.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZpowCrysDRJump
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_5e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNeZeroMemJumpTypeTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec GlobalTheory.HTW.Rec.Model
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N

theorem GlobalTheory.HTW.Rec.Model.cycPowSum_crys_mult {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI)
    (K LL : FinExt l) {n : ℕ} (a : Fin n → ℤ) :
    IsCrys (P.PD K) (matRep (cycPowSum P K LL a)) ∧ ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (u : ℤ),
      multV (P.PD K) (matRep (cycPowSum P K LL a)) τ u = ((List.ofFn a).count u : ℕ) := by sorry
