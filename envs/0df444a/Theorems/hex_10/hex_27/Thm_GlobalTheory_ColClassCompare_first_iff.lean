-- Prove2me | Theorems.hex_10.hex_27.Thm_GlobalTheory_ColClassCompare_first_iff
-- name    : GlobalTheory.ColClassCompare.first_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:23.889435+00:00
-- url     : https://prove2.me/theorems/102783ab-dcd4-53cc-83be-df87c0787a0f
-- title:
--   Col Class Compare: first iff
-- statement:
--   The Col Class Compare construction uses the first iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelPrimeSplitsCompletelyInCmField.lean#L198-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelPrimeSplitsCompletelyInCmField.lean#L198-L204

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SplitColumnClasses
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColClassCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses

theorem GlobalTheory.ColClassCompare.first_iff (D : D7) (L : LevelData D) :
    ClassNumberFormula₂ D L ↔ ∀ u : D.what₂.Word, (∃ i : Fin 2, 2 * D.R.f * D.R.k + 1 < D.host.g i) →
      (∀ i : Fin 2, SplitsCompletely D.host.E (D.host.g i)) →
      SplitsCompletely D.host.E (D.mem u).A.T → ClassCount D L u := by sorry
