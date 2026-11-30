-- Prove2me | Theorems.hex_0f.hex_75.Thm_GlobalTheory_JumpSets_jumpLemma_a_of_admissible
-- name    : GlobalTheory.JumpSets.jumpLemma_a_of_admissible
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:14:36.138327+00:00
-- url     : https://prove2.me/theorems/0f755440-6e09-5710-a8f4-8a3e299e38e1
-- title:
--   Jump Sets: jump Lemma a of admissible
-- statement:
--   The Jump Sets construction uses the jump Lemma a of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L1106-L1173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L1106-L1173

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Classical
variable {D : D7}

theorem GlobalTheory.JumpSets.jumpLemma_a_of_admissible {L : SizeData₂ D} (hP : AdmPar L) (hG2 : DeRhamFamilyAway D) (hCr : CrysIffWD D.nd D.naut)
    (hG2g : DeRhamFamilyTypePrimes D) (hDi : AdmDict D) (hRd : AdmRead D) : ConclusionJa D := by sorry
