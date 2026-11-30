-- Prove2me | Theorems.hex_06.hex_a5.Thm_GlobalTheory_JumpSets_jd_cl_low
-- name    : GlobalTheory.JumpSets.jd_cl_low
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:48:28.664057+00:00
-- url     : https://prove2.me/theorems/06a564f1-db80-54ff-907c-e37fe81a1d62
-- title:
--   Jump Sets: jd cl low
-- statement:
--   The Jump Sets construction uses the jd cl low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L834-L838
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L834-L838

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
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
variable {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau}

theorem GlobalTheory.JumpSets.jd_cl_low (F : JFacts L j ρ) (a : Fin (D.R.k - 1)) (a' : Fin D.R.m) :
    sz D j ρ - (D.hc ρ).b a' + c0 D < sz D j ρ + (D.hc ρ).v a + c0 D := by sorry
