-- Prove2me | Theorems.hex_47.hex_9b.Thm_Formalism_MainNotions_TestSideWords_memCondition_of_theoremII
-- name    : Formalism.MainNotions.TestSideWords.memCondition_of_theoremII
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:26:38.115497+00:00
-- url     : https://prove2.me/theorems/479beb3d-89e1-5df2-a3fe-4db488eb03b9
-- title:
--   Test Side Words: mem Condition of theorem II
-- statement:
--   The Test Side Words construction uses the mem Condition of theorem II property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/MemRed.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/MemRed.lean#L72-L78

import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting

theorem Formalism.MainNotions.TestSideWords.memCondition_of_theoremII (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h5 : Lemma5aTheoremII D CLa Ck Crk Cdeg)
    (hW : RestWord D CLa Ck Crk Cdeg) : RestMEM D CLa Ck Crk Cdeg := by sorry
