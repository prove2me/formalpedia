-- Prove2me | Theorems.hex_2f.hex_c2.Thm_Formalism_MainNotions_TestSideWords_nsStep_of
-- name    : Formalism.MainNotions.TestSideWords.nsStep_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:58:35.163959+00:00
-- url     : https://prove2.me/theorems/2fc28bd2-2501-56aa-ad85-8ef9d7d4c161
-- title:
--   Test Side Words: ns Step of
-- statement:
--   The Test Side Words construction uses the ns Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Proposition5Gram.lean#L89-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Proposition5Gram.lean#L89-L98

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_a8.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Proposition5Gram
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

theorem Formalism.MainNotions.TestSideWords.nsStep_of (C CD CLa CH CE C6 C18 : ℝ) (hM : MemStep C CLa) (hP : Proposition5At C CD CLa CH CE C6 C18) :
    NSStep C CD CLa CH CE C6 C18 := by sorry
