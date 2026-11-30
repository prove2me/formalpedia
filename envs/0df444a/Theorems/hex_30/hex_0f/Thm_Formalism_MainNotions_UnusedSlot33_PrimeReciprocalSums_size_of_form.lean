-- Prove2me | Theorems.hex_30.hex_0f.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_size_of_form
-- name    : Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.size_of_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:04:23.728986+00:00
-- url     : https://prove2.me/theorems/300f37bd-2ac3-5912-a8b7-9df1ba9d0910
-- title:
--   Prime Reciprocal Sums: size of form
-- statement:
--   The Prime Reciprocal Sums construction uses the size of form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/GenericFramesLetters.lean#L186-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/GenericFramesLetters.lean#L186-L195

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums

theorem Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.size_of_form (m q l : ℕ) (hm : 4 ≤ m) (hq : 1 ≤ q) (h : l = m * q + 1 ∨ l + 1 = m * q) :
    (3 / 4 : ℝ) * ((m : ℝ) * q) ≤ l ∧ (l : ℝ) ≤ 2 * ((m : ℝ) * q) := by sorry
