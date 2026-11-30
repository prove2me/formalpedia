-- Prove2me | Theorems.hex_20.hex_10.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_square_term_le
-- name    : Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.square_term_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:50:07.608023+00:00
-- url     : https://prove2.me/theorems/20103646-e09f-54e4-ade3-5c4f06d32be6
-- title:
--   Prime Reciprocal Sums: square term le
-- statement:
--   The Prime Reciprocal Sums construction uses the square term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/GenericFramesLetters.lean#L520-L556
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/GenericFramesLetters.lean#L520-L556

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

theorem Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.square_term_le (e : ℕ) (he : 2 ≤ e) (m : ℕ) (hm4 : 4 ≤ m) (hmle : m ≤ 4 * 2 ^ e) (J : ℝ)
    (hJ : 1 ≤ J) (hmJ : 4 * ((2 ^ e : ℕ) : ℝ) ≤ m * J) :
    2 * (16 / 9 / (m : ℝ) ^ 2 * ((Real.log 2 + Real.log m) * 2 + 2)) ≤
      100 * J ^ 2 * Real.log ((2 ^ e : ℕ) : ℝ) / (((2 ^ e : ℕ) : ℝ)) ^ 2 := by sorry
