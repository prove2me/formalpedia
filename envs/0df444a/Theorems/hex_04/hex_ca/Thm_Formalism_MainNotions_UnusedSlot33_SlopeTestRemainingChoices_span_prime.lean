-- Prove2me | Theorems.hex_04.hex_ca.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_span_prime
-- name    : Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.span_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:02:31.132546+00:00
-- url     : https://prove2.me/theorems/04caef20-5374-5c52-b2b1-215189f351f2
-- title:
--   Slope Test Remaining Choices: span prime
-- statement:
--   The Slope Test Remaining Choices construction uses the span prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PointsPropertyOfD7.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PointsPropertyOfD7.lean#L15-L16

import Mathlib
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Theorems.hex_9e.hex_0d.Thm_Formalism_FrobeniusOrbits_SplitK_span_prime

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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices

theorem Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.span_prime {p : ℕ} (hp : p.Prime) : (span {(p : ℤ)}).IsPrime := by sorry
