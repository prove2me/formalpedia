-- Prove2me | Theorems.hex_33.hex_e5.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_span_ne_bot
-- name    : Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.span_ne_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:50:57.077536+00:00
-- url     : https://prove2.me/theorems/33e5f1b3-117e-5f2d-bbbb-ff00d24f516c
-- title:
--   Slope Test Remaining Choices: span ne bot
-- statement:
--   The Slope Test Remaining Choices construction uses the span ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PointsPropertyOfD7.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PointsPropertyOfD7.lean#L18-L20

import Mathlib
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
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

theorem Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.span_ne_bot {p : ℕ} (hp : p.Prime) : span {(p : ℤ)} ≠ ⊥ := by sorry
