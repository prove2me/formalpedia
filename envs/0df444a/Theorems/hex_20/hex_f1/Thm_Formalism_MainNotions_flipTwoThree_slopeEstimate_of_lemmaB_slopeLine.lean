-- Prove2me | Theorems.hex_20.hex_f1.Thm_Formalism_MainNotions_flipTwoThree_slopeEstimate_of_lemmaB_slopeLine
-- name    : Formalism.MainNotions.flipTwoThree.slopeEstimate_of_lemmaB_slopeLine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:07:46.70931+00:00
-- url     : https://prove2.me/theorems/20f14034-6088-5dde-bac0-0b7ca8488f7a
-- title:
--   flip Two Three: slope Estimate of lemma B slope Line
-- statement:
--   The flip Two Three construction uses the slope Estimate of lemma B slope Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2405-L2453
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2405-L2453

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.slopeEstimate_of_lemmaB_slopeLine (Cn Cd C1 : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x Cth : ℝ),
    ThetaSupremumBound D → JetInt D → adm2 D Cn Cth x → Conclusion1 D Cn C1 x → Conclusion2 D Cn Cd C x := by sorry
