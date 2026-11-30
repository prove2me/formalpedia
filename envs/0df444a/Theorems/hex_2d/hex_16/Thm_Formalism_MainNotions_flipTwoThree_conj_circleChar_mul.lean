-- Prove2me | Theorems.hex_2d.hex_16.Thm_Formalism_MainNotions_flipTwoThree_conj_circleChar_mul
-- name    : Formalism.MainNotions.flipTwoThree.conj_circleChar_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:33.696043+00:00
-- url     : https://prove2.me/theorems/2d166dc4-2cd1-5ea9-934a-36ce2b2c280c
-- title:
--   flip Two Three: conj circle Char mul
-- statement:
--   The flip Two Three construction uses the conj circle Char mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2655-L2661
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2655-L2661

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
open MeasureTheory Complex

theorem Formalism.MainNotions.flipTwoThree.conj_circleChar_mul (p q : ℤ) (t : ℝ) : (starRingEnd ℂ) (E1 p t) * E1 q t = E1 (q - p) t := by sorry
