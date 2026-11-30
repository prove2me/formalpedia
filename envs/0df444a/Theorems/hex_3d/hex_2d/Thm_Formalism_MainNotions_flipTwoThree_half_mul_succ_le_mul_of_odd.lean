-- Prove2me | Theorems.hex_3d.hex_2d.Thm_Formalism_MainNotions_flipTwoThree_half_mul_succ_le_mul_of_odd
-- name    : Formalism.MainNotions.flipTwoThree.half_mul_succ_le_mul_of_odd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:41.553519+00:00
-- url     : https://prove2.me/theorems/3d2d6905-7cbc-50ae-94d1-a982de9bf8c6
-- title:
--   flip Two Three: half mul succ le mul of odd
-- statement:
--   The flip Two Three construction uses the half mul succ le mul of odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L370-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L370-L375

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
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.half_mul_succ_le_mul_of_odd (R : Ranks) : (((R.m * (R.t + 1) / 2 : ℕ) : ℤ) : ℝ) ≤ (R.m : ℝ) * R.t := by sorry
