-- Prove2me | Theorems.hex_33.hex_37.Thm_Formalism_MainNotions_flipTwoThree_b_nums
-- name    : Formalism.MainNotions.flipTwoThree.b_nums
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:25:16.958828+00:00
-- url     : https://prove2.me/theorems/3337ae90-15a6-53e4-b7d8-fc8b093cc489
-- title:
--   flip Two Three: b nums
-- statement:
--   The flip Two Three construction uses the b nums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L195-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L195-L231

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

theorem Formalism.MainNotions.flipTwoThree.b_nums {D : D7} {T g1 g2 : ℕ} {Cn x b L b' Sc eta : ℝ} (h : Nums D T g1 g2 Cn x b L b' Sc eta) :
    1 ≤ L ∧ 0 ≤ Cn ∧ 4 ≤ b' ∧ b' ≤ b ∧ (D.R.N D.R.m : ℝ) ≤ b' ∧ Sc + eta + D.R.m * D.R.t ≤ b' ∧
      Real.log (x * b * D.host.v) ≤ L ∧ 8 ≤ x * b * D.host.v := by sorry
