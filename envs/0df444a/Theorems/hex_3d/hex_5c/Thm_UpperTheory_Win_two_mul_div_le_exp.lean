-- Prove2me | Theorems.hex_3d.hex_5c.Thm_UpperTheory_Win_two_mul_div_le_exp
-- name    : UpperTheory.Win.two_mul_div_le_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:19:25.875803+00:00
-- url     : https://prove2.me/theorems/3d5c6f82-4086-558d-8561-1d2dcfe52261
-- title:
--   Win: two mul div le exp
-- statement:
--   The Win construction uses the two mul div le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ExponentialBounds/BadShareWin.lean#L13-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ExponentialBounds/BadShareWin.lean#L13-L50

import Mathlib
import Definitions.hex_7c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDivSqrtLeFourExp
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BadRowsShareBoundTwoPrimesStatement
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_ea.hex_2a.Def_Development_AutomorphicArithmetic_ExponentialBounds_BadShareWin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare Formalism.BasicNotions Formalism.MainNotions
open UpperTheory UpperTheory.Win

theorem UpperTheory.Win.two_mul_div_le_exp {x z c P Q : ℝ} (hx : Real.exp 209 ≤ x) (hz : 0 < z) (hP1 : P ≤ x ^ (c + 1))
    (hP2 : P ≤ x ^ (10 : ℝ)) (hQ1 : x ^ (c + 5) < Q) (hQ2 : x ^ (z / 5 - z / 100) ≤ Real.log Q) :
    2 * P / Q ≤ Real.exp (-(x ^ (z / 7))) := by sorry
