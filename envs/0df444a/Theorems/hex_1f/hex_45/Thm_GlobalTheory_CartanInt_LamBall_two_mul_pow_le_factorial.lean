-- Prove2me | Theorems.hex_1f.hex_45.Thm_GlobalTheory_CartanInt_LamBall_two_mul_pow_le_factorial
-- name    : GlobalTheory.CartanInt.LamBall.two_mul_pow_le_factorial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:49:47.471229+00:00
-- url     : https://prove2.me/theorems/1f450831-4af0-597a-b541-346eb30ce239
-- title:
--   Lam Ball: two mul pow le factorial
-- statement:
--   The Lam Ball construction uses the two mul pow le factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LamBallULe.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LamBallULe.lean#L26-L29

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LamBallULe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CartanInt GlobalTheory.CartanInt.LamBall
open Formalism.BasicNotions Matrix MeasureTheory

theorem GlobalTheory.CartanInt.LamBall.two_mul_pow_le_factorial (N : ℕ) : (2 * N) ^ N ≤ (2 * N).factorial := by sorry
