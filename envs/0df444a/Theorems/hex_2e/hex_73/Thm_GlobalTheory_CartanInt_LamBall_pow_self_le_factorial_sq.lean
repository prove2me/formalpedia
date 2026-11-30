-- Prove2me | Theorems.hex_2e.hex_73.Thm_GlobalTheory_CartanInt_LamBall_pow_self_le_factorial_sq
-- name    : GlobalTheory.CartanInt.LamBall.pow_self_le_factorial_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:31:31.93502+00:00
-- url     : https://prove2.me/theorems/2e7351ff-b04d-53bc-b488-0bf479b931a3
-- title:
--   Lam Ball: pow self le factorial sq
-- statement:
--   The Lam Ball construction uses the pow self le factorial sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LamBallULe.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LamBallULe.lean#L8-L24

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

theorem GlobalTheory.CartanInt.LamBall.pow_self_le_factorial_sq (n : ℕ) : n ^ n ≤ n.factorial ^ 2 := by sorry
