-- Prove2me | Theorems.hex_02.hex_be.Thm_GlobalTheory_CharPair_SDown_rhs_eq
-- name    : GlobalTheory.CharPair.SDown.rhs_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:08:32.751945+00:00
-- url     : https://prove2.me/theorems/02beea13-74fc-55f9-9b1e-5fa3b5edf6e2
-- title:
--   SDown: rhs eq
-- statement:
--   The SDown construction uses the rhs eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedLower.lean#L155-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedLower.lean#L155-L161

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.SDown
variable {P Q S : ℕ}

theorem GlobalTheory.CharPair.SDown.rhs_eq (h : Q ≤ S) (k' : ℕ) (a : Fin P) (b : Fin Q) (G : Mdl P Q) :
    embS P Q S h k' (opS P Q S k' (Sum.inr b) (Sum.inl a) G) =
      (∑ a0 : Fin P, ∑ b0 : Fin Q, mS P Q S a0 b0 *
          aeval (fun ab : Fin P × Fin Q => mS P Q S ab.1 ab.2) (pderiv (a0, b) (pderiv (a, b0) G)) +
        ((S + k' : ℕ) : ℂ) • aeval (fun ab : Fin P × Fin Q => mS P Q S ab.1 ab.2) (pderiv (a, b) G)) *
        detS P Q S h ^ k' := by sorry
