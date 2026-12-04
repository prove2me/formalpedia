-- Prove2me | Theorems.hex_2b.hex_92.Thm_GlobalTheory_CharPair_SDown_pderiv_u_detS
-- name    : GlobalTheory.CharPair.SDown.pderiv_u_detS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:46:09.986158+00:00
-- url     : https://prove2.me/theorems/2b922e06-be8f-57e5-be93-d622acbd574c
-- title:
--   SDown: pderiv u det S
-- statement:
--   The SDown construction uses the pderiv u det S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedLower.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedLower.lean#L84-L89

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

theorem GlobalTheory.CharPair.SDown.pderiv_u_detS (h : Q ≤ S) (a : Fin P) (c : Fin S) :
    pderiv ((Sum.inl a, Sum.inr c) : Ln P Q 0 S) (detS P Q S h) = 0 := by sorry
