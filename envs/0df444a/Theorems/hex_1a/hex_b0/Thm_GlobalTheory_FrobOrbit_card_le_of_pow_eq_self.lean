-- Prove2me | Theorems.hex_1a.hex_b0.Thm_GlobalTheory_FrobOrbit_card_le_of_pow_eq_self
-- name    : GlobalTheory.FrobOrbit.card_le_of_pow_eq_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:49:30.068623+00:00
-- url     : https://prove2.me/theorems/1ab0cf38-914a-5cb3-b60b-3c7d2837b0cb
-- title:
--   Frob Orbit: card le of pow eq self
-- statement:
--   The Frob Orbit construction uses the card le of pow eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomKerEqIffFrobeniusTwist.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomKerEqIffFrobeniusTwist.lean#L8-L18

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_7a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomKerEqIffFrobeniusTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FrobOrbit

theorem GlobalTheory.FrobOrbit.card_le_of_pow_eq_self {k : Type} [Field k] {n : ℕ} (hn : 1 < n) (Z : Finset k)
    (hZ : ∀ x ∈ Z, x ^ n = x) : Z.card ≤ n := by sorry
