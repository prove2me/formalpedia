-- Prove2me | Theorems.hex_17.hex_6d.Thm_GlobalTheory_T_valuationSubring_primitiveRoot_sub_one_pow_totient_charZero
-- name    : GlobalTheory.T.valuationSubring_primitiveRoot_sub_one_pow_totient_charZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:37:46.008233+00:00
-- url     : https://prove2.me/theorems/176da13d-03f2-565c-b526-9ce46851a55f
-- title:
--   T: valuation Subring primitive Root sub one pow totient char Zero
-- statement:
--   The T construction uses the valuation Subring primitive Root sub one pow totient char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationPrimitiveRootSubOnePowTotientStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationPrimitiveRootSubOnePowTotientStatement.lean#L5-L6

import Mathlib
import Definitions.hex_59.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPrimitiveRootSubOnePowTotient
import Mathlib
import Definitions.hex_60.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPrimitiveRootSubOnePowTotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuationSubring_primitiveRoot_sub_one_pow_totient_charZero : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [CharZero Ω] (A : ValuationSubring Ω) (m : ℕ), 1 ≤ m → ∀ ζ : Ω, IsPrimitiveRoot ζ (l ^ m) → A.valuation (ζ - 1) ^ Nat.totient (l ^ m) = A.valuation (l : Ω) := by sorry
