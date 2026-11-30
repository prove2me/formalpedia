-- Prove2me | Theorems.hex_21.hex_c7.Thm_GlobalTheory_AlmostEt_natCast_eq_one_of_coprime
-- name    : GlobalTheory.AlmostEt.natCast_eq_one_of_coprime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:10:58.932625+00:00
-- url     : https://prove2.me/theorems/21c7478c-6506-5052-a22b-ae4c3f0f03a0
-- title:
--   Almost Et: nat Cast eq one of coprime
-- statement:
--   The Almost Et construction uses the nat Cast eq one of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastEqOneOfCoprime.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastEqOneOfCoprime.lean#L21-L40

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastEqOneOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.natCast_eq_one_of_coprime :
    ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p l : ℕ), v (p : L) < 1 → Nat.Coprime l p → v (l : L) = 1 := by sorry
