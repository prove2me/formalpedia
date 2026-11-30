-- Prove2me | Theorems.hex_15.hex_8e.Thm_GlobalTheory_T_ncard_primesOver_eq_finrank_of_unramified_split
-- name    : GlobalTheory.T.ncard_primesOver_eq_finrank_of_unramified_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:14.198985+00:00
-- url     : https://prove2.me/theorems/158e817d-e6c7-4205-97a6-b39fe16440af
-- title:
--   T: ncard primes Over eq finrank of unramified split
-- statement:
--   The T construction uses the ncard primes Over eq finrank of unramified split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardPrimesOverEqFinrankOfAbsNormEqOfNotMemSqStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardPrimesOverEqFinrankOfAbsNormEqOfNotMemSqStatement.lean#L5-L6

import Mathlib
import Definitions.hex_22.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardPrimesOverEqFinrankOfAbsNormEqOfNotMemSq
import Definitions.hex_58.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardPrimesOverEqFinrankOfAbsNormEqOfNotMemSqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ncard_primesOver_eq_finrank_of_unramified_split : ∀ (E : Type) [Field E] [NumberField E] (p : ℕ), p.Prime → (∀ P : Ideal (𝓞 E), P.IsMaximal → ((p : 𝓞 E) ∈ P) → Ideal.absNorm P = p ∧ (p : 𝓞 E) ∉ P ^ 2) → (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 E)).ncard = Module.finrank ℚ E := by sorry
