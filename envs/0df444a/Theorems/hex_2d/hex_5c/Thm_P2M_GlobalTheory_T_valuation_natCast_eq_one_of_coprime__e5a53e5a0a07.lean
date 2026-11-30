-- Prove2me | Theorems.hex_2d.hex_5c.Thm_P2M_GlobalTheory_T_valuation_natCast_eq_one_of_coprime__e5a53e5a0a07
-- name    : P2M_GlobalTheory_T_valuation_natCast_eq_one_of_coprime__e5a53e5a0a07
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:23:28.157358+00:00
-- url     : https://prove2.me/theorems/2d5cfd2e-672d-4724-8c1a-67145fd37e04
-- title:
--   P2 M Global Theory T valuation nat Cast eq one of coprime  e5a53e5a0a07: P2 M Global Theory T valuation nat Cast eq one of coprime  e5a53e5a0a07
-- statement:
--   The P2 M Global Theory T valuation nat Cast eq one of coprime  e5a53e5a0a07 construction uses the P2 M Global Theory T valuation nat Cast eq one of coprime  e5a53e5a0a07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastEqOneOfCoprimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastEqOneOfCoprimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastEqOneOfCoprime
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_84.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastEqOneOfCoprimeStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_valuation_natCast_eq_one_of_coprime__e5a53e5a0a07 : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p l : ℕ), v (p : L) < 1 → Nat.Coprime l p → v (l : L) = 1 := by sorry

alias «GlobalTheory».«T».«valuation_natCast_eq_one_of_coprime'» := P2M_GlobalTheory_T_valuation_natCast_eq_one_of_coprime__e5a53e5a0a07
