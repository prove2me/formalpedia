-- Prove2me | Theorems.hex_0b.hex_fa.Thm_GlobalTheory_exists_injective_rows_leadingMinors_not_mem
-- name    : GlobalTheory.exists_injective_rows_leadingMinors_not_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:25:48.558926+00:00
-- url     : https://prove2.me/theorems/0bfaf6f2-7cac-47d8-9b5c-d87042bda87e
-- title:
--   Global Theory: exists injective rows leading Minors not mem
-- statement:
--   The Global Theory construction uses the exists injective rows leading Minors not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRowPermLeadingMinorsNotMem.lean#L5-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRowPermLeadingMinorsNotMem.lean#L5-L79

import Mathlib
import Definitions.hex_e6.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRowPermLeadingMinorsNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_injective_rows_leadingMinors_not_mem (R : Type) [CommRing R] (p : Ideal R) :
    ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) R), T.det ∉ p →
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ (k : ℕ) (hk : k ≤ n),
      (Matrix.of fun a b : Fin k => T (f (Fin.castLE hk a)) (Fin.castLE hk b)).det ∉ p := by sorry
