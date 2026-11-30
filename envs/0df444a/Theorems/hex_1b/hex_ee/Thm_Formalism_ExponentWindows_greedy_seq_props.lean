-- Prove2me | Theorems.hex_1b.hex_ee.Thm_Formalism_ExponentWindows_greedy_seq_props
-- name    : Formalism.ExponentWindows.greedy_seq_props
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:20:33.258517+00:00
-- url     : https://prove2.me/theorems/1bee5580-71d1-4b02-8f28-7bdd06f5962c
-- title:
--   Exponent Windows: greedy seq props
-- statement:
--   The Exponent Windows construction uses the greedy seq props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L99-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L99-L155

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} {A F : ℕ → Prop}

theorem Formalism.ExponentWindows.greedy_seq_props (hj : 1 ≤ j) (hn : 0 < n) (hFA : ∀ y, F y → A y) (hF0 : F 0)
    (hFper : ∀ y, F (y + n) ↔ F y) (hAper : ∀ y, A (y + n) ↔ A y)
    (hsp : ∀ y, F y → ∀ i, 1 ≤ i → i < j → ¬ F (y + i))
    (hup : ∀ x, A x → (∀ i, 1 ≤ i → i < j → ¬ F (x + i)) →
      ¬ (A (x + j) ∧ ∀ i, j < i → i < 2 * j → ¬ F (x + i)) →
      ∃ y, x < y ∧ y ≤ x + 3 * j + 1 ∧ F y) :
    greedySeq j A F 0 = 0 ∧
    (∀ m, greedySeq j A F m + j ≤ greedySeq j A F (m + 1) ∧
      greedySeq j A F (m + 1) ≤ greedySeq j A F m + 3 * j + 1) ∧
    (∀ m, A (greedySeq j A F m)) ∧
    (∀ y, F y → ∃ m, greedySeq j A F m = y) ∧
    ∃ M, ∀ m, greedySeq j A F (m + M) = greedySeq j A F m + n := by sorry
