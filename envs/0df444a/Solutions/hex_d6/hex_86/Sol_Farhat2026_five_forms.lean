-- Prove2me | solution 1 for Farhat2026.five_forms
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:26:06.582786+00:00
-- url     : https://prove2.me/submissions/df7b448b-92ac-47ab-a726-0d798e7acf61

import Mathlib
import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace Farhat2026

theorem five_forms_arch : ∀ a ∈ ({0, 1, 2, 5, 8, 10, 11, 12, 14, 16} : Finset ℕ),
    ∀ b ∈ ({0, 1, 2, 5, 8, 10, 11, 12, 14, 16} : Finset ℕ),
    ∀ c ∈ ({0, 1, 2, 5, 8, 10, 11, 12, 14, 16} : Finset ℕ),
    a ≤ b → b ≤ c → a + b + c = 19 →
    (a, b, c) ∈ ({(0, 5, 14), (0, 8, 11), (1, 2, 16), (1, 8, 10), (2, 5, 12)} : Finset (ℕ × ℕ × ℕ)) := by
  decide

end Farhat2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Farhat2026 in
theorem solution : ∀ a ∈ ({0, 1, 2, 5, 8, 10, 11, 12, 14, 16} : Finset ℕ),
    ∀ b ∈ ({0, 1, 2, 5, 8, 10, 11, 12, 14, 16} : Finset ℕ),
    ∀ c ∈ ({0, 1, 2, 5, 8, 10, 11, 12, 14, 16} : Finset ℕ),
    a ≤ b → b ≤ c → a + b + c = 19 →
    (a, b, c) ∈ ({(0, 5, 14), (0, 8, 11), (1, 2, 16), (1, 8, 10), (2, 5, 12)} : Finset (ℕ × ℕ × ℕ)) := by
  apply Farhat2026.five_forms_arch <;> assumption
