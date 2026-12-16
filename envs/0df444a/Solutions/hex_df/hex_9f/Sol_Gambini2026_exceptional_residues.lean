-- Prove2me | solution 1 for Gambini2026.exceptional_residues
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T03:07:57.51873+00:00
-- url     : https://prove2.me/submissions/e8d4b677-8290-4bc6-9058-1415199a6b92

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gambini2026

/-- `eS j r` is the `r`-th elementary symmetric value of `0, 1, …, j - 1`
(the coefficient of `t^r` in `∏_{i<j} (1 + i t)`). -/
theorem exceptional_residues_arch :
    (∀ a : ℕ, 1 ≤ a → a ≤ 36 → ((36 + 29 * a) % 37 = 0 ↔ a = 23)) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ 36 → ((33 + 29 * a) % 37 = 0 ↔ a = 18)) := by
  decide

end Gambini2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gambini2026 in
theorem solution :
    (∀ a : ℕ, 1 ≤ a → a ≤ 36 → ((36 + 29 * a) % 37 = 0 ↔ a = 23)) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ 36 → ((33 + 29 * a) % 37 = 0 ↔ a = 18)) := by
  apply Gambini2026.exceptional_residues_arch <;> assumption
