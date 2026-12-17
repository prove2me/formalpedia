-- Prove2me | solution 1 for Han2026Stern.hankel_table
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:15:11.010896+00:00
-- url     : https://prove2.me/submissions/27024883-5a87-4b88-bf4d-5ffd2c7a4704

import Mathlib
import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
set_option autoImplicit false

set_option autoImplicit false

open Han2026Stern Polynomial

namespace Han2026Stern

theorem hankel_table_arch :
    hankel stern 1 = 0 ∧ hankel stern 2 = -1 ∧ hankel stern 3 = 2 ∧ hankel stern 4 = 4 ∧
      hankel stern 5 = -16 ∧ hankel stern 6 = -48 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end Han2026Stern

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Han2026Stern in
theorem solution :
    hankel stern 1 = 0 ∧ hankel stern 2 = -1 ∧ hankel stern 3 = 2 ∧ hankel stern 4 = 4 ∧
      hankel stern 5 = -16 ∧ hankel stern 6 = -48 := by
  apply Han2026Stern.hankel_table_arch <;> assumption
