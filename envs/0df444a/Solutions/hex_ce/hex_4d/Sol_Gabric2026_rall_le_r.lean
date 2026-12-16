-- Prove2me | solution 1 for Gabric2026.rall_le_r
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:00:26.82817+00:00
-- url     : https://prove2.me/submissions/77dd463d-ddf5-4251-a2c1-4f7cb36fb5ef

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gabric2026

theorem rall_le_r_arch (k n : ℕ) : Rall k n ≤ R k n := by
  unfold Rall R
  exact Finset.card_le_card (fun w hw => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1)

end Gabric2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gabric2026 in
theorem solution (k n : ℕ) : Rall k n ≤ R k n := by
  apply Gabric2026.rall_le_r_arch <;> assumption
