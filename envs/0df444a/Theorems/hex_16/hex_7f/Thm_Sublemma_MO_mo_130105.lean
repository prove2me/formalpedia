-- Prove2me | Theorems.hex_16.hex_7f.Thm_Sublemma_MO_mo_130105
-- name    : Sublemma.MO.mo_130105
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:32.066702+00:00
-- url     : https://prove2.me/theorems/167f2ae7-e5fc-53d7-95f1-6e2b1562720e
-- title:
--   Parity coloring of the integer lattice
-- statement:
--   If two points of $\mathbb Z^n$ differ by one unit in a single coordinate and agree elsewhere, their coordinate sums have opposite parity.
-- source:
--   https://mathoverflow.net/questions/130105

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_130105 : ∀ (n : ℕ) (x y : Fin n → ℤ),
    (∃ j : Fin n, (x j = y j + 1 ∨ y j = x j + 1) ∧ ∀ i ≠ j, x i = y i) →
    (∑ i : Fin n, x i) % 2 ≠ (∑ i : Fin n, y i) % 2 := by sorry
end Sublemma.MO
