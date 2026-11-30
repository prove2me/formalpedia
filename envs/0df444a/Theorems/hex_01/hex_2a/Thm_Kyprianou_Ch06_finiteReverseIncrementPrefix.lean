-- Prove2me | Theorems.hex_01.hex_2a.Thm_Kyprianou_Ch06_finiteReverseIncrementPrefix
-- name    : Kyprianou.Ch06.finiteReverseIncrementPrefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:41:49.012942+00:00
-- url     : https://prove2.me/theorems/012a7ef6-0c4b-5e64-a2f5-1764bcd94809
-- title:
--   Finite reversed increment prefix sums
-- statement:
--   A prefix of the reversed finite increment vector equals the original total minus the complementary prefix.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii), solutions p. 335

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Real.Basic
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteReverseIncrementPrefix (n : Nat) (v : Fin n → Real) :
    let F : (Fin n → Real) → Nat → Real := fun w j =>
      ∑ i ∈ range j, if h : i < n then w ⟨i,h⟩ else 0
    ∀ j ≤ n, F (fun i => v i.rev) j = F v n - F v (n-j) := by
  sorry
end Kyprianou.Ch06
