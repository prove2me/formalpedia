-- Prove2me | solution 1 for N4Code.fiber_card_eq_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:59:53.167959+00:00
-- url     : https://prove2.me/submissions/7b2db676-022c-4acd-b058-52332231e6e1

import Definitions.hex_a8.hex_a3.Def_N4Code_Definitions
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Definitions.hex_4e.hex_41.Def_N4Code_Basic
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card

set_option autoImplicit true
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
open N4Code
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (i : ℕ) :
    (fiber C i).card = count C i := by
  rw [count_eq_card]
  rfl
end N4Code
