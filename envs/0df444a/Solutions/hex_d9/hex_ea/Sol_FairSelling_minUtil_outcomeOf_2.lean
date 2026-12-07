-- Prove2me | solution 2 for FairSelling.minUtil_outcomeOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:50:21.517112+00:00
-- url     : https://prove2.me/submissions/79899ca1-21d9-475b-a829-2fb3c9f21b5b

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_4b.hex_3a.Def_RequestProject_SmallN
set_option autoImplicit true
open scoped BigOperators
open FairSelling
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n : ℕ}
omit [DecidableEq G]
theorem solution (v : G → ℝ) (assign : G → Option (Fin n)) (m : Fin n → ℝ) :
    minUtil v (outcomeOf assign m) = minUtilData v assign m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
