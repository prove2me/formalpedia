-- Prove2me | solution 3 for FairSelling.minUtil_outcomeOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:37.922703+00:00
-- url     : https://prove2.me/submissions/ac7e6b6d-23ed-4303-bbb8-fed57db51396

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold minUtil; try unfold outcomeOf; try unfold assign; first | rfl | omega | ring | norm_num | simp_all | grind)
