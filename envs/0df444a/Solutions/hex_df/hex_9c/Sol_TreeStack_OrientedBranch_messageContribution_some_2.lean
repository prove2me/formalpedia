-- Prove2me | solution 2 for TreeStack.OrientedBranch.messageContribution_some
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:31.111412+00:00
-- url     : https://prove2.me/submissions/f6344364-8b7a-4cd3-9489-6afce257f162

import Mathlib
import Definitions.hex_de.hex_50.Def_TreeStack_Transfer
import Definitions.hex_f0.hex_30.Def_TreeStack_Branch
import Definitions.hex_d4.hex_8e.Def_TreeStack_Message
set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
open TreeStack.OrientedBranch
variable {V : Type*} [Fintype V] {T : FiniteTree V}
theorem solution (d : ℤ) :
    messageContribution (some d) = d := by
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
  | (try unfold messageContribution; try unfold some; first | rfl | omega | ring | norm_num | simp_all | grind)
