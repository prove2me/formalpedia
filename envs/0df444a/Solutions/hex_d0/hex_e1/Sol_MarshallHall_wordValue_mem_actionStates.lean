-- Prove2me | solution 1 for MarshallHall.wordValue_mem_actionStates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:55:43.38906+00:00
-- url     : https://prove2.me/submissions/a4d72394-1e17-44bc-a98f-22ad6ab7f0b2

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Theorems.hex_ac.hex_16.Thm_MarshallHall_wordValue_nil
import Theorems.hex_11.hex_62.Thm_MarshallHall_wordValue_cons
import Theorems.hex_88.hex_8a.Thm_MarshallHall_actionStates_nil
import Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
import Theorems.hex_97.hex_e2.Thm_MarshallHall_wordValue_eq_freeGroup_mk
import Theorems.hex_8b.hex_63.Thm_MarshallHall_rightMulEquiv_mk
attribute [local simp] MarshallHall.rightMulEquiv_mk


attribute [local simp] MarshallHall.wordValue_nil
attribute [local simp] MarshallHall.wordValue_cons
attribute [local simp] MarshallHall.actionStates_nil
attribute [local simp] MarshallHall.actionStates_cons
attribute [local simp] MarshallHall.wordValue_eq_freeGroup_mk

set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]
namespace MarshallHall
theorem _root_.solution (w : List (α × Bool)) :
    wordValue w ∈ actionStates w := by
  induction w with
  | nil => simp [actionStates, FreeGroup.one_eq_mk]
  | cons x w ih =>
      simp only [actionStates_cons, List.mem_append, List.mem_singleton]
      exact Or.inr rfl
end MarshallHall
