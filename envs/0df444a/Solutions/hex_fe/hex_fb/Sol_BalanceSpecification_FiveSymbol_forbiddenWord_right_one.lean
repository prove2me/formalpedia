-- Prove2me | solution 1 for BalanceSpecification.FiveSymbol.forbiddenWord_right_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:10:02.663711+00:00
-- url     : https://prove2.me/submissions/24a1476a-fcac-4552-b467-31d8289bc7f3

module
public import Definitions.hex_02.hex_34.Def_BalanceSpecificaton_Shortlex
public import Definitions.hex_cb.hex_6f.Def_BalanceSpecificaton_Forbidden
public import Definitions.hex_e5.hex_39.Def_BalanceSpecificaton_Synchronization
public import Mathlib.Tactic
public import Definitions.hex_11.hex_8e.Def_BalanceSpecificaton_FiveSymbol
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_a1.hex_19.Thm_BalanceSpecification_shortlexWord_zero
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.shortlexWord_zero



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification BalanceSpecification.FiveSymbol
namespace BalanceSpecification.FiveSymbol
theorem _root_.solution (j : ℕ) {i : ℕ} (hi : i < markerLength j) :
    (forbiddenWord j)[rightOffset j + (i + 1)]'(by
      rw [forbiddenWord_length_rightOffset]; omega) = 1 := by
  have hget : ((markerLeft j ++ shortlexWord j) ++ markerRight j)[(markerLeft j ++ shortlexWord (A := Alphabet) j).length + (i + 1)]'(by
        simp only [List.length_append, length_markerRight]; omega) = 1 := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      markerRight, List.cons_append, List.nil_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (as := List.replicate (markerLength j) (1 : Alphabet))
      (by simpa only [List.length_replicate] using hi)]
    exact List.getElem_replicate _
  simpa only [forbiddenWord, rightOffset, List.length_append] using hget
end BalanceSpecification.FiveSymbol
