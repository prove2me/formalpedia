-- Prove2me | solution 1 for BalanceSpecification.FiveSymbol.padded_mem_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:44:31.056797+00:00
-- url     : https://prove2.me/submissions/e8324b93-d8ad-4406-8383-9ab5816ddbc8

module
public import Definitions.hex_02.hex_34.Def_BalanceSpecificaton_Shortlex
public import Definitions.hex_cb.hex_6f.Def_BalanceSpecificaton_Forbidden
public import Definitions.hex_e5.hex_39.Def_BalanceSpecificaton_Synchronization
public import Mathlib.Tactic
public import Definitions.hex_11.hex_8e.Def_BalanceSpecificaton_FiveSymbol
public import Theorems.hex_3e.hex_86.Thm_BalanceSpecification_FiveSymbol_forbiddenWord_get_zero
public import Theorems.hex_56.hex_ac.Thm_BalanceSpecification_FiveSymbol_forbiddenWord_get_last
public import Theorems.hex_e0.hex_13.Thm_BalanceSpecification_FiveSymbol_block_padded_infix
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
theorem _root_.solution {w : Word Alphabet}
    (hw : ∀ j : ℕ, 1 ≤ j → ¬ forbiddenWord j <:+: w) :
    padded w ∈ shift.carrier := by
  rintro f ⟨j, hj, rfl⟩ k hocc
  have hfirst := List.getElem_of_eq hocc
    (show 0 < (block (padded w) k (forbiddenWord j).length).length by
      simpa only [length_block] using forbiddenWord_length_pos j)
  simp only [block, List.getElem_ofFn, Nat.cast_zero, add_zero,
    forbiddenWord_get_zero] at hfirst
  have hk : 0 ≤ k := by
    by_contra h
    have hkneg : k < 0 := by omega
    simp only [padded, hkneg, ↓reduceDIte] at hfirst
    exact (by decide : (4 : Alphabet) ≠ 0) hfirst
  have hlast := List.getElem_of_eq hocc
    (show (forbiddenWord j).length - 1 <
      (block (padded w) k (forbiddenWord j).length).length by
      have := forbiddenWord_length_pos j; simp only [length_block]; omega)
  simp only [block, List.getElem_ofFn, forbiddenWord_get_last] at hlast
  have hend : k + ((forbiddenWord j).length : ℤ) ≤ w.length := by
    by_contra h
    have hindex : 0 ≤ k + (((forbiddenWord j).length - 1 : ℕ) : ℤ) := by omega
    have houtside : ¬ k + (((forbiddenWord j).length - 1 : ℕ) : ℤ) < w.length := by omega
    simp only [padded, not_lt.mpr hindex, ↓reduceDIte, houtside] at hlast
    exact (by decide : (0 : Alphabet) ≠ 4) hlast
  exact hw j hj (by rw [← hocc]; exact block_padded_infix w hk hend)
end BalanceSpecification.FiveSymbol
