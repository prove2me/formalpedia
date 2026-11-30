-- Prove2me | solution 1 for BalanceSpecification.OneSidedExample.nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:57:38.274202+00:00
-- url     : https://prove2.me/submissions/01c1fc76-1e11-4a37-827a-d01411b9dea5

module
public import Definitions.hex_c9.hex_b1.Def_BalanceSpecificaton_CodedLanguage
public import Definitions.hex_3a.hex_24.Def_BalanceSpecificaton_Specification
public import Mathlib.Tactic
public import Definitions.hex_c4.hex_b6.Def_BalanceSpecificaton_OneSidedExample
public import Theorems.hex_4e.hex_7b.Thm_BalanceSpecification_OneSidedExample_c_mem_code
public import Theorems.hex_4b.hex_19.Thm_BalanceSpecification_codedShift_nonempty
public import Theorems.hex_a9.hex_32.Thm_BalanceSpecification_follower_card_reverseLanguage
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_e7.hex_1d.Thm_BalanceSpecification_mem_shortWords
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_6e.hex_a6.Thm_BalanceSpecification_nil_mem_generatedWords
public import Theorems.hex_cd.hex_e3.Thm_BalanceSpecification_periodicConfiguration_shift
public import Theorems.hex_a0.hex_9b.Thm_BalanceSpecification_wordCount_reverseLanguage
attribute [local simp] BalanceSpecification.follower_card_reverseLanguage
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_shortWords
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.nil_mem_generatedWords
attribute [local simp] BalanceSpecification.periodicConfiguration_shift
attribute [local simp] BalanceSpecification.wordCount_reverseLanguage



set_option autoImplicit true
@[expose] public section
public section
open BalanceSpecification BalanceSpecification.OneSidedExample
namespace BalanceSpecification.OneSidedExample
theorem _root_.solution : shift.carrier.Nonempty := codedShift_nonempty c_mem_code (by simp)
end BalanceSpecification.OneSidedExample
