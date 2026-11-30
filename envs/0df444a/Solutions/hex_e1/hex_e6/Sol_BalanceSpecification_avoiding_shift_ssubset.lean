-- Prove2me | solution 1 for BalanceSpecification.avoiding_shift_ssubset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:40:54.30672+00:00
-- url     : https://prove2.me/submissions/1d264abf-9a19-42cc-8ebf-7b3c2be54061

module
public import Definitions.hex_52.hex_c2.Def_BalanceSpecificaton_FactorialEntropy
public import Definitions.hex_c6.hex_05.Def_BalanceSpecificaton_Occurrence
public import Definitions.hex_e5.hex_39.Def_BalanceSpecificaton_Synchronization
public import Mathlib.Tactic
public import Definitions.hex_e8.hex_dc.Def_BalanceSpecificaton_EntropyMinimal
public import Theorems.hex_a9.hex_32.Thm_BalanceSpecification_follower_card_reverseLanguage
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_64.hex_e6.Thm_BalanceSpecification_mem_avoidingLanguage
public import Theorems.hex_06.hex_52.Thm_BalanceSpecification_mem_carrier_iff_blocks
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_92.hex_a5.Thm_BalanceSpecification_mem_languageShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_a0.hex_9b.Thm_BalanceSpecification_wordCount_reverseLanguage
attribute [local simp] BalanceSpecification.follower_card_reverseLanguage
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_avoidingLanguage
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_languageShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.wordCount_reverseLanguage



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification
open Filter
open scoped Topology
variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
omit [Fintype A]
namespace BalanceSpecification
theorem _root_.solution {X : ShiftSpace A} {v : Word A}
    (hv : v ∈ language X) :
    (languageShift (avoidingLanguage (language X) v)).carrier ⊂ X.carrier := by
  have hsub : (languageShift (avoidingLanguage (language X) v)).carrier ⊆ X.carrier := by
    intro x hx
    apply mem_carrier_iff_blocks.mpr
    intro k n
    exact (mem_languageShift_iff.mp hx k n).1
  obtain ⟨x, hx, k, hvblock⟩ := hv
  have hnot : x ∉ (languageShift (avoidingLanguage (language X) v)).carrier := by
    intro hxcore
    have havoid := (mem_languageShift_iff.mp hxcore k v.length).2
    rw [hvblock] at havoid
    exact havoid ⟨[], [], by simp only [List.nil_append, List.append_nil]⟩
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨hsub, ?_⟩
  intro heq
  exact hnot (heq.symm ▸ hx)
end BalanceSpecification
