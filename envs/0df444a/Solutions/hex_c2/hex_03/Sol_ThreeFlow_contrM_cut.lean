-- Prove2me | solution 1 for ThreeFlow.contrM_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:12:21.759885+00:00
-- url     : https://prove2.me/submissions/469aee03-533a-44a6-a89f-16e4410f2a03

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_9e.hex_9b.Thm_ThreeFlow_mem_contrM_act
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable (M : MG V E) {A : Finset V} {a : V}
namespace ThreeFlow
theorem _root_.solution (ha : a ∈ A) {B : Finset V} (hB : ∀ v ∈ B, v ∈ A → v = a) :
    (contrM M A a).cut B = M.cut (expand A a B) := by
  ext e
  rw [MG.mem_cut, MG.mem_cut, mem_contrM_act]
  simp only [contrM, expand]
  have key : ∀ w : V, ((if w ∈ A then a else w) ∈ B) ↔ w ∈ (if a ∈ B then B ∪ A else B) := by
    intro w
    by_cases hw : w ∈ A <;> by_cases haB : a ∈ B
    · simp [hw, haB]
    · simp only [hw, if_true, haB, if_false, false_iff]
      intro h
      exact haB (hB w h hw ▸ h)
    · simp [hw, haB]
    · simp [hw, haB]
  rw [key, key]
  constructor
  · rintro ⟨⟨he, -⟩, h⟩
    exact ⟨he, h⟩
  · rintro ⟨he, h⟩
    refine ⟨⟨he, fun hin => ?_⟩, h⟩
    obtain ⟨h1, h2⟩ := hin
    by_cases haB : a ∈ B
    · simp only [haB, if_true, mem_union, h1, h2, or_true] at h
      tauto
    · simp only [haB, if_false] at h
      rcases h with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact haB (hB _ h3 h1 ▸ h3)
      · exact haB (hB _ h3 h2 ▸ h3)
end ThreeFlow
