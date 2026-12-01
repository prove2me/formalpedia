-- Prove2me | solution 1 for ThreeFlow.Inst.contrRoot_good
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:17:59.394406+00:00
-- url     : https://prove2.me/submissions/c90aaa3e-0720-46a3-9cbe-e0feb4f04d2e

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_e1.hex_6e.Thm_ThreeFlow_Inst_z_mem_compl
public import Theorems.hex_bb.hex_e6.Thm_ThreeFlow_Inst_contrRoot_W
public import Theorems.hex_50.hex_15.Thm_ThreeFlow_Inst_contrRoot_cut_of_subset
public import Theorems.hex_47.hex_ff.Thm_ThreeFlow_Inst_contrRoot_cut_z
public import Theorems.hex_1d.hex_60.Thm_ThreeFlow_Inst_cut_compl_A
public import Theorems.hex_29.hex_4a.Thm_ThreeFlow_Inst_bs_compl
public import Theorems.hex_61.hex_06.Thm_ThreeFlow_Inst_not_inside_of_cut_compl
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_05.hex_ff.Thm_ThreeFlow_Inst_z_not_mem_of
public import Theorems.hex_72.hex_d8.Thm_ThreeFlow_contrM_bd_rep
public import Theorems.hex_9e.hex_9b.Thm_ThreeFlow_mem_contrM_act
attribute [local simp] ThreeFlow.Inst.contrW_z


attribute [local simp] ThreeFlow.Inst.contrRoot_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}
namespace ThreeFlow.Inst
theorem _root_.solution (hI : I.Pre) (hAW : A ⊆ I.W)
    (hg0 : ∀ e ∈ I.M.act, ¬ Inside I.M A e → g e ≠ 0)
    (hgb : ∀ v, v ∉ A → I.M.bd g v = I.β v) (htight : RootOK (I.d A) (-I.bs A))
    (hcuts : ∀ B ⊆ A, B.Nonempty → B ≠ A → CutOK (I.d B) (I.bs B)) :
    (I.contrRoot A g).Good := by
  have hz := z_not_mem_of hAW
  have hzC := z_mem_compl hI hAW
  refine ⟨mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he' := (mem_contrM_act I.M).mp he
    obtain ⟨h1, h2⟩ := hI.ends e he'.1
    simp only [contrRoot, contrM, mem_insert]
    constructor
    · split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr (by simpa [h1] using h)
    · split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr (by simpa [h2] using h)
  · intro v hv
    simp only [contrRoot, mem_insert, not_or] at hv ⊢
    rw [if_neg hv.1, if_neg hv.2]
  · have hsplit : ∀ v, (I.contrRoot A g).β v =
        (if v = I.z then I.bs (I.S \ A) else 0) + (if v ∈ A then I.β v else 0) := by
      intro v
      simp only [contrRoot]
      by_cases hv : v = I.z
      · subst hv
        simp [hz]
      · simp [hv]
    simp only [hsplit, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem, univ_inter]
    rw [bs_compl hI hAW]
    simp [bs]
  · intro e he
    change e ∈ (I.contrRoot A g).M.cut {I.z} at he
    rw [contrRoot_cut_z hI hAW] at he
    exact hg0 e (MG.mem_cut.mp he).1 (not_inside_of_cut_compl he)
  · change (contrM I.M (I.S \ A) I.z).bd g I.z = (if I.z = I.z then I.bs (I.S \ A) else _)
    rw [contrM_bd_rep I.M hzC, if_pos rfl]
    exact sum_congr rfl fun v hv => hgb v (mem_sdiff.mp hv).2
  · change RootOK ((I.contrRoot A g).M.cut {I.z}).card (if I.z = I.z then I.bs (I.S \ A) else _)
    rw [contrRoot_cut_z hI hAW, if_pos rfl, cut_compl_A hI hAW, bs_compl hI hAW]
    exact htight
  · intro B hB hne hBW
    rw [contrRoot_W hAW] at hB hBW
    have hBW' : B ⊆ I.W := hB.trans hAW
    have h1 : (I.contrRoot A g).d B = I.d B := by
      simp only [d]
      rw [contrRoot_cut_of_subset hI hAW hB]
    have h2 : (I.contrRoot A g).bs B = I.bs B := by
      refine sum_congr rfl fun v hv => ?_
      have hvz : v ≠ I.z := fun h => hz (h ▸ hB hv)
      simp [contrRoot, hvz, hB hv]
    rw [h1, h2]
    exact hcuts B hB hne hBW
end ThreeFlow.Inst
