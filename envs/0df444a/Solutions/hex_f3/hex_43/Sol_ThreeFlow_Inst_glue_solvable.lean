-- Prove2me | solution 1 for ThreeFlow.Inst.glue_solvable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:17:48.368052+00:00
-- url     : https://prove2.me/submissions/8c3c8103-9a11-4456-a47b-3f932f7b885e

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_e1.hex_6e.Thm_ThreeFlow_Inst_z_mem_compl
public import Theorems.hex_47.hex_ff.Thm_ThreeFlow_Inst_contrRoot_cut_z
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_05.hex_ff.Thm_ThreeFlow_Inst_z_not_mem_of
public import Theorems.hex_35.hex_74.Thm_ThreeFlow_bd_congr_at
public import Theorems.hex_a6.hex_6d.Thm_ThreeFlow_contrM_bd_of_not_mem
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
    (hg0 : ∀ e ∈ I.M.act, ¬ Inside I.M A e → g e ≠ 0) (hgD : ∀ e ∈ I.M.cut {I.z}, g e = I.D e)
    (hgb : ∀ v, v ∉ A → I.M.bd g v = I.β v) {f2 : E → ZMod 3}
    (hf2 : (I.contrRoot A g).Solvable' f2) : I.Solvable := by
  obtain ⟨hf0, hfD, hfb⟩ := hf2
  have hz := z_not_mem_of hAW
  let f : E → ZMod 3 := fun e => if Inside I.M A e then f2 e else g e
  refine ⟨f, fun e he => ?_, fun e he => ?_, ?_⟩
  · by_cases hin : Inside I.M A e
    · simp only [f, hin, if_true]
      refine hf0 e ((mem_contrM_act I.M).mpr ⟨he, fun h => ?_⟩)
      exact (mem_sdiff.mp h.1).2 hin.1
    · simp only [f, hin, if_false]
      exact hg0 e he hin
  · have hin : ¬ Inside I.M A e := by
      rintro ⟨h1, h2⟩
      rw [MG.mem_cut] at he
      simp only [mem_singleton] at he
      rcases he.2 with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact hz (h3 ▸ h1)
      · exact hz (h3 ▸ h2)
    simp only [f, hin, if_false]
    exact hgD e he
  · funext v
    by_cases hv : v ∈ A
    · have hvC : v ∉ I.S \ A := fun h => (mem_sdiff.mp h).2 hv
      have h1 : I.M.bd f v = I.M.bd f2 v := by
        refine bd_congr_at I.M fun e he => ?_
        by_cases hin : Inside I.M A e
        · simp [f, hin]
        · simp only [f, hin, if_false]
          refine (hfD e ?_).symm
          change e ∈ (I.contrRoot A g).M.cut {I.z}
          rw [contrRoot_cut_z hI hAW, MG.mem_cut]
          rw [MG.mem_cut] at he
          obtain ⟨hea, hcr⟩ := he
          obtain ⟨hs, ht⟩ := hI.ends e hea
          simp only [mem_singleton] at hcr
          refine ⟨hea, ?_⟩
          simp only [mem_sdiff]
          rcases hcr with ⟨h1, -⟩ | ⟨-, h1⟩
          · subst h1
            have : I.M.tgt e ∉ A := fun h => hin ⟨hv, h⟩
            exact Or.inr ⟨fun h => h.2 hv, ht, this⟩
          · subst h1
            have : I.M.src e ∉ A := fun h => hin ⟨h, hv⟩
            exact Or.inl ⟨⟨hs, this⟩, fun h => h.2 hv⟩
      rw [h1]
      have := congrFun hfb v
      change (contrM I.M (I.S \ A) I.z).bd f2 v = _ at this
      rw [contrM_bd_of_not_mem I.M (z_mem_compl hI hAW) f2 hvC] at this
      rw [this]
      have hvz : v ≠ I.z := fun h => hz (h ▸ hv)
      simp [contrRoot, hvz, hv]
    · rw [← hgb v hv]
      refine bd_congr_at I.M fun e he => ?_
      have hin : ¬ Inside I.M A e := by
        rintro ⟨h1, h2⟩
        rw [MG.mem_cut] at he
        simp only [mem_singleton] at he
        rcases he.2 with ⟨h3, -⟩ | ⟨-, h3⟩
        · exact hv (h3 ▸ h1)
        · exact hv (h3 ▸ h2)
      simp [f, hin]
end ThreeFlow.Inst
