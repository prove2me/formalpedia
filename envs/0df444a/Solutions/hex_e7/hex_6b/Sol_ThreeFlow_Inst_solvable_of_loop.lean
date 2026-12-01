-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_loop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:12:31.156276+00:00
-- url     : https://prove2.me/submissions/adcb48e3-cdf8-4c8a-a333-8e0ba26b1160

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_c4.hex_42.Thm_ThreeFlow_sum_kappa_of_not_crosses
public import Theorems.hex_7b.hex_e1.Thm_ThreeFlow_chi_eq_zero
public import Theorems.hex_bf.hex_36.Thm_ThreeFlow_Inst_delete_good
public import Theorems.hex_dc.hex_92.Thm_ThreeFlow_Inst_delete_measure
public import Theorems.hex_9e.hex_af.Thm_ThreeFlow_Inst_solvable_of_delete
public import Theorems.hex_eb.hex_4e.Thm_ThreeFlow_mem_cut_iff_crosses


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution {I : Inst V E} (ih : I.IH) (hI : I.Good) {e : E} (he : e ∈ I.M.act)
    (hloop : I.M.src e = I.M.tgt e) : I.Solvable := by
  have hnc : ∀ A : Finset V, ¬ Crosses I.M A e := by
    intro A h
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hloop ▸ h1)
    · exact h1 (hloop ▸ h2)
  have hsD : e ∈ I.M.cut {I.z} → (1 : ZMod 3) = I.D e :=
    fun h => absurd (mem_cut_iff_crosses.mp h) (hnc _)
  refine solvable_of_delete one_ne_zero hsD (ih _ (delete_good hI one_ne_zero hsD ?_)
    (delete_measure hI he 1))
  intro A hA hne hW
  rw [chi_eq_zero (hnc A), sum_kappa_of_not_crosses (hnc A), sub_zero, Nat.sub_zero]
  exact hI.cuts A hA hne hW
end ThreeFlow.Inst
