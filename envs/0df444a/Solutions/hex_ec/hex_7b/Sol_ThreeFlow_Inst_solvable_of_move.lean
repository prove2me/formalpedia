-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_move
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:23:01.534246+00:00
-- url     : https://prove2.me/submissions/d4780a3d-2dd1-4706-b70a-4fce93b135cc

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Theorems.hex_51.hex_5b.Thm_ThreeFlow_exists_good_removal
public import Theorems.hex_ce.hex_fa.Thm_ThreeFlow_Inst_move_good
public import Theorems.hex_7d.hex_73.Thm_ThreeFlow_Inst_move_measure
public import Theorems.hex_72.hex_34.Thm_ThreeFlow_Inst_solvable_of_move_solvable
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_ca.hex_78.Thm_ThreeFlow_kappa_eq_mul
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z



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
theorem _root_.solution {I : Inst V E} (ih : I.IH) (hI : I.Good) (hR : I.NoTight)
    (hdef : Deficient (I.d {I.z}) (I.β I.z)) {e : E} {u v : V} (h : EdgeUV I e u v)
    (hu : u ∈ I.W) (h40 : ¬ (I.d {u} = 4 ∧ I.β u = 0)) : I.Solvable := by
  have hcu : CutOK (I.d {u}) (I.β u) := by
    simpa [bs] using hI.cuts {u} (singleton_subset_iff.mpr hu) (singleton_nonempty u) (by
      intro hW
      have hvW : v ∈ I.W := mem_W.mpr ⟨h.hv, by
        rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 ▸ (hI.ends e h.act).2
        · exact h1 ▸ (hI.ends e h.act).1⟩
      rw [← hW, mem_singleton] at hvW
      exact h.ne hvW.symm)
  obtain ⟨c, hc, hcut⟩ := exists_good_removal hcu h40
  have hk1 : kappa I.M (fun _ => (1 : ZMod 3)) u e = 1 ∨
      kappa I.M (fun _ => (1 : ZMod 3)) u e = -1 := by
    rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      simp [kappa, h.act, h1, h2, h.ne, h.ne.symm]
    · left
      simp [kappa, h.act, h1, h2, h.ne, h.ne.symm]
  obtain ⟨s, hs, hks⟩ : ∃ s : ZMod 3, s ≠ 0 ∧ kappa I.M (fun _ => s) u e = c := by
    rcases hk1 with hk | hk
    · exact ⟨c, hc, by rw [kappa_eq_mul, hk, one_mul]⟩
    · exact ⟨-c, neg_ne_zero.mpr hc, by rw [kappa_eq_mul, hk]; ring⟩
  refine solvable_of_move_solvable h (ih _ (move_good hI hR h hs hdef ?_) (move_measure h hdef))
  rwa [hks]
end ThreeFlow.Inst
