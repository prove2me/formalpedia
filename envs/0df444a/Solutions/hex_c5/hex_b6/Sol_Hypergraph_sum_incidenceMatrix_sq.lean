-- Prove2me | solution 1 for Hypergraph.sum_incidenceMatrix_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:56:50.483481+00:00
-- url     : https://prove2.me/submissions/00ff5d7b-1db9-45d0-bcf9-a3153a0df59e

module
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Definitions.hex_ae.hex_4c.Def_Komlos_BeckFiala
public import Theorems.hex_37.hex_e5.Thm_Hypergraph_incidenceMatrix_apply
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_ab.hex_5f.Thm_Komlos_cubeP_neg
public import Theorems.hex_57.hex_b0.Thm_Komlos_gridEmb_apply
public import Theorems.hex_fd.hex_9c.Thm_Komlos_gridF_neg
public import Theorems.hex_e5.hex_17.Thm_Komlos_push_apply
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.cubeP_apply
attribute [local simp] Komlos.cubeP_neg
attribute [local simp] Komlos.gridEmb_apply
attribute [local simp] Komlos.gridF_neg
attribute [local simp] Komlos.push_apply
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero



set_option autoImplicit true
@[expose] public section
public section
open Hypergraph
open Komlos Finset
variable {α : Type*} {H : Hypergraph α}
namespace Hypergraph
theorem _root_.solution (hV : V(H).Finite) (x : hV.toFinset) :
    ∑ e, H.incidenceMatrix hV e x ^ 2 = {e ∈ E(H) | (x : α) ∈ e}.ncard := by
  classical
  calc ∑ e, H.incidenceMatrix hV e x ^ 2
      = ∑ e ∈ (edgeSet_finite hV).toFinset, if (x : α) ∈ e then (1 : ℝ) else 0 := by
        refine Eq.trans ?_ (sum_coe_sort _ _)
        congr with e
        simp [incidenceMatrix_apply]
    _ = {e ∈ E(H) | (x : α) ∈ e}.ncard := by
        rw [sum_boole, ← Set.ncard_coe_finset, coe_filter]
        simp
end Hypergraph
