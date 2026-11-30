-- Prove2me | solution 1 for FFactor.lab_eq_of_adj_inl_inr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T06:04:34.471793+00:00
-- url     : https://prove2.me/submissions/c7b65898-a1b4-4dea-a3f0-d696ae298234

module
public import Mathlib
public import Definitions.hex_60.hex_47.Def_FFactorLib_FFactorComp
public import Definitions.hex_e1.hex_1b.Def_FFactorLib_FFactorGadget
public import Definitions.hex_8a.hex_07.Def_FFactorLib_FFactorSuff
public import Theorems.hex_4c.hex_ea.Thm_FFactor_home_inl
public import Theorems.hex_44.hex_51.Thm_FFactor_home_inr
public import Theorems.hex_9c.hex_ae.Thm_FFactor_lab_eq_of_home_eq
public import Theorems.hex_9f.hex_da.Thm_FFactor_fst_notMem_S_of_notMem
public import Theorems.hex_f9.hex_64.Thm_FFactor_notMem_T_of_inner_notMem
public import Theorems.hex_5f.hex_76.Thm_FFactor_gadget_adj_inl_inl
public import Theorems.hex_bb.hex_59.Thm_FFactor_gadget_adj_inl_inr
public import Theorems.hex_aa.hex_65.Thm_FFactor_gadget_adj_inr_inl
public import Theorems.hex_99.hex_0c.Thm_FFactor_gadget_adj_inr_inr
public import Theorems.hex_9c.hex_6d.Thm_FFactor_mem_del_verts
attribute [local simp] FFactor.gadget_adj_inl_inl
attribute [local simp] FFactor.gadget_adj_inl_inr
attribute [local simp] FFactor.gadget_adj_inr_inl
attribute [local simp] FFactor.gadget_adj_inr_inr
attribute [local simp] FFactor.mem_del_verts


attribute [local simp] FFactor.home_inl
attribute [local simp] FFactor.home_inr

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph Classical
open FFactor
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
variable [DecidableEq V] {U : Set (GV G f)}
namespace FFactor
theorem _root_.solution {d : G.Dart} {p : Σ v : V, Fin (G.degree v - f v)}
    (ha : (.inl d : GV G f) ∉ U) (hb : (.inr p : GV G f) ∉ U) (hadj : d.fst = p.1) :
    lab G f U (.inl d) = lab G f U (.inr p) := by
  obtain ⟨v, i⟩ := p
  simp only at hadj
  subst hadj
  have hT := notMem_T_of_inner_notMem hb
  have hS := fst_notMem_S_of_notMem ha
  apply lab_eq_of_home_eq
  · simp [hT]
  · simp [hT, hS]
end FFactor
