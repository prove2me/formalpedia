-- Prove2me | solution 1 for SixFlow.MG.mem_of_reachable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:46.385024+00:00
-- url     : https://prove2.me/submissions/60aa18f7-378f-4674-a43e-278bd0f2a12e

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_87.hex_21.Thm_SixFlow_MG_mem_ins
public import Theorems.hex_5e.hex_f4.Thm_SixFlow_MG_shadow_adj

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution {Q : Finset E} {T : Finset V} (hQ : Q ⊆ M.ins T) {a b : V}
    (ha : a ∈ T) (h : (M.shadow Q).Reachable a b) : b ∈ T := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hadj p ih =>
    apply ih
    rw [shadow_adj] at hadj
    obtain ⟨⟨e, he, he'⟩, -⟩ := hadj
    have := mem_ins.mp (hQ he)
    rcases Sym2.eq_iff.mp he' with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2 ▸ this.2.2
    · exact h1 ▸ this.2.1
end SixFlow.MG
