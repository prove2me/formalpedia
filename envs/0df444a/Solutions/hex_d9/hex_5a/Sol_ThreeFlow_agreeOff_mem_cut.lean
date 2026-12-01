-- Prove2me | solution 1 for ThreeFlow.agreeOff_mem_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:31:31.564129+00:00
-- url     : https://prove2.me/submissions/fdbab4c8-c260-4e52-b289-21297d9ce06f

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_12.hex_a3.Thm_ThreeFlow_cut_sdiff_eq_of_agreeOff


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M M' : MG V E} {F : Finset E} (h : AgreeOff M M' F) (A : Finset V)
    {e : E} (he : e ∉ F) : e ∈ M.cut A ↔ e ∈ M'.cut A := by
  have := cut_sdiff_eq_of_agreeOff h A
  constructor
  · intro h'
    have : e ∈ (M.cut A) \ F := mem_sdiff.mpr ⟨h', he⟩
    rw [cut_sdiff_eq_of_agreeOff h A] at this
    exact (mem_sdiff.mp this).1
  · intro h'
    have : e ∈ (M'.cut A) \ F := mem_sdiff.mpr ⟨h', he⟩
    rw [← cut_sdiff_eq_of_agreeOff h A] at this
    exact (mem_sdiff.mp this).1
end ThreeFlow
