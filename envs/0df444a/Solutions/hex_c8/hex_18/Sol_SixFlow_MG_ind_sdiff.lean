-- Prove2me | solution 1 for SixFlow.MG.ind_sdiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:00:15.824047+00:00
-- url     : https://prove2.me/submissions/b5b64966-9a8b-415f-95c3-c51e29d8b0f4

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG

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
theorem _root_.solution {F G : Finset E} (h : G ⊆ F) (a : A) :
    ind (F \ G) a = ind F a - ind G a := by
  funext e
  simp only [ind, Pi.sub_apply, mem_sdiff]
  by_cases hG : e ∈ G
  · simp [hG, h hG]
  · simp [hG]
end SixFlow.MG
