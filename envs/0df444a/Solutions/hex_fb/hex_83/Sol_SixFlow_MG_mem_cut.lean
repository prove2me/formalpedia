-- Prove2me | solution 1 for SixFlow.MG.mem_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:59:02.944186+00:00
-- url     : https://prove2.me/submissions/128503a8-c0de-4f3a-862d-ee94202b77fa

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
theorem _root_.solution {S : Finset V} {e : E} :
    e ∈ M.cut S ↔ e ∈ M.act ∧ ((M.src e ∈ S ∧ M.tgt e ∉ S) ∨ (M.src e ∉ S ∧ M.tgt e ∈ S)) := by
  simp [cut]
end SixFlow.MG
