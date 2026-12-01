-- Prove2me | solution 1 for SixFlow.MG.bd_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:04.366659+00:00
-- url     : https://prove2.me/submissions/885a78b6-8fb1-4555-a515-9b9878131537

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
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → E → A) (v : V) :
    M.bd (fun e => ∑ i ∈ s, f i e) v = ∑ i ∈ s, M.bd (f i) v := by
  simp only [bd]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_sub_distrib]
  split_ifs <;> simp
end SixFlow.MG
