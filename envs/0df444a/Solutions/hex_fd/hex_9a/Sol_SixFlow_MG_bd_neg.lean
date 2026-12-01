-- Prove2me | solution 1 for SixFlow.MG.bd_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:00.885135+00:00
-- url     : https://prove2.me/submissions/ea53d5ff-871f-457b-91d7-59811bdbdb40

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
theorem _root_.solution (f : E → A) : M.bd (-f) = -M.bd f := by
  funext v
  simp only [bd, Pi.neg_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> abel
end SixFlow.MG
