-- Prove2me | solution 1 for ThreeFlow.sum_kappa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:07:33.380707+00:00
-- url     : https://prove2.me/submissions/bc1cebd5-52d5-4d7c-ad3a-3cd06ffbbe7d

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (g : E → ZMod 3) (A : Finset V) (e : E) :
    ∑ v ∈ A, kappa M g v e =
      if e ∈ M.act then (if M.tgt e ∈ A then g e else 0) - (if M.src e ∈ A then g e else 0)
      else 0 := by
  unfold kappa
  by_cases he : e ∈ M.act
  · simp only [he, if_true, sum_sub_distrib]
    rw [sum_ite_eq, sum_ite_eq]
  · simp [he]
end ThreeFlow
