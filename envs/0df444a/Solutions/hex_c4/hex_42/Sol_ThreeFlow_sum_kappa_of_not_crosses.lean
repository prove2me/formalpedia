-- Prove2me | solution 1 for ThreeFlow.sum_kappa_of_not_crosses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:08:13.579578+00:00
-- url     : https://prove2.me/submissions/17ae4b27-33fd-4c42-b2b5-ee9fc32dedf4

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_d0.hex_5d.Thm_ThreeFlow_sum_kappa

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M : MG V E} {A : Finset V} {e : E} (h : ¬ Crosses M A e)
    (g : E → ZMod 3) : ∑ v ∈ A, kappa M g v e = 0 := by
  rw [sum_kappa]
  unfold Crosses at h
  split_ifs <;> simp_all
end ThreeFlow
