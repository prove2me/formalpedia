-- Prove2me | solution 1 for ThreeFlow.bd_delE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:09:41.025144+00:00
-- url     : https://prove2.me/submissions/57420981-e9c1-4564-85f7-4b50a9b0de41

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_fe.hex_36.Thm_ThreeFlow_agreeOff_delE
public import Theorems.hex_96.hex_fa.Thm_ThreeFlow_bd_modify


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (e : E) (g : E → ZMod 3) (v : V) :
    (delE M e).bd g v + kappa M g v e = M.bd g v := by
  have h := bd_modify (agreeOff_delE M e) g v
  rw [sum_singleton, sum_singleton] at h
  have : kappa (delE M e) g v e = 0 := by simp [kappa, delE]
  rw [h, this, add_zero]
end ThreeFlow
