-- Prove2me | solution 1 for SixFlow.MG.zmod2_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:10.953995+00:00
-- url     : https://prove2.me/submissions/aa954751-5b5c-4ee1-b7f7-8461ec0cc4ad

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_33.hex_9c.Thm_SixFlow_MG_zmod2_neg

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
theorem _root_.solution (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg]
end SixFlow.MG
