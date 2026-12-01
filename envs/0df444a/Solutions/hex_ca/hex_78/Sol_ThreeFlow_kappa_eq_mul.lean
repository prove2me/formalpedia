-- Prove2me | solution 1 for ThreeFlow.kappa_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:13:54.100588+00:00
-- url     : https://prove2.me/submissions/32b723fd-b5e5-46b6-a15c-e431b67b35f2

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (g : E → ZMod 3) (v : V) (e : E) :
    kappa M g v e = kappa M (fun _ => 1) v e * g e := by
  unfold kappa
  split_ifs <;> ring
end ThreeFlow
