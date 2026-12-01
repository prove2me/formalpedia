-- Prove2me | solution 1 for ThreeFlow.mem_cut_iff_crosses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:03:20.01134+00:00
-- url     : https://prove2.me/submissions/0eae5d28-a7cd-4011-9074-02a4807a4309

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M : MG V E} {A : Finset V} {e : E} : e ∈ M.cut A ↔ Crosses M A e :=
  MG.mem_cut
end ThreeFlow
