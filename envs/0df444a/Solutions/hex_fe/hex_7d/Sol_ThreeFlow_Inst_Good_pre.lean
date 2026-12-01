-- Prove2me | solution 1 for ThreeFlow.Inst.Good.pre
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:32.450454+00:00
-- url     : https://prove2.me/submissions/9a08417c-3583-49af-b7f6-3d3ff8242bee

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
open ThreeFlow.Inst
variable {V E : Type*} [Fintype V]
namespace ThreeFlow.Inst
namespace Good
theorem _root_.solution {I : Inst V E} (h : I.Good) : I.Pre :=
  ⟨h.z_mem, h.ends, h.β_out, h.sum_β, h.D_ne, h.D_bd⟩
end Good
end ThreeFlow.Inst
