-- Prove2me | solution 1 for ThreeFlow.agreeOff_delE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:07:53.039694+00:00
-- url     : https://prove2.me/submissions/36aa809b-e092-42b6-addb-cf022b3bcffd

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
theorem _root_.solution (M : MG V E) (e : E) : AgreeOff M (delE M e) {e} := by
  intro e' he'
  rw [mem_singleton] at he'
  simp [delE, he']
end ThreeFlow
