-- Prove2me | solution 1 for SquareMaximality.Dual.rectangleDual_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:30:26.720991+00:00
-- url     : https://prove2.me/submissions/4ed3484f-d9fb-4dd1-9db5-35ac20a51936

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Theorems.hex_b0.hex_74.Thm_SquareMaximality_Dual_rectangleDual_boundedFace_reachable_exterior
import Theorems.hex_69.hex_fb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_connected_iff_toSimpleGraph_connected


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {r s : ℕ} (_hr : 2 ≤ r) (hs : 2 ≤ s) :
    (rectangleDual r s).Connected := by
  rw [LabeledMultigraph.connected_iff_toSimpleGraph_connected,
    SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, ?_⟩
  intro w
  cases w with
  | none => exact SimpleGraph.Reachable.refl none
  | some f => exact (rectangleDual_boundedFace_reachable_exterior hs f).symm
end SquareMaximality.Dual
