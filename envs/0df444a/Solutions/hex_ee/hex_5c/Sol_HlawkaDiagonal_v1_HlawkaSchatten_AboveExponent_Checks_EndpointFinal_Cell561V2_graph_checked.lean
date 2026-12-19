-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell561V2.graph_checked
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T06:22:15.044924+00:00
-- url     : https://prove2.me/submissions/70f414fc-8ce4-422c-99cb-0f0c4b3b74d0

import Theorems.hex_ed.hex_41.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell561V2_CertificateParts_graph_checked_0
import Theorems.hex_dd.hex_61.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell561V2_CertificateParts_graph_checked_1
import Theorems.hex_cb.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_Cell561V2_CertificateParts_graph_checked_2
import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_5f.hex_4d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell561V2FinalV2
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell561V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell561V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem upload_checkFrom_append (I B : List RatBounds) (xs ys : List Node) :
    checkFrom I B (xs ++ ys) =
      (checkFrom I B xs && checkFrom I (B ++ xs.map Node.bounds) ys) := by
  induction xs generalizing B with
  | nil => simp only [List.nil_append, List.map_nil, List.append_nil, checkFrom, Bool.true_and]
  | cons x xs ih =>
      simp only [List.cons_append, checkFrom, ih, List.map_cons,
        List.append_assoc, List.nil_append, Bool.and_assoc]

private theorem upload_nodes_checked : checkFrom inputs.toList [] nodes = true := by
  change checkFrom inputs.toList [] ((((nodes.drop 0).take 288) ++ (((nodes.drop 288).take 288) ++ (nodes.drop 576)))) = true
  simp only [upload_checkFrom_append, Bool.and_eq_true_iff]
  exact ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell561V2.CertificateParts.graph_checked_0, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell561V2.CertificateParts.graph_checked_1, HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell561V2.CertificateParts.graph_checked_2⟩⟩
private theorem upload_inputs_checked : inputs.toList.all validCheck = true := by
  decide +kernel
private theorem upload_guards_checked : guards.all (checkGuard (nodes.map Node.bounds)) = true := by
  decide +kernel
private theorem upload_graph_checked : graphCheck inputs.toList nodes guards = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨upload_inputs_checked,
    upload_nodes_checked⟩, upload_guards_checked⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell561V2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem solution : indexedGraphCheck inputs nodes guards = true := by
  exact (indexedGraphCheck_eq inputs nodes guards).trans HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell561V2.upload_graph_checked
