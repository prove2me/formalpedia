-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell547V2.graph_checked
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T04:59:44.741063+00:00
-- url     : https://prove2.me/submissions/b0e65502-b31f-4a35-98bc-12d0a72d4a2e

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_e2.hex_bf.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell547V2FinalV2
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell547V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell547V2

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


private theorem upload_chunk_000 :
    checkFrom inputs.toList [] ((nodes.drop 0).take 32) = true := by
  decide +kernel


private theorem upload_chunk_001 :
    checkFrom inputs.toList ((nodes.take 32).map Node.bounds) ((nodes.drop 32).take 32) = true := by
  decide +kernel


private theorem upload_chunk_002 :
    checkFrom inputs.toList ((nodes.take 64).map Node.bounds) ((nodes.drop 64).take 32) = true := by
  decide +kernel


private theorem upload_chunk_003 :
    checkFrom inputs.toList ((nodes.take 96).map Node.bounds) ((nodes.drop 96).take 32) = true := by
  decide +kernel


private theorem upload_chunk_004 :
    checkFrom inputs.toList ((nodes.take 128).map Node.bounds) ((nodes.drop 128).take 32) = true := by
  decide +kernel


private theorem upload_chunk_005 :
    checkFrom inputs.toList ((nodes.take 160).map Node.bounds) ((nodes.drop 160).take 32) = true := by
  decide +kernel


private theorem upload_chunk_006 :
    checkFrom inputs.toList ((nodes.take 192).map Node.bounds) ((nodes.drop 192).take 32) = true := by
  decide +kernel


private theorem upload_chunk_007 :
    checkFrom inputs.toList ((nodes.take 224).map Node.bounds) ((nodes.drop 224).take 32) = true := by
  decide +kernel


private theorem upload_chunk_008 :
    checkFrom inputs.toList ((nodes.take 256).map Node.bounds) ((nodes.drop 256).take 32) = true := by
  decide +kernel


private theorem upload_chunk_009 :
    checkFrom inputs.toList ((nodes.take 288).map Node.bounds) ((nodes.drop 288).take 32) = true := by
  decide +kernel


private theorem upload_chunk_010 :
    checkFrom inputs.toList ((nodes.take 320).map Node.bounds) ((nodes.drop 320).take 32) = true := by
  decide +kernel


private theorem upload_chunk_011 :
    checkFrom inputs.toList ((nodes.take 352).map Node.bounds) ((nodes.drop 352).take 32) = true := by
  decide +kernel


private theorem upload_chunk_012 :
    checkFrom inputs.toList ((nodes.take 384).map Node.bounds) ((nodes.drop 384).take 32) = true := by
  decide +kernel


private theorem upload_chunk_013 :
    checkFrom inputs.toList ((nodes.take 416).map Node.bounds) ((nodes.drop 416).take 32) = true := by
  decide +kernel


private theorem upload_chunk_014 :
    checkFrom inputs.toList ((nodes.take 448).map Node.bounds) ((nodes.drop 448).take 32) = true := by
  decide +kernel


private theorem upload_chunk_015 :
    checkFrom inputs.toList ((nodes.take 480).map Node.bounds) ((nodes.drop 480).take 32) = true := by
  decide +kernel


private theorem upload_chunk_016 :
    checkFrom inputs.toList ((nodes.take 512).map Node.bounds) ((nodes.drop 512).take 32) = true := by
  decide +kernel


private theorem upload_chunk_017 :
    checkFrom inputs.toList ((nodes.take 544).map Node.bounds) ((nodes.drop 544).take 32) = true := by
  decide +kernel


private theorem upload_chunk_018 :
    checkFrom inputs.toList ((nodes.take 576).map Node.bounds) ((nodes.drop 576).take 32) = true := by
  decide +kernel


private theorem upload_chunk_019 :
    checkFrom inputs.toList ((nodes.take 608).map Node.bounds) ((nodes.drop 608).take 32) = true := by
  decide +kernel


private theorem upload_chunk_020 :
    checkFrom inputs.toList ((nodes.take 640).map Node.bounds) ((nodes.drop 640).take 32) = true := by
  decide +kernel


private theorem upload_chunk_021 :
    checkFrom inputs.toList ((nodes.take 672).map Node.bounds) ((nodes.drop 672).take 32) = true := by
  decide +kernel


private theorem upload_chunk_022 :
    checkFrom inputs.toList ((nodes.take 704).map Node.bounds) ((nodes.drop 704).take 32) = true := by
  decide +kernel


private theorem upload_chunk_023 :
    checkFrom inputs.toList ((nodes.take 736).map Node.bounds) ((nodes.drop 736).take 32) = true := by
  decide +kernel


private theorem upload_chunk_024 :
    checkFrom inputs.toList ((nodes.take 768).map Node.bounds) ((nodes.drop 768).take 32) = true := by
  decide +kernel


private theorem upload_chunk_025 :
    checkFrom inputs.toList ((nodes.take 800).map Node.bounds) (nodes.drop 800) = true := by
  decide +kernel


private theorem upload_nodes_checked : checkFrom inputs.toList [] nodes = true := by
  change checkFrom inputs.toList [] ((((nodes.drop 0).take 32) ++ (((nodes.drop 32).take 32) ++ (((nodes.drop 64).take 32) ++ (((nodes.drop 96).take 32) ++ (((nodes.drop 128).take 32) ++ (((nodes.drop 160).take 32) ++ (((nodes.drop 192).take 32) ++ (((nodes.drop 224).take 32) ++ (((nodes.drop 256).take 32) ++ (((nodes.drop 288).take 32) ++ (((nodes.drop 320).take 32) ++ (((nodes.drop 352).take 32) ++ (((nodes.drop 384).take 32) ++ (((nodes.drop 416).take 32) ++ (((nodes.drop 448).take 32) ++ (((nodes.drop 480).take 32) ++ (((nodes.drop 512).take 32) ++ (((nodes.drop 544).take 32) ++ (((nodes.drop 576).take 32) ++ (((nodes.drop 608).take 32) ++ (((nodes.drop 640).take 32) ++ (((nodes.drop 672).take 32) ++ (((nodes.drop 704).take 32) ++ (((nodes.drop 736).take 32) ++ (((nodes.drop 768).take 32) ++ (nodes.drop 800))))))))))))))))))))))))))) = true
  simp only [upload_checkFrom_append, Bool.and_eq_true_iff]
  exact ⟨upload_chunk_000, ⟨upload_chunk_001, ⟨upload_chunk_002, ⟨upload_chunk_003, ⟨upload_chunk_004, ⟨upload_chunk_005, ⟨upload_chunk_006, ⟨upload_chunk_007, ⟨upload_chunk_008, ⟨upload_chunk_009, ⟨upload_chunk_010, ⟨upload_chunk_011, ⟨upload_chunk_012, ⟨upload_chunk_013, ⟨upload_chunk_014, ⟨upload_chunk_015, ⟨upload_chunk_016, ⟨upload_chunk_017, ⟨upload_chunk_018, ⟨upload_chunk_019, ⟨upload_chunk_020, ⟨upload_chunk_021, ⟨upload_chunk_022, ⟨upload_chunk_023, ⟨upload_chunk_024, upload_chunk_025⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩


private theorem upload_inputs_checked : inputs.toList.all validCheck = true := by
  decide +kernel
private theorem upload_guards_checked :
    guards.all (checkGuard (nodes.map Node.bounds)) = true := by
  decide +kernel
private theorem upload_graph_checked : graphCheck inputs.toList nodes guards = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨upload_inputs_checked,
    upload_nodes_checked⟩, upload_guards_checked⟩


end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell547V2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem solution : indexedGraphCheck inputs nodes guards = true := by
  exact (indexedGraphCheck_eq inputs nodes guards).trans upload_graph_checked

