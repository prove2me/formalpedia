-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell601V2.CertificateParts.graph_checked_2
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T07:03:12.308356+00:00
-- url     : https://prove2.me/submissions/f0aafd48-8a34-433a-a731-8753c634897a

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_52.hex_a2.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell601V2FinalV3
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Theorems.hex_69.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_Indexed_indexedGraphCheck_eq

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell601V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell601V2.CertificateParts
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


private theorem upload_chunk_000 : checkFrom inputs.toList ((nodes.take 768).map Node.bounds) ((nodes.drop 768).take 32) = true := by
  decide +kernel


private theorem upload_chunk_001 : checkFrom inputs.toList ((nodes.take 800).map Node.bounds) ((nodes.drop 800).take 32) = true := by
  decide +kernel


private theorem upload_chunk_002 : checkFrom inputs.toList ((nodes.take 832).map Node.bounds) ((nodes.drop 832).take 32) = true := by
  decide +kernel


private theorem upload_chunk_003 : checkFrom inputs.toList ((nodes.take 864).map Node.bounds) ((nodes.drop 864).take 32) = true := by
  decide +kernel


private theorem upload_chunk_004 : checkFrom inputs.toList ((nodes.take 896).map Node.bounds) ((nodes.drop 896).take 32) = true := by
  decide +kernel


private theorem upload_chunk_005 : checkFrom inputs.toList ((nodes.take 928).map Node.bounds) ((nodes.drop 928).take 32) = true := by
  decide +kernel


private theorem upload_chunk_006 : checkFrom inputs.toList ((nodes.take 960).map Node.bounds) ((nodes.drop 960).take 32) = true := by
  decide +kernel


private theorem upload_chunk_007 : checkFrom inputs.toList ((nodes.take 992).map Node.bounds) ((nodes.drop 992).take 32) = true := by
  decide +kernel


private theorem upload_chunk_008 : checkFrom inputs.toList ((nodes.take 1024).map Node.bounds) ((nodes.drop 1024).take 32) = true := by
  decide +kernel


private theorem upload_chunk_009 : checkFrom inputs.toList ((nodes.take 1056).map Node.bounds) (nodes.drop 1056) = true := by
  decide +kernel


private theorem upload_component : checkFrom inputs.toList ((nodes.take 768).map Node.bounds) (nodes.drop 768) = true := by
  change checkFrom inputs.toList ((nodes.take 768).map Node.bounds) ((((nodes.drop 768).take 32) ++ (((nodes.drop 800).take 32) ++ (((nodes.drop 832).take 32) ++ (((nodes.drop 864).take 32) ++ (((nodes.drop 896).take 32) ++ (((nodes.drop 928).take 32) ++ (((nodes.drop 960).take 32) ++ (((nodes.drop 992).take 32) ++ (((nodes.drop 1024).take 32) ++ (nodes.drop 1056))))))))))) = true
  simp only [upload_checkFrom_append, Bool.and_eq_true_iff]
  exact ⟨upload_chunk_000, ⟨upload_chunk_001, ⟨upload_chunk_002, ⟨upload_chunk_003, ⟨upload_chunk_004, ⟨upload_chunk_005, ⟨upload_chunk_006, ⟨upload_chunk_007, ⟨upload_chunk_008, upload_chunk_009⟩⟩⟩⟩⟩⟩⟩⟩⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell601V2.CertificateParts
theorem solution : checkFrom inputs.toList ((nodes.take 768).map Node.bounds) (nodes.drop 768) = true := by
  exact HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell601V2.CertificateParts.upload_component
