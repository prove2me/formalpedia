-- Prove2me | solution 3 for QEC.Coding.BDL26RXDecoderAdapter.rxLevel_edge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:58.350675+00:00
-- url     : https://prove2.me/submissions/aa323be5-b46f-4a83-af6f-3dcaf4f0eb1f

import Definitions.hex_bc.hex_a7.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Flow
import Definitions.hex_e5.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Graph
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXStagedRestriction
open BDL26DecodingGraph MultiscaleDecoder
open scoped Classical BigOperators
theorem solution (P : TannerSquarePresentation) (u v) :
    (rxLevel P).graph.edge u v = (tannerLevel P).graph.edge (vertexEquiv P u) (vertexEquiv P v) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rxLevel; try unfold graph.edge; try unfold tannerLevel; first | rfl | ring | abel | norm_num | simp_all | grind)
