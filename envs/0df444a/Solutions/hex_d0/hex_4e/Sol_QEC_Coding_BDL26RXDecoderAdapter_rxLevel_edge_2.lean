-- Prove2me | solution 2 for QEC.Coding.BDL26RXDecoderAdapter.rxLevel_edge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:22:18.476622+00:00
-- url     : https://prove2.me/submissions/0c9c7ea8-dc25-4847-8c52-9d3a30fa92cb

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
