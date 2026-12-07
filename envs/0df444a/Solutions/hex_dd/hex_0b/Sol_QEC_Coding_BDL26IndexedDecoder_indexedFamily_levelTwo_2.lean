-- Prove2me | solution 2 for QEC.Coding.BDL26IndexedDecoder.indexedFamily_levelTwo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:49.7936+00:00
-- url     : https://prove2.me/submissions/3ead2e97-33b9-4214-8aaa-6a56264ae452

import Definitions.hex_27.hex_73.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoder
import Definitions.hex_87.hex_ae.Def_QEC_Coding_FiniteAlternatingConstruction_IndexedDecoder
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26IndexedDecoder
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26ReplacementCochainMaps BDL26RZLocalReplacement BDL26RXLocalReplacement
open BDL26RZMap1CoordinateBridge
open MultiscaleDecoder BDL26AlternatingCochain
open scoped Classical
universe u
theorem solution (S : OddScale) :
    indexedFamily S 2 = BDL26LevelTwoDecoder.decoderFamily S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
