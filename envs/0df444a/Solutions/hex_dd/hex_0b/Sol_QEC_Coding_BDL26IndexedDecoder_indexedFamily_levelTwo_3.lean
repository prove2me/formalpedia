-- Prove2me | solution 3 for QEC.Coding.BDL26IndexedDecoder.indexedFamily_levelTwo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:08:32.094739+00:00
-- url     : https://prove2.me/submissions/ed221cc4-12f2-4c9f-9bed-5a6655479bdb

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
  | (try unfold indexedFamily; try unfold BDL26LevelTwoDecoder.decoderFamily; first | rfl | ring | abel | norm_num | simp_all | grind)
