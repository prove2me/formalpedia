-- Prove2me | solution 2 for QEC.Coding.BDL26LevelTwoCode.levelTwoState_eq_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:33:08.756917+00:00
-- url     : https://prove2.me/submissions/146cb0df-2975-455f-bab0-760849b709c2

import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_2a.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoCode
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26LevelTwoCode
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26DecodingGraph BDL26QuantitativeBounds
open scoped BigOperators
theorem solution (S : OddScale) :
    levelTwoState S = rzState S (rxState S baseState) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
