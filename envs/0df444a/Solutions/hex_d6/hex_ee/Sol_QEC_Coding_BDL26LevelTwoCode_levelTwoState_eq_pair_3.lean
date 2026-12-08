-- Prove2me | solution 3 for QEC.Coding.BDL26LevelTwoCode.levelTwoState_eq_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:51.747858+00:00
-- url     : https://prove2.me/submissions/449f648b-fcd0-42ff-add8-272ec09513db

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
  | (try unfold levelTwoState; try unfold rzState; try unfold rxState; first | rfl | ring | abel | norm_num | simp_all | grind)
