-- Prove2me | solution 3 for MazurProof.RationalPointsN25QuotientSmallThreeSemantic.f27Operations_eq_field
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:44.577313+00:00
-- url     : https://prove2.me/submissions/00edfbe8-a2ff-4f0d-8707-ec4df27b631b

import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_40.hex_77.Def_N25_ExplicitSmallThreeFields
import Definitions.hex_0f.hex_10.Def_N25_ExplicitKummerThreeProjective
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Definitions.hex_4d.hex_07.Def_N25_ExplicitSmallThreeSemantic

open MazurProof
open MazurProof.RationalPointsN25QuotientSmallThreeSemantic
open MazurProof.RationalPointsN25QuotientWeil
open MazurProof.RationalPointsN25QuotientF2
open MazurProof.RationalPointsN25QuotientWeilThree
open MazurProof.RationalPointsN25QuotientWeilThreeLinear
open MazurProof.RationalPointsN25QuotientKummerThree
open MazurProof.RationalPointsN25QuotientKummerThreeProjective
universe u
theorem solution :
    f27Operations = fieldTernaryOperations F27 := by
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
  | (try unfold f27Operations; try unfold fieldTernaryOperations; try unfold F27; first | rfl | ring | abel | norm_num | simp_all | grind)
