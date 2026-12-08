-- Prove2me | solution 3 for MazurProof.RationalPointsN25QuotientKummerThreeF81.f81FifthRootSq25_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:47.260864+00:00
-- url     : https://prove2.me/submissions/39e5769f-50a1-4865-8cd5-a0fc9a47a686

import Definitions.hex_0e.hex_23.Def_N25_ExplicitF81Field
import Definitions.hex_15.hex_7a.Def_N25_ExplicitKummerThree
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81

open MazurProof
open MazurProof.RationalPointsN25QuotientKummerThreeF81
open MazurProof.RationalPointsN25QuotientWeilThree
open MazurProof.RationalPointsN25QuotientKummerThree
open scoped BigOperators
attribute [local instance] Fintype.decidableForallFintype
  Fintype.decidableExistsFintype
theorem solution :
    f81FifthRoot25 ^ 2 = f81FifthRootSq25 := by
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
  | (try unfold f81FifthRoot25; try unfold f81FifthRootSq25; first | rfl | ring | abel | norm_num | simp_all | grind)
