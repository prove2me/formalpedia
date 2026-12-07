-- Prove2me | solution 2 for MazurProof.RationalPointsN25QuotientKummerThreeF81.f81FifthRootSq25_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:00.561841+00:00
-- url     : https://prove2.me/submissions/392b18fe-ebce-4776-ba27-7d17fee99653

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
