-- Prove2me | solution 1 for D1Bound5.smallPairSieve_1_5_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T01:40:49.098615+00:00
-- url     : https://prove2.me/submissions/8072ce93-5d2d-4cae-9bec-e99ec692ab15

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_17.hex_e2.Def_D1Bound5_FastSquareTest_Definitions
import Definitions.hex_a8.hex_ab.Def_D1Bound5_SmallPairSieve_1_5_Definitions
import Theorems.hex_de.hex_6c.Thm_D1Bound5_coordinateSquareSieveValid_cons
import Theorems.hex_c9.hex_0c.Thm_D1Bound5_coordinateSquareSieveValid_nil
import Theorems.hex_78.hex_32.Thm_D1Bound5_smallPairMask_1_5_0_valid
import Theorems.hex_01.hex_42.Thm_D1Bound5_smallPairMask_1_5_10_valid
import Theorems.hex_ee.hex_5b.Thm_D1Bound5_smallPairMask_1_5_11_valid
import Theorems.hex_91.hex_32.Thm_D1Bound5_smallPairMask_1_5_12_valid
import Theorems.hex_ac.hex_e0.Thm_D1Bound5_smallPairMask_1_5_13_valid
import Theorems.hex_6f.hex_06.Thm_D1Bound5_smallPairMask_1_5_14_valid
import Theorems.hex_66.hex_f4.Thm_D1Bound5_smallPairMask_1_5_15_valid
import Theorems.hex_d2.hex_ff.Thm_D1Bound5_smallPairMask_1_5_16_valid
import Theorems.hex_4f.hex_23.Thm_D1Bound5_smallPairMask_1_5_17_valid
import Theorems.hex_fb.hex_8b.Thm_D1Bound5_smallPairMask_1_5_18_valid
import Theorems.hex_95.hex_28.Thm_D1Bound5_smallPairMask_1_5_19_valid
import Theorems.hex_86.hex_04.Thm_D1Bound5_smallPairMask_1_5_1_valid
import Theorems.hex_f5.hex_a9.Thm_D1Bound5_smallPairMask_1_5_20_valid
import Theorems.hex_e4.hex_09.Thm_D1Bound5_smallPairMask_1_5_21_valid
import Theorems.hex_be.hex_10.Thm_D1Bound5_smallPairMask_1_5_22_valid
import Theorems.hex_d0.hex_69.Thm_D1Bound5_smallPairMask_1_5_23_valid
import Theorems.hex_59.hex_01.Thm_D1Bound5_smallPairMask_1_5_24_valid
import Theorems.hex_54.hex_21.Thm_D1Bound5_smallPairMask_1_5_2_valid
import Theorems.hex_1a.hex_46.Thm_D1Bound5_smallPairMask_1_5_3_valid
import Theorems.hex_d5.hex_e4.Thm_D1Bound5_smallPairMask_1_5_4_valid
import Theorems.hex_67.hex_d2.Thm_D1Bound5_smallPairMask_1_5_5_valid
import Theorems.hex_89.hex_c6.Thm_D1Bound5_smallPairMask_1_5_6_valid
import Theorems.hex_36.hex_3d.Thm_D1Bound5_smallPairMask_1_5_7_valid
import Theorems.hex_72.hex_7a.Thm_D1Bound5_smallPairMask_1_5_8_valid
import Theorems.hex_19.hex_9e.Thm_D1Bound5_smallPairMask_1_5_9_valid

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0














































































theorem _root_.solution : CoordinateSquareSieveValid 1 5 smallPairSieve_1_5 := by
  exact
    coordinateSquareSieveValid_cons smallPairMask_1_5_0_valid (
      coordinateSquareSieveValid_cons smallPairMask_1_5_1_valid (
        coordinateSquareSieveValid_cons smallPairMask_1_5_2_valid (
          coordinateSquareSieveValid_cons smallPairMask_1_5_3_valid (
            coordinateSquareSieveValid_cons smallPairMask_1_5_4_valid (
              coordinateSquareSieveValid_cons smallPairMask_1_5_5_valid (
                coordinateSquareSieveValid_cons smallPairMask_1_5_6_valid (
                  coordinateSquareSieveValid_cons smallPairMask_1_5_7_valid (
                    coordinateSquareSieveValid_cons smallPairMask_1_5_8_valid (
                      coordinateSquareSieveValid_cons smallPairMask_1_5_9_valid (
                        coordinateSquareSieveValid_cons smallPairMask_1_5_10_valid (
                          coordinateSquareSieveValid_cons smallPairMask_1_5_11_valid (
                            coordinateSquareSieveValid_cons smallPairMask_1_5_12_valid (
                              coordinateSquareSieveValid_cons smallPairMask_1_5_13_valid (
                                coordinateSquareSieveValid_cons smallPairMask_1_5_14_valid (
                                  coordinateSquareSieveValid_cons smallPairMask_1_5_15_valid (
                                    coordinateSquareSieveValid_cons smallPairMask_1_5_16_valid (
                                      coordinateSquareSieveValid_cons smallPairMask_1_5_17_valid (
                                        coordinateSquareSieveValid_cons smallPairMask_1_5_18_valid (
                                          coordinateSquareSieveValid_cons smallPairMask_1_5_19_valid (
                                            coordinateSquareSieveValid_cons smallPairMask_1_5_20_valid (
                                              coordinateSquareSieveValid_cons smallPairMask_1_5_21_valid (
                                                coordinateSquareSieveValid_cons smallPairMask_1_5_22_valid (
                                                  coordinateSquareSieveValid_cons smallPairMask_1_5_23_valid (
                                                    coordinateSquareSieveValid_cons smallPairMask_1_5_24_valid (
                                                      coordinateSquareSieveValid_nil 1 5)))))))))))))))))))))))))

end D1Bound5
end
