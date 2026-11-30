-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10080
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:37:06.710829+00:00
-- url     : https://prove2.me/submissions/58a0de85-2afb-47b3-b89b-26b93ce631a3

import Theorems.hex_87.hex_b4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10080_s0
import Theorems.hex_19.hex_b2.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10080_s1
import Theorems.hex_30.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10080_s2
import Theorems.hex_60.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10080_s3
import Theorems.hex_77.hex_1b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10080_s4
import Theorems.hex_cb.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10080_s5
import Theorems.hex_8b.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10080_s6
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10080 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]]) : False := by
  have h0 := collision_c10080_s0 p hpa hpb X hX
  have h1 := collision_c10080_s1 p hpa hpb X hX h0
  have h2 := collision_c10080_s2 p hpa hpb X hX h1
  have h3 := collision_c10080_s3 p hpa hpb X hX h2
  have h4 := collision_c10080_s4 p hpa hpb X hX h3
  have h5 := collision_c10080_s5 p hpa hpb X hX h4
  exact collision_c10080_s6 p hpa hpb X hX h5

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10080 p hpa hpb X hX

#print axioms solution
