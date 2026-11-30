-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c303055
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:55:42.68539+00:00
-- url     : https://prove2.me/submissions/f01afd93-1111-491d-94bb-03a972d256d8

import Theorems.hex_da.hex_0b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303055_s0
import Theorems.hex_7b.hex_46.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303055_s1
import Theorems.hex_47.hex_f5.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303055_s2
import Theorems.hex_1a.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303055_s3
import Theorems.hex_be.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303055_s4
import Theorems.hex_14.hex_be.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303055_s5
import Theorems.hex_81.hex_05.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303055_s6
import Theorems.hex_2f.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303055_s7
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c303055 (p : ℝ) (hpa : (131/32 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7521/5000 : ℝ) (91389/50000 : ℝ) (76461/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]]) : False := by
  have h0 := collision_c303055_s0 p hpa hpb X hX
  have h1 := collision_c303055_s1 p hpa hpb X hX h0
  have h2 := collision_c303055_s2 p hpa hpb X hX h1
  have h3 := collision_c303055_s3 p hpa hpb X hX h2
  have h4 := collision_c303055_s4 p hpa hpb X hX h3
  have h5 := collision_c303055_s5 p hpa hpb X hX h4
  have h6 := collision_c303055_s6 p hpa hpb X hX h5
  exact collision_c303055_s7 p hpa hpb X hX h6

theorem solution (p : ℝ) (hpa : (131/32 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7521/5000 : ℝ) (91389/50000 : ℝ) (76461/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c303055 p hpa hpb X hX

#print axioms solution
