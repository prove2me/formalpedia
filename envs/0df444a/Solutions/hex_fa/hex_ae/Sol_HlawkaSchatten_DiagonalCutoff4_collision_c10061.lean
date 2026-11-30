-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10061
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:29:04.792226+00:00
-- url     : https://prove2.me/submissions/9729c6ff-f49c-4975-a84b-a821f873e0a4

import Theorems.hex_ba.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s0
import Theorems.hex_db.hex_25.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s1
import Theorems.hex_97.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s2
import Theorems.hex_cc.hex_fe.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s3
import Theorems.hex_9e.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s4
import Theorems.hex_8e.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s5
import Theorems.hex_3a.hex_8e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s6
import Theorems.hex_50.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s7
import Theorems.hex_34.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s8
import Theorems.hex_7c.hex_cc.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s9
import Theorems.hex_89.hex_2c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s10
import Theorems.hex_3a.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s11
import Theorems.hex_ed.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10061_s12
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10061 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]]) : False := by
  have h0 := collision_c10061_s0 p hpa hpb X hX
  have h1 := collision_c10061_s1 p hpa hpb X hX h0
  have h2 := collision_c10061_s2 p hpa hpb X hX h1
  have h3 := collision_c10061_s3 p hpa hpb X hX h2
  have h4 := collision_c10061_s4 p hpa hpb X hX h3
  have h5 := collision_c10061_s5 p hpa hpb X hX h4
  have h6 := collision_c10061_s6 p hpa hpb X hX h5
  have h7 := collision_c10061_s7 p hpa hpb X hX h6
  have h8 := collision_c10061_s8 p hpa hpb X hX h7
  have h9 := collision_c10061_s9 p hpa hpb X hX h8
  have h10 := collision_c10061_s10 p hpa hpb X hX h9
  have h11 := collision_c10061_s11 p hpa hpb X hX h10
  exact collision_c10061_s12 p hpa hpb X hX h11

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10061 p hpa hpb X hX

#print axioms solution
