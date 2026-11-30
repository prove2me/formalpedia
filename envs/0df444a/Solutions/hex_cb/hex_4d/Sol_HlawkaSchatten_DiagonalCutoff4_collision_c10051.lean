-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10051
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:19:53.102952+00:00
-- url     : https://prove2.me/submissions/e91f4c90-0164-422f-94de-33df9a88adda

import Theorems.hex_c1.hex_c3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10051_s0
import Theorems.hex_f1.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10051_s1
import Theorems.hex_b6.hex_4d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10051_s2
import Theorems.hex_66.hex_9f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10051_s3
import Theorems.hex_1d.hex_03.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10051_s4
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10051 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, true, true]]) : False := by
  have h0 := collision_c10051_s0 p hpa hpb X hX
  have h1 := collision_c10051_s1 p hpa hpb X hX h0
  have h2 := collision_c10051_s2 p hpa hpb X hX h1
  have h3 := collision_c10051_s3 p hpa hpb X hX h2
  exact collision_c10051_s4 p hpa hpb X hX h3

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10051 p hpa hpb X hX

#print axioms solution
