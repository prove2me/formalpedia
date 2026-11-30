-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304036
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:38:54.086469+00:00
-- url     : https://prove2.me/submissions/08cec7fb-d1fa-4847-b23f-5afdeaf0fcfe

import Theorems.hex_95.hex_7b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304036_s0
import Theorems.hex_88.hex_52.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304036_s1
import Theorems.hex_89.hex_15.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304036_s2
import Theorems.hex_f0.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304036_s3
import Theorems.hex_e2.hex_1d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304036_s4
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c304036 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]]) : False := by
  have h0 := collision_c304036_s0 p hpa hpb X hX
  have h1 := collision_c304036_s1 p hpa hpb X hX h0
  have h2 := collision_c304036_s2 p hpa hpb X hX h1
  have h3 := collision_c304036_s3 p hpa hpb X hX h2
  exact collision_c304036_s4 p hpa hpb X hX h3

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304036 p hpa hpb X hX

#print axioms solution
