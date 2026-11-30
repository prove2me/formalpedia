-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10059
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:27:30.491967+00:00
-- url     : https://prove2.me/submissions/edc031dc-42b1-408f-90d6-32029312a63e

import Theorems.hex_eb.hex_11.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s0
import Theorems.hex_3f.hex_6f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s1
import Theorems.hex_59.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s2
import Theorems.hex_a2.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s3
import Theorems.hex_b6.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s4
import Theorems.hex_10.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s5
import Theorems.hex_66.hex_c3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s6
import Theorems.hex_30.hex_dd.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s7
import Theorems.hex_28.hex_72.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s8
import Theorems.hex_ac.hex_af.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10059_s9
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10059 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, true]]) : False := by
  have h0 := collision_c10059_s0 p hpa hpb X hX
  have h1 := collision_c10059_s1 p hpa hpb X hX h0
  have h2 := collision_c10059_s2 p hpa hpb X hX h1
  have h3 := collision_c10059_s3 p hpa hpb X hX h2
  have h4 := collision_c10059_s4 p hpa hpb X hX h3
  have h5 := collision_c10059_s5 p hpa hpb X hX h4
  have h6 := collision_c10059_s6 p hpa hpb X hX h5
  have h7 := collision_c10059_s7 p hpa hpb X hX h6
  have h8 := collision_c10059_s8 p hpa hpb X hX h7
  exact collision_c10059_s9 p hpa hpb X hX h8

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10059 p hpa hpb X hX

#print axioms solution
