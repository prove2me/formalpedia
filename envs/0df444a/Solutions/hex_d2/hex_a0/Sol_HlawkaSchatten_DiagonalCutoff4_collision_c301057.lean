-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301057
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:34:35.203279+00:00
-- url     : https://prove2.me/submissions/9382a3c5-721a-4d96-8fe2-10c9af8204af

import Theorems.hex_66.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301057_s0
import Theorems.hex_c3.hex_54.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301057_s1
import Theorems.hex_6b.hex_fb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301057_s2
import Theorems.hex_bb.hex_66.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301057_s3
import Theorems.hex_08.hex_7b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301057_s4
import Theorems.hex_40.hex_ae.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301057_s5
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]]) : False := by
  have h0 := collision_c301057_s0 p hpa hpb X hX
  have h1 := collision_c301057_s1 p hpa hpb X hX h0
  have h2 := collision_c301057_s2 p hpa hpb X hX h1
  have h3 := collision_c301057_s3 p hpa hpb X hX h2
  have h4 := collision_c301057_s4 p hpa hpb X hX h3
  exact collision_c301057_s5 p hpa hpb X hX h4
