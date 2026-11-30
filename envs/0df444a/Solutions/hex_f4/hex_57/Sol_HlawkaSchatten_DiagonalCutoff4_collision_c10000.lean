-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10000
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:03:13.040497+00:00
-- url     : https://prove2.me/submissions/b63dfe04-fc71-4564-a109-20098919e8bd

import Theorems.hex_05.hex_5c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10000_s0
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10000 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![false, false, false]]) : False := by
  exact collision_c10000_s0 p hpa hpb X hX

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![false, false, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10000 p hpa hpb X hX

#print axioms solution
