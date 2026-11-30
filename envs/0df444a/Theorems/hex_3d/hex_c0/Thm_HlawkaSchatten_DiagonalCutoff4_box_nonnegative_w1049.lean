-- Prove2me | Theorems.hex_3d.hex_c0.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1049
-- name    : HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1049
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:52:51.647979+00:00
-- url     : https://prove2.me/theorems/3dc0aeeb-de66-44d1-b3bc-4ef7f1bdd7d6
-- title:
--   Nonnegative Hlawka deficit in the certified coordinate box near exponent four
-- statement:
--   For the real exponent interval and the nine coordinate bounds stated formally, the sharp-constant Hlawka deficit is nonnegative. No normalization, sign-chart coverage, or universal localization is assumed beyond the displayed coordinate box. This is the local averaging step in the cutoff-four proof.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1049 (p : ℝ) (hpa : (8241/2048 : ℝ) ≤ p) (hpb : p ≤ (4121/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -(3889/6250 : ℝ) ≤ X j i ∧ X j i ≤ -(14807/25000 : ℝ)
      else (39759/50000 : ℝ) ≤ X j i ∧ X j i ≤ (41457/50000 : ℝ)) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by sorry
