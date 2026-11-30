-- Prove2me | Theorems.hex_22.hex_0b.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1189
-- name    : HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1189
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:50:52.09899+00:00
-- url     : https://prove2.me/theorems/220b7eec-90ad-4a2d-9e85-2c495ddc8fdb
-- title:
--   Nonnegative Hlawka deficit in the certified coordinate box near exponent four
-- statement:
--   For the real exponent interval and the nine coordinate bounds stated formally, the sharp-constant Hlawka deficit is nonnegative. No normalization, sign-chart coverage, or universal localization is assumed beyond the displayed coordinate box. This is the local averaging step in the cutoff-four proof.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.box_nonnegative_w1189 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -(62237/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(11867/20000 : ℝ)
      else (79951/100000 : ℝ) ≤ X j i ∧ X j i ≤ (83229/100000 : ℝ)) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by sorry
