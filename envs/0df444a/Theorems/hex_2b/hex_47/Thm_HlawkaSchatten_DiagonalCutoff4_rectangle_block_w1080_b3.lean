-- Prove2me | Theorems.hex_2b.hex_47.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1080_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1080_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:49:17.326858+00:00
-- url     : https://prove2.me/theorems/2b47fdd3-4078-44fd-87f7-b1acb9ea1520
-- title:
--   Hlawka rectangular localization block 4 on [517/128,8273/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1080_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (517/128 : ℝ) ≤ p) (hpb : p ≤ (8273/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74132731/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3503/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11271/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(2489/4000 : ℝ) ≤ X j i ∧ X j i ≤ -(59251/100000 : ℝ) else (2488/3125 : ℝ) ≤ X j i ∧ X j i ≤ (10373/12500 : ℝ) := by sorry
