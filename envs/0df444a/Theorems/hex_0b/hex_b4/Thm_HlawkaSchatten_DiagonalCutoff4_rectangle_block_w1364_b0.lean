-- Prove2me | Theorems.hex_0b.hex_b4.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1364_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1364_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:08:35.528765+00:00
-- url     : https://prove2.me/theorems/0bb4010d-034a-4eb1-ab44-b744502cff97
-- title:
--   Hlawka rectangular localization block 1 on [4323/1024,1081/256]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1364_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4323/1024 : ℝ) ≤ p) (hpb : p ≤ (1081/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155596149/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1249/12500 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (801/5000 : ℝ)*pair X i i := by sorry
