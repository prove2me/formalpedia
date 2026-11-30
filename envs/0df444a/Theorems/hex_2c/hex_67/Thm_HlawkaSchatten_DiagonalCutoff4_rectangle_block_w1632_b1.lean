-- Prove2me | Theorems.hex_2c.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1632_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1632_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:10:51.015918+00:00
-- url     : https://prove2.me/theorems/2c678e02-88da-45b5-9897-38b90476ba62
-- title:
--   Hlawka rectangular localization block 2 on [4843/1024,4847/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1632_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4843/1024 : ℝ) ≤ p) (hpb : p ≤ (4847/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (176433729/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2051/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10477/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2643/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (8151/50000 : ℝ)*pair X i i := by sorry
