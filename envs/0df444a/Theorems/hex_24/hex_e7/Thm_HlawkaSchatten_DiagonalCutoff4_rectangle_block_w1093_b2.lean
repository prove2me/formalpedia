-- Prove2me | Theorems.hex_24.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1093_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1093_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:56:51.384895+00:00
-- url     : https://prove2.me/theorems/24e70ad9-03ed-426c-8733-bac6bb48d4fe
-- title:
--   Hlawka rectangular localization block 3 on [8285/2048,4143/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1093_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8285/2048 : ℝ) ≤ p) (hpb : p ≤ (4143/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74259281/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14069/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11241/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11289/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14019/100000 : ℝ)*pair X i i := by sorry
