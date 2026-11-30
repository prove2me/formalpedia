-- Prove2me | Theorems.hex_07.hex_a6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1386_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1386_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:14:45.655123+00:00
-- url     : https://prove2.me/theorems/07a66070-33c4-4ada-b6fd-d86001f3af1a
-- title:
--   Hlawka rectangular localization block 2 on [4345/1024,2173/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1386_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4345/1024 : ℝ) ≤ p) (hpb : p ≤ (2173/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156464961/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (797/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5063/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2811/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14739/100000 : ℝ)*pair X i i := by sorry
