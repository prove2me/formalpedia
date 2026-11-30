-- Prove2me | Theorems.hex_26.hex_1e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1465_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1465_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:46:10.184561+00:00
-- url     : https://prove2.me/theorems/261ec267-3998-404e-a36f-ed301e3a4a1c
-- title:
--   Hlawka rectangular localization block 3 on [4425/1024,4427/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1465_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4425/1024 : ℝ) ≤ p) (hpb : p ≤ (4427/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (79817329/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15473/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10719/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(7961/12500 : ℝ) ≤ X j i ∧ X j i ≤ -(7301/12500 : ℝ) else (39899/50000 : ℝ) ≤ X j i ∧ X j i ≤ (42847/50000 : ℝ) := by sorry
