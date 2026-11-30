-- Prove2me | Theorems.hex_1b.hex_76.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1559_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1559_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:25:59.933065+00:00
-- url     : https://prove2.me/theorems/1b76a5b4-28d0-4042-8ef7-a09cf72f89ae
-- title:
--   Hlawka rectangular localization block 2 on [4613/1024,4615/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1559_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4613/1024 : ℝ) ≤ p) (hpb : p ≤ (4615/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (167144163/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7921/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2689/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2217/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i := by sorry
