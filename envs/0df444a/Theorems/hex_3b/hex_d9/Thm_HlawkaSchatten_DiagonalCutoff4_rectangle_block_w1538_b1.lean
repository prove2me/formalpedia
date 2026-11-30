-- Prove2me | Theorems.hex_3b.hex_d9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1538_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1538_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:11:28.212996+00:00
-- url     : https://prove2.me/theorems/3bd9e341-b149-406f-9677-ae20c86660c5
-- title:
--   Hlawka rectangular localization block 2 on [4571/1024,4573/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1538_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4571/1024 : ℝ) ≤ p) (hpb : p ≤ (4573/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (165459549/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3181/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (17/160 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2753/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i := by sorry
