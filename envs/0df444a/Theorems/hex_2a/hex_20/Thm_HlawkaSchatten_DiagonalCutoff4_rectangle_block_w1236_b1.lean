-- Prove2me | Theorems.hex_2a.hex_20.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1236_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1236_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:10:58.050733+00:00
-- url     : https://prove2.me/theorems/2a2036f6-c552-44d2-b427-45ccf2d943d7
-- title:
--   Hlawka rectangular localization block 2 on [2107/512,8429/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1236_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2107/512 : ℝ) ≤ p) (hpb : p ≤ (8429/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (18913879/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16239/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (379/4000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5723/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (883/6250 : ℝ)*pair X i i := by sorry
