-- Prove2me | Theorems.hex_16.hex_76.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1259_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1259_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:40:37.030946+00:00
-- url     : https://prove2.me/theorems/1676cf5f-2057-484c-9003-ff6da23ffe66
-- title:
--   Hlawka rectangular localization block 2 on [8451/2048,2113/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1259_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8451/2048 : ℝ) ≤ p) (hpb : p ≤ (2113/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (15176157/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16179/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (299/3125 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2869/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14137/100000 : ℝ)*pair X i i := by sorry
