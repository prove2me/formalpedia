-- Prove2me | Theorems.hex_1a.hex_92.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1366_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1366_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:08:58.44636+00:00
-- url     : https://prove2.me/theorems/1a929f1d-76e6-4761-a1ee-f4333a8dc5c3
-- title:
--   Hlawka rectangular localization block 1 on [4325/1024,2163/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1366_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4325/1024 : ℝ) ≤ p) (hpb : p ≤ (2163/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155675079/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2001/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (4003/25000 : ℝ)*pair X i i := by sorry
