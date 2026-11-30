-- Prove2me | Theorems.hex_09.hex_0e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1168_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1168_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:43:22.135973+00:00
-- url     : https://prove2.me/theorems/090e14bf-d3c3-4538-aa32-9284083a5334
-- title:
--   Hlawka rectangular localization block 1 on [1045/256,8361/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1168_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1045/256 : ℝ) ≤ p) (hpb : p ≤ (8361/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (149981253/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (4593/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (8213/50000 : ℝ)*pair X i i := by sorry
