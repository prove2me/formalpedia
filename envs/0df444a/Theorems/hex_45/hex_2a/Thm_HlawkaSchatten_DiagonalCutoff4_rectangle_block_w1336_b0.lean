-- Prove2me | Theorems.hex_45.hex_2a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1336_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1336_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:44:52.423925+00:00
-- url     : https://prove2.me/theorems/452a8dd7-3faa-40fa-b7ca-02990366600c
-- title:
--   Hlawka rectangular localization block 1 on [4295/1024,537/128]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1336_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4295/1024 : ℝ) ≤ p) (hpb : p ≤ (537/128 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (19311531/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2453/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (504/3125 : ℝ)*pair X i i := by sorry
