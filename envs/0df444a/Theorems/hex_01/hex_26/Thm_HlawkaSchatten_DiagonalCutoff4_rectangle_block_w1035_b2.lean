-- Prove2me | Theorems.hex_01.hex_26.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1035_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1035_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:42:24.977986+00:00
-- url     : https://prove2.me/theorems/012660db-b16d-4403-88af-c6cbad7b66a2
-- title:
--   Hlawka rectangular localization block 3 on [8227/2048,2057/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1035_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8227/2048 : ℝ) ≤ p) (hpb : p ≤ (2057/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147390353/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14047/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11147/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1401/12500 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (13983/100000 : ℝ)*pair X i i := by sorry
