-- Prove2me | Theorems.hex_0f.hex_f3.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1278_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1278_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:50:31.218987+00:00
-- url     : https://prove2.me/theorems/0ff3b387-d4ab-4d9e-a16c-a84dd113fc79
-- title:
--   Hlawka rectangular localization block 2 on [4237/1024,2119/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1278_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4237/1024 : ℝ) ≤ p) (hpb : p ≤ (2119/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (152212411/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16383/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (47/500 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10977/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7339/50000 : ℝ)*pair X i i := by sorry
