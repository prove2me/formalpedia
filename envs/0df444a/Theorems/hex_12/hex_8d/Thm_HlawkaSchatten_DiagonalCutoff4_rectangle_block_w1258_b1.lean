-- Prove2me | Theorems.hex_12.hex_8d.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1258_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1258_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:40:08.666183+00:00
-- url     : https://prove2.me/theorems/128d7bc2-6524-4bf9-90b1-46c193c38dfa
-- title:
--   Hlawka rectangular localization block 2 on [4225/1024,8451/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1258_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4225/1024 : ℝ) ≤ p) (hpb : p ≤ (8451/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151741973/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8091/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2391/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (459/4000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14137/100000 : ℝ)*pair X i i := by sorry
