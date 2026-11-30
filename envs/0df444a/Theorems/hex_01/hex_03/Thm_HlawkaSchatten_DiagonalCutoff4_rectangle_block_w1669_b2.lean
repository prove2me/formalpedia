-- Prove2me | Theorems.hex_01.hex_03.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1669_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1669_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:29:46.569499+00:00
-- url     : https://prove2.me/theorems/01033709-c70d-4026-8425-9954dbcb2447
-- title:
--   Hlawka rectangular localization block 3 on [4991/1024,4995/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1669_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4991/1024 : ℝ) ≤ p) (hpb : p ≤ (4995/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (182463933/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16229/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2691/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(1303/2000 : ℝ) ≤ X j i ∧ X j i ≤ -(5883/10000 : ℝ) else (16307/20000 : ℝ) ≤ X j i ∧ X j i ≤ (17681/20000 : ℝ) := by sorry
