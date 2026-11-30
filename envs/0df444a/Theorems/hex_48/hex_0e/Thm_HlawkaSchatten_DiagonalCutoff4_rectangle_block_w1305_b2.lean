-- Prove2me | Theorems.hex_48.hex_0e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1305_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1305_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:27:07.544987+00:00
-- url     : https://prove2.me/theorems/480e4ffb-9274-4baf-875a-8ec1735e3576
-- title:
--   Hlawka rectangular localization block 3 on [533/128,4265/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1305_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (533/128 : ℝ) ≤ p) (hpb : p ≤ (4265/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (153272553/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7347/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11049/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11061/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14681/100000 : ℝ)*pair X i i := by sorry
