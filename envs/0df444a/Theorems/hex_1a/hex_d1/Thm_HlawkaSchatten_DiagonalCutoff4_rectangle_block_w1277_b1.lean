-- Prove2me | Theorems.hex_1a.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1277_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1277_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:50:25.970032+00:00
-- url     : https://prove2.me/theorems/1ad14db6-f45f-41ea-a3d0-ab58949aa9b9
-- title:
--   Hlawka rectangular localization block 2 on [1059/256,4237/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1277_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1059/256 : ℝ) ≤ p) (hpb : p ≤ (4237/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (30434637/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16387/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9393/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5487/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7339/50000 : ℝ)*pair X i i := by sorry
