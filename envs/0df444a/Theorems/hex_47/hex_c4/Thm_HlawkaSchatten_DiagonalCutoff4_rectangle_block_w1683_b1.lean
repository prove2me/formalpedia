-- Prove2me | Theorems.hex_47.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1683_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1683_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:35:18.604145+00:00
-- url     : https://prove2.me/theorems/47c4af70-8836-494b-b8f0-658a40439b0b
-- title:
--   Hlawka rectangular localization block 2 on [5079/1024,5087/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1683_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5079/1024 : ℝ) ≤ p) (hpb : p ≤ (5087/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (186066867/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8657/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9733/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(33259/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(57763/100000 : ℝ) else (40277/50000 : ℝ) ≤ X j i ∧ X j i ≤ (90027/100000 : ℝ) := by sorry
