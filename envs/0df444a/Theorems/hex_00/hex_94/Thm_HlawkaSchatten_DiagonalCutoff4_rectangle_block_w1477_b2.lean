-- Prove2me | Theorems.hex_00.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1477_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1477_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:48:38.584633+00:00
-- url     : https://prove2.me/theorems/0094f6fe-da38-4ef4-9877-5edff38423b2
-- title:
--   Hlawka rectangular localization block 3 on [4449/1024,4451/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1477_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4449/1024 : ℝ) ≤ p) (hpb : p ≤ (4451/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (160588719/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3869/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2693/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63699/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(1827/3125 : ℝ) else (39967/50000 : ℝ) ≤ X j i ∧ X j i ≤ (42887/50000 : ℝ) := by sorry
