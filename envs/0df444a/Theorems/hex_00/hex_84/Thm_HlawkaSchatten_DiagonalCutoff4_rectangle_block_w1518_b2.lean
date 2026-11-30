-- Prove2me | Theorems.hex_00.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1518_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1518_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:05:09.219733+00:00
-- url     : https://prove2.me/theorems/0084032a-db3b-4438-bad5-801ff19a6c89
-- title:
--   Hlawka rectangular localization block 3 on [4531/1024,4533/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1518_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4531/1024 : ℝ) ≤ p) (hpb : p ≤ (4533/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (81929391/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15483/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5469/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63747/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(1833/3125 : ℝ) else (80383/100000 : ℝ) ≤ X j i ∧ X j i ≤ (2151/2500 : ℝ) := by sorry
