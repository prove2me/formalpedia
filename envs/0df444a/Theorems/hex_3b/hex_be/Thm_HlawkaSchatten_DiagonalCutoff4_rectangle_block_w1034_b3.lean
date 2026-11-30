-- Prove2me | Theorems.hex_3b.hex_be.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1034_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1034_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:41:27.371424+00:00
-- url     : https://prove2.me/theorems/3bbe02bf-b5cd-44f3-b0b6-b41b0f51d6a1
-- title:
--   Hlawka rectangular localization block 4 on [4113/1024,8227/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1034_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4113/1024 : ℝ) ≤ p) (hpb : p ≤ (8227/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (36842731/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13983/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11207/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(59217/100000 : ℝ) else (79471/100000 : ℝ) ≤ X j i ∧ X j i ≤ (82879/100000 : ℝ) := by sorry
