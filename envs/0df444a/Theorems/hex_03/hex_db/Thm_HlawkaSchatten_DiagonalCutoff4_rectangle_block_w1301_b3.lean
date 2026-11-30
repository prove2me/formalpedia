-- Prove2me | Theorems.hex_03.hex_db.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1301_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1301_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:25:18.669137+00:00
-- url     : https://prove2.me/theorems/03db030a-3bed-4ed2-a1f4-fe9d0c2a717b
-- title:
--   Hlawka rectangular localization block 4 on [1065/256,4261/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1301_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1065/256 : ℝ) ≤ p) (hpb : p ≤ (4261/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (76557683/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14679/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11051/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62841/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(29431/50000 : ℝ) else (79711/100000 : ℝ) ≤ X j i ∧ X j i ≤ (84191/100000 : ℝ) := by sorry
