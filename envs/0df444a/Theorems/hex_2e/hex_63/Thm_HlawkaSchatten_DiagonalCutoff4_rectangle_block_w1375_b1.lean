-- Prove2me | Theorems.hex_2e.hex_63.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1375_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1375_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:11:25.859619+00:00
-- url     : https://prove2.me/theorems/2e631146-3baf-47db-b828-a51e35a0f9ed
-- title:
--   Hlawka rectangular localization block 2 on [2167/512,4335/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1375_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2167/512 : ℝ) ≤ p) (hpb : p ≤ (4335/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (39007599/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15979/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (503/5000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11219/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14733/100000 : ℝ)*pair X i i := by sorry
