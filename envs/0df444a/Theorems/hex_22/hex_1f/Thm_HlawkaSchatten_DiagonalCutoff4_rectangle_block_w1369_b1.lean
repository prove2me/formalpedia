-- Prove2me | Theorems.hex_22.hex_1f.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1369_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1369_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:09:39.488001+00:00
-- url     : https://prove2.me/theorems/221fbb38-16c7-46db-93e1-3a2b21b0a2b1
-- title:
--   Hlawka rectangular localization block 2 on [541/128,4329/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1369_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (541/128 : ℝ) ≤ p) (hpb : p ≤ (4329/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (77896747/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16001/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10023/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2241/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1473/10000 : ℝ)*pair X i i := by sorry
