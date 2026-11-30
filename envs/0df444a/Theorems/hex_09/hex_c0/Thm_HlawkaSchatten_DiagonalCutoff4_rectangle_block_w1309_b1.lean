-- Prove2me | Theorems.hex_09.hex_c0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1309_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1309_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:27:27.918813+00:00
-- url     : https://prove2.me/theorems/09c0f301-3b34-4d14-b189-feda77ba648f
-- title:
--   Hlawka rectangular localization block 2 on [1067/256,4269/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1309_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1067/256 : ℝ) ≤ p) (hpb : p ≤ (4269/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (30685957/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16241/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9627/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11059/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1837/12500 : ℝ)*pair X i i := by sorry
