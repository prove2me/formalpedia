-- Prove2me | Theorems.hex_3e.hex_b6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1379_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1379_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:13:04.748824+00:00
-- url     : https://prove2.me/theorems/3eb64556-d63a-456e-8e11-380d62bd19c5
-- title:
--   Hlawka rectangular localization block 3 on [2169/512,4339/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1379_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2169/512 : ℝ) ≤ p) (hpb : p ≤ (4339/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156188383/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (921/6250 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2807/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(7859/12500 : ℝ) ≤ X j i ∧ X j i ≤ -(29507/50000 : ℝ) else (10021/12500 : ℝ) ≤ X j i ∧ X j i ≤ (16899/20000 : ℝ) := by sorry
