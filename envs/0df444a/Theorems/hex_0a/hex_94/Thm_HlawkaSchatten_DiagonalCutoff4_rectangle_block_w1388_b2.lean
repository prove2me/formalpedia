-- Prove2me | Theorems.hex_0a.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1388_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1388_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:14:57.881804+00:00
-- url     : https://prove2.me/theorems/0a94f3f7-1b02-487f-962e-ab6e8706adb6
-- title:
--   Hlawka rectangular localization block 3 on [4347/1024,1087/256]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1388_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4347/1024 : ℝ) ≤ p) (hpb : p ≤ (1087/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156544007/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (737/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (703/6250 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15719/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(59031/100000 : ℝ) else (80219/100000 : ℝ) ≤ X j i ∧ X j i ≤ (8453/10000 : ℝ) := by sorry
