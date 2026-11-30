-- Prove2me | Theorems.hex_2e.hex_71.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1235_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1235_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:10:51.727808+00:00
-- url     : https://prove2.me/theorems/2e711424-5694-4db6-8b58-0a2ef82f6f35
-- title:
--   Hlawka rectangular localization block 4 on [8427/2048,2107/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1235_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8427/2048 : ℝ) ≤ p) (hpb : p ≤ (2107/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (37822863/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (141/1000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11471/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(12449/20000 : ℝ) ≤ X j i ∧ X j i ≤ -(14843/25000 : ℝ) else (10011/12500 : ℝ) ≤ X j i ∧ X j i ≤ (8333/10000 : ℝ) := by sorry
