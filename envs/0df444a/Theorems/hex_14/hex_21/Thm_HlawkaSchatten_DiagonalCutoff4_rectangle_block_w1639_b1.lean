-- Prove2me | Theorems.hex_14.hex_21.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1639_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1639_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:18:50.047743+00:00
-- url     : https://prove2.me/theorems/1421c16d-0107-4393-9219-fd401d93854c
-- title:
--   Hlawka rectangular localization block 2 on [4871/1024,4875/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1639_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4871/1024 : ℝ) ≤ p) (hpb : p ≤ (4875/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (35514321/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16383/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10527/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(65023/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(58507/100000 : ℝ) else (40497/50000 : ℝ) ≤ X j i ∧ X j i ≤ (22029/25000 : ℝ) := by sorry
