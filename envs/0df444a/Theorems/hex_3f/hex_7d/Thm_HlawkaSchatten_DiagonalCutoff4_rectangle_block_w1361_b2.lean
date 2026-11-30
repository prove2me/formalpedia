-- Prove2me | Theorems.hex_3f.hex_7d.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1361_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1361_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:06:19.063469+00:00
-- url     : https://prove2.me/theorems/3f7dabba-990c-4d84-92fd-90c42a451854
-- title:
--   Hlawka rectangular localization block 3 on [135/32,4321/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1361_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (4321/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155477773/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7363/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5593/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62863/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(29489/50000 : ℝ) else (16013/20000 : ℝ) ≤ X j i ∧ X j i ≤ (42213/50000 : ℝ) := by sorry
