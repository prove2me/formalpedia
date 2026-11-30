-- Prove2me | Theorems.hex_1d.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1606_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1606_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:03:24.306991+00:00
-- url     : https://prove2.me/theorems/1d16194e-94d3-4874-b26e-a3cceaf74887
-- title:
--   Hlawka rectangular localization block 3 on [4739/1024,4743/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1606_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4739/1024 : ℝ) ≤ p) (hpb : p ≤ (4743/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (34444033/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4087/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10409/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(32453/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(58151/100000 : ℝ) else (80353/100000 : ℝ) ≤ X j i ∧ X j i ≤ (87783/100000 : ℝ) := by sorry
