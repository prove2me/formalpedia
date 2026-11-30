-- Prove2me | Theorems.hex_41.hex_02.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1561_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1561_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:26:41.656366+00:00
-- url     : https://prove2.me/theorems/41022874-21c7-4b20-af49-f44816136025
-- title:
--   Hlawka rectangular localization block 3 on [4617/1024,4619/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1561_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4617/1024 : ℝ) ≤ p) (hpb : p ≤ (4619/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83652401/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2773/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63813/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(2943/5000 : ℝ) else (8083/10000 : ℝ) ≤ X j i ∧ X j i ≤ (86311/100000 : ℝ) := by sorry
