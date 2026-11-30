-- Prove2me | Theorems.hex_3b.hex_27.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1290_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1290_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:53:18.835748+00:00
-- url     : https://prove2.me/theorems/3b2717e2-d1f0-408e-9c17-862e0bc520b9
-- title:
--   Hlawka rectangular localization block 4 on [4249/1024,2125/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1290_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4249/1024 : ℝ) ≤ p) (hpb : p ≤ (2125/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (152683333/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14671/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11023/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62839/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(58841/100000 : ℝ) else (19911/25000 : ℝ) ≤ X j i ∧ X j i ≤ (84147/100000 : ℝ) := by sorry
