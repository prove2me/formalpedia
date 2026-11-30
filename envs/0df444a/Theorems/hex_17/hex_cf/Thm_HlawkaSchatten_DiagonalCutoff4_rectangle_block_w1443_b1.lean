-- Prove2me | Theorems.hex_17.hex_cf.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1443_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1443_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:37:32.279435+00:00
-- url     : https://prove2.me/theorems/17cf17eb-902c-442d-a18a-028f88bae64d
-- title:
--   Hlawka rectangular localization block 2 on [2201/512,4403/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1443_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2201/512 : ℝ) ≤ p) (hpb : p ≤ (4403/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (158721801/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7879/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10441/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2273/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14767/100000 : ℝ)*pair X i i := by sorry
