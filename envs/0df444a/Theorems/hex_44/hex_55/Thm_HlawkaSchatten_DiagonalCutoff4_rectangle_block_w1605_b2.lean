-- Prove2me | Theorems.hex_44.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1605_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1605_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:02:21.091769+00:00
-- url     : https://prove2.me/theorems/44551615-31fe-4142-a19f-5559a46def61
-- title:
--   Hlawka rectangular localization block 3 on [4735/1024,4739/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1605_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4735/1024 : ℝ) ≤ p) (hpb : p ≤ (4739/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (172058521/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16349/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5201/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(64903/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(2907/5000 : ℝ) else (80333/100000 : ℝ) ≤ X j i ∧ X j i ≤ (87773/100000 : ℝ) := by sorry
