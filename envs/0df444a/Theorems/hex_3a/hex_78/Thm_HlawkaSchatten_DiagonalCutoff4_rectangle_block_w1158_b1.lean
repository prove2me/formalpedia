-- Prove2me | Theorems.hex_3a.hex_78.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1158_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1158_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:38:25.981782+00:00
-- url     : https://prove2.me/theorems/3a78e2e7-6cb7-4395-aa92-3e1813435a59
-- title:
--   Hlawka rectangular localization block 2 on [4175/1024,8351/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1158_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4175/1024 : ℝ) ≤ p) (hpb : p ≤ (8351/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (1170203/781250 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3291/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (4571/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5669/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (2819/20000 : ℝ)*pair X i i := by sorry
