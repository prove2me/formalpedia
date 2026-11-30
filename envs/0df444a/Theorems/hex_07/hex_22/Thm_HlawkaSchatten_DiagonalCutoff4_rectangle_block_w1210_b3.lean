-- Prove2me | Theorems.hex_07.hex_22.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1210_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1210_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:01:49.966172+00:00
-- url     : https://prove2.me/theorems/072215d7-4d98-465f-bf73-9ba14a06cfdb
-- title:
--   Hlawka rectangular localization block 4 on [4201/1024,8403/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1210_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4201/1024 : ℝ) ≤ p) (hpb : p ≤ (8403/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (37700547/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14087/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (143/1250 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62241/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(7419/12500 : ℝ) else (40007/50000 : ℝ) ≤ X j i ∧ X j i ≤ (20819/25000 : ℝ) := by sorry
