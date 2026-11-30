-- Prove2me | Theorems.hex_0a.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1175_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1175_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:46:21.94392+00:00
-- url     : https://prove2.me/theorems/0af0ba6f-52b9-49a2-bb8d-1deed1a7a944
-- title:
--   Hlawka rectangular localization block 4 on [8367/2048,523/128]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1175_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8367/2048 : ℝ) ≤ p) (hpb : p ≤ (523/128 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (30023597/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14067/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2849/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(12447/20000 : ℝ) ≤ X j i ∧ X j i ≤ -(14831/25000 : ℝ) else (79909/100000 : ℝ) ≤ X j i ∧ X j i ≤ (41599/50000 : ℝ) := by sorry
