-- Prove2me | Theorems.hex_45.hex_3d.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w048
-- name    : HlawkaSchatten.DiagonalCutoff6.real_three_w048
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:53:36.684657+00:00
-- url     : https://prove2.me/theorems/453db5b3-24f1-4c4d-94ab-25051e594800
-- title:
--   Sharp real-three-dimensional Hlawka constant for 113/16 <= p <= 227/32
-- statement:
--   For $p\in[113/16,227/32]$ and $x,y,z\in\mathbb R^3$, let $S=\|x\|_p+\|y\|_p+\|z\|_p$, $T=\|x+y+z\|_p$, and $G=2S-\|x+y\|_p-\|x+z\|_p-\|y+z\|_p$. Then $$S-T\le K_pG,$$ where $K_p$ is the campaign cyclic constant.
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.real_three_w048 (p : ℝ) (hpa : (113/16 : ℝ) ≤ p) (hpb : p ≤ (227/32 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
