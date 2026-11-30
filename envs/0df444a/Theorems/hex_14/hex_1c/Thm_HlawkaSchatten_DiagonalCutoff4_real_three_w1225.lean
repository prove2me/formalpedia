-- Prove2me | Theorems.hex_14.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1225
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1225
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:06:59.57498+00:00
-- url     : https://prove2.me/theorems/141cf2c5-fc6d-4080-bc07-893cfa0a2123
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8417/2048 ≤ p ≤ 4209/1024
-- statement:
--   For every real p in [8417/2048,4209/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1225 (p : ℝ) (hpa : (8417/2048 : ℝ) ≤ p) (hpb : p ≤ (4209/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
