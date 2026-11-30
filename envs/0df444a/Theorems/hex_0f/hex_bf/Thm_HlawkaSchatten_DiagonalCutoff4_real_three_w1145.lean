-- Prove2me | Theorems.hex_0f.hex_bf.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1145
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1145
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:32:58.811433+00:00
-- url     : https://prove2.me/theorems/0fbfbe2b-3014-4d5d-beb2-95ec656ad183
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8337/2048 ≤ p ≤ 4169/1024
-- statement:
--   For every real p in [8337/2048,4169/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1145 (p : ℝ) (hpa : (8337/2048 : ℝ) ≤ p) (hpb : p ≤ (4169/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
