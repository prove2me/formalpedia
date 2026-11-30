-- Prove2me | Theorems.hex_1e.hex_0e.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1015
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1015
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:17:26.701567+00:00
-- url     : https://prove2.me/theorems/1e0ea7e1-d7ff-4993-995a-98d25b1d9a9e
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8207/2048 ≤ p ≤ 513/128
-- statement:
--   For every real p in [8207/2048,513/128], the campaign cyclic constant satisfies the Hlawka inequality for all triples in real dimension three. There are no localization or sign hypotheses.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1015 (p : ℝ) (hpa : (8207/2048 : ℝ) ≤ p) (hpb : p ≤ (513/128 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
