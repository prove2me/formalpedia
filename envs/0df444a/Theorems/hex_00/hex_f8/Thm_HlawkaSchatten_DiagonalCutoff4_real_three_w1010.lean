-- Prove2me | Theorems.hex_00.hex_f8.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1010
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1010
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:16:59.009478+00:00
-- url     : https://prove2.me/theorems/00f8f78f-53f7-4508-af9a-da2d65967349
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 4101/1024 ≤ p ≤ 8203/2048
-- statement:
--   For every real p in [4101/1024,8203/2048], the campaign cyclic constant satisfies the Hlawka inequality for all triples in real dimension three. There are no localization or sign hypotheses.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1010 (p : ℝ) (hpa : (4101/1024 : ℝ) ≤ p) (hpb : p ≤ (8203/2048 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
