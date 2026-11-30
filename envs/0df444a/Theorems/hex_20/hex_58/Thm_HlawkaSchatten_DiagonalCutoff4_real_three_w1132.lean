-- Prove2me | Theorems.hex_20.hex_58.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1132
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1132
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:26:18.502603+00:00
-- url     : https://prove2.me/theorems/20586260-2620-44de-9108-84b620473b3b
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 2081/512 ≤ p ≤ 8325/2048
-- statement:
--   For every real p in [2081/512,8325/2048], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1132 (p : ℝ) (hpa : (2081/512 : ℝ) ≤ p) (hpb : p ≤ (8325/2048 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
