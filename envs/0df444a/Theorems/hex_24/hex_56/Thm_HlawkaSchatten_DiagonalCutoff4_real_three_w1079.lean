-- Prove2me | Theorems.hex_24.hex_56.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1079
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1079
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:48:13.112998+00:00
-- url     : https://prove2.me/theorems/24560a6d-83b5-4bbf-97e3-51c04a99a1ff
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8271/2048 ≤ p ≤ 517/128
-- statement:
--   For every real p in [8271/2048,517/128], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1079 (p : ℝ) (hpa : (8271/2048 : ℝ) ≤ p) (hpb : p ≤ (517/128 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
