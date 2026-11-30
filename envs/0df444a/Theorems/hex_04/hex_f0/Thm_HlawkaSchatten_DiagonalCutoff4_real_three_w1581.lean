-- Prove2me | Theorems.hex_04.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1581
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1581
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:28:52.256062+00:00
-- url     : https://prove2.me/theorems/04f0233e-1e05-4860-b20e-c550a799479f
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 4657/1024 ≤ p ≤ 4659/1024
-- statement:
--   For every real p in [4657/1024,4659/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1581 (p : ℝ) (hpa : (4657/1024 : ℝ) ≤ p) (hpb : p ≤ (4659/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
