-- Prove2me | Theorems.hex_3a.hex_2e.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1770
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1770
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T01:06:31.971375+00:00
-- url     : https://prove2.me/theorems/3a2e5cec-5e62-4b73-8c57-7c774196bb3d
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 6079/1024 ≤ p ≤ 6095/1024
-- statement:
--   For every real p in [6079/1024,6095/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1770 (p : ℝ) (hpa : (6079/1024 : ℝ) ≤ p) (hpb : p ≤ (6095/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
