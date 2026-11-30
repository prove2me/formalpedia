-- Prove2me | Theorems.hex_36.hex_76.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_w1081
-- name    : HlawkaSchatten.DiagonalCutoff4.real_three_w1081
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:49:13.511293+00:00
-- url     : https://prove2.me/theorems/3676f781-9231-4b51-a129-c445e705cd62
-- title:
--   Sharp diagonal Hlawka inequality in real dimension three for 8273/2048 ≤ p ≤ 4137/1024
-- statement:
--   For every real p in [8273/2048,4137/1024], the campaign cyclic constant satisfies the Hlawka inequality for every triple in real dimension three. No sign or localization assumption is imposed.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten

theorem HlawkaSchatten.DiagonalCutoff4.real_three_w1081 (p : ℝ) (hpa : (8273/2048 : ℝ) ≤ p) (hpb : p ≤ (4137/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
