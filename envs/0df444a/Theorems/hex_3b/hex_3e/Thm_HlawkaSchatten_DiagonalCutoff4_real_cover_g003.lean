-- Prove2me | Theorems.hex_3b.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_real_cover_g003
-- name    : HlawkaSchatten.DiagonalCutoff4.real_cover_g003
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:51:35.899004+00:00
-- url     : https://prove2.me/theorems/3b3e19c0-51b5-4aa8-a32c-c142a8b3b853
-- title:
--   Sharp diagonal Hlawka real-three interval cover 4
-- statement:
--   The sharp cyclic constant satisfies the Hlawka inequality in real dimension three for every real p in [259/64,65/16].
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff4.real_cover_g003 (p : ℝ) (hpa : (259/64 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
