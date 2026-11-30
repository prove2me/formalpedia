-- Prove2me | Theorems.hex_0a.hex_2d.Thm_HlawkaSchatten_DiagonalCutoff4_real_cover_g015
-- name    : HlawkaSchatten.DiagonalCutoff4.real_cover_g015
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:53:58.404078+00:00
-- url     : https://prove2.me/theorems/0a2d7b86-4e8d-462c-a8ec-ab45af81dd29
-- title:
--   Sharp diagonal Hlawka real-three interval cover 16
-- statement:
--   The sharp cyclic constant satisfies the Hlawka inequality in real dimension three for every real p in [4455/1024,4519/1024].
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff4.real_cover_g015 (p : ℝ) (hpa : (4455/1024 : ℝ) ≤ p) (hpb : p ≤ (4519/1024 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
