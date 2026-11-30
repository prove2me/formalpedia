-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.real_three_320_to_330
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T08:49:07.120691+00:00
-- url     : https://prove2.me/submissions/ddc32ee3-d764-44fe-9b4f-cbf5f4e6b993

import Theorems.hex_61.hex_24.Thm_Hlawka320_band0
import Theorems.hex_4f.hex_e9.Thm_Hlawka320_band1
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (16/5:ℝ)≤p → p≤33/10 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp hEnd
  by_cases hMid : p≤(13/4:ℝ)
  · exact Hlawka320.band0 p hp hMid
  · exact Hlawka320.band1 p (le_of_not_ge hMid) hEnd

#print axioms solution
