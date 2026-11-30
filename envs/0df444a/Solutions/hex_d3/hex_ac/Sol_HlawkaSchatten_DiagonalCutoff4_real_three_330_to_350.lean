-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.real_three_330_to_350
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:37:17.456196+00:00
-- url     : https://prove2.me/submissions/b35cee0c-21be-4c1e-852d-a8fa2c504165

import Theorems.hex_1f.hex_5a.Thm_Hlawka330_band0
import Theorems.hex_d3.hex_f4.Thm_Hlawka330_band1
import Theorems.hex_41.hex_82.Thm_Hlawka330_band2
import Theorems.hex_41.hex_85.Thm_Hlawka330_band3
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (33/10:ℝ)≤p → p≤7/2 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp hEnd
  by_cases split0 : p≤(67/20:ℝ)
  · exact Hlawka330.band0 p hp split0
  by_cases split1 : p≤(17/5:ℝ)
  · exact Hlawka330.band1 p (le_of_not_ge split0) split1
  by_cases split2 : p≤(69/20:ℝ)
  · exact Hlawka330.band2 p (le_of_not_ge split1) split2
  exact Hlawka330.band3 p (le_of_not_ge split2) hEnd

#print axioms solution
