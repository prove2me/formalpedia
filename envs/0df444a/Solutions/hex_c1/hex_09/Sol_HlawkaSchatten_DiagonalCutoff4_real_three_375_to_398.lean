-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.real_three_375_to_398
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T16:46:12.14552+00:00
-- url     : https://prove2.me/submissions/ef116891-30b1-4409-9e39-15c7a3ff8cf6

import Theorems.hex_75.hex_05.Thm_Hlawka375_band0
import Theorems.hex_29.hex_14.Thm_Hlawka375_band1
import Theorems.hex_9b.hex_14.Thm_Hlawka375_band2
import Theorems.hex_a4.hex_38.Thm_Hlawka375_band3
import Theorems.hex_e0.hex_4f.Thm_Hlawka375_band4
import Theorems.hex_06.hex_29.Thm_Hlawka375_band5
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (15/4:ℝ)≤p → p≤(199/50:ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp hpLast
  by_cases h0 : p≤(379/100 : ℝ)
  · exact Hlawka375.band0 p hp h0
  by_cases h1 : p≤(191/50 : ℝ)
  · exact Hlawka375.band1 p (le_of_not_ge h0) h1
  by_cases h2 : p≤(193/50 : ℝ)
  · exact Hlawka375.band2 p (le_of_not_ge h1) h2
  by_cases h3 : p≤(39/10 : ℝ)
  · exact Hlawka375.band3 p (le_of_not_ge h2) h3
  by_cases h4 : p≤(197/50 : ℝ)
  · exact Hlawka375.band4 p (le_of_not_ge h3) h4
  exact Hlawka375.band5 p (le_of_not_ge h4) hpLast

#print axioms solution
