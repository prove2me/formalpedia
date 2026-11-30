-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.cutoff_350
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T00:58:09.441219+00:00
-- url     : https://prove2.me/submissions/d24f53b1-b75c-4dfc-ad81-3a12ee782e00

import Theorems.hex_c2.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_375
import Theorems.hex_13.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_350_to_375
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (7/2:ℝ)≤p →
      IsLeast {C : ℝ | ∀ n : ℕ,
        HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  intro p hp
  by_cases hUpper : (15/4:ℝ)≤p
  · exact HlawkaSchatten.DiagonalCutoff4.cutoff_375 p hUpper
  · apply HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p ((by norm_num : (1:ℝ)<7/2).trans_le hp)
    exact HlawkaSchatten.DiagonalCutoff4.real_three_350_to_375 p hp (le_of_not_ge hUpper)

#print axioms solution
