-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.cutoff_310
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T22:15:47.685494+00:00
-- url     : https://prove2.me/submissions/330d28c4-540b-4241-b7d6-f73dd33099f6

import Theorems.hex_11.hex_08.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_320
import Theorems.hex_be.hex_60.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_310_to_320
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (31/10:ℝ)≤p →
      IsLeast {C : ℝ | ∀ n : ℕ,
        HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  intro p hp
  by_cases hUpper : (16/5:ℝ)≤p
  · exact HlawkaSchatten.DiagonalCutoff4.cutoff_320 p hUpper
  · apply HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p ((by norm_num : (1:ℝ)<31/10).trans_le hp)
    exact HlawkaSchatten.DiagonalCutoff4.real_three_310_to_320 p hp (le_of_not_ge hUpper)

#print axioms solution
