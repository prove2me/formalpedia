-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.cutoff_375
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T21:55:08.426009+00:00
-- url     : https://prove2.me/submissions/e5138861-fca8-47c6-827c-0506ea6ffef1

import Theorems.hex_c1.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_375_to_398
import Theorems.hex_ff.hex_2b.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_398_to_four
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (15/4:ℝ)≤p →
      IsLeast {C : ℝ | ∀ n : ℕ,
        HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  intro p hp
  by_cases hFour : 4≤p
  · exact HlawkaSchatten.DiagonalCutoff4.cutoff4 p hFour
  have hp' : 1<p := (by norm_num : (1:ℝ)<15/4).trans_le hp
  apply HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p hp'
  by_cases hp398 : (199/50:ℝ)≤p
  · exact HlawkaSchatten.DiagonalCutoff4.real_three_398_to_four p hp398 (le_of_not_ge hFour)
  · exact HlawkaSchatten.DiagonalCutoff4.real_three_375_to_398 p hp (le_of_not_ge hp398)

#print axioms solution
