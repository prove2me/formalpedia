-- Prove2me | solution 2 for HlawkaSchatten.DiagonalCutoff4.real_three_light_through_330
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T08:35:29.116905+00:00
-- url     : https://prove2.me/submissions/622c30fc-291f-4a4b-8d4a-d44007c97da6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f0.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_320_to_330
import Theorems.hex_25.hex_19.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_light_through_320
import Mathlib.Tactic.Ring
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, Real.log 3 / Real.log (3/2) ≤ p → p ≤ (33/10:ℝ) →
      ∀ x y z : Fin 3 → ℝ,
        lpNorm p x + lpNorm p y + lpNorm p z = 1 →
        lpNorm p x ≤ lpNorm p (x+y+z) →
        lpNorm p y ≤ lpNorm p (x+y+z) →
        lpNorm p z ≤ lpNorm p (x+y+z) →
        lpNorm p (x+y+z) < (2*cyclicConstant p-1)^(1-p/(p-1)) →
        0 ≤ hlawkaDeficit p (cyclicConstant p) x y z := by
  intro p hp hEnd x y z hSum hx hy hz hTotal
  by_cases h : (16/5:ℝ)≤p
  · have eq : hlawkaDeficit p (cyclicConstant p) x y z =
        cyclicConstant p * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
      unfold hlawkaDeficit pairGapSum pairGap tripleGap
      ring
    rw [eq]
    exact sub_nonneg.mpr (HlawkaSchatten.DiagonalCutoff4.real_three_320_to_330 p h hEnd x y z)
  · exact HlawkaSchatten.DiagonalCutoff4.real_three_light_through_320 p hp (le_of_not_ge h) x y z hSum hx hy hz hTotal

#print axioms solution
