-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T20:57:09.065779+00:00
-- url     : https://prove2.me/submissions/c520681b-fcfc-4388-8e2a-267ca6039467
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_38.hex_67.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_6_r0
import Theorems.hex_93.hex_94.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_6_r1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 7 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)]]
      let A : Fin 7 → Fin 3 → ℚ := ![![(11498911/100000000:ℚ), (443548539/1000000000:ℚ), (441462351/1000000000:ℚ)], ![(95341261/1000000000:ℚ), (451590919/1000000000:ℚ), (22653391/50000000:ℚ)], ![(2978373/31250000:ℚ), (445628211/1000000000:ℚ), (459063853/1000000000:ℚ)], ![(87306257/1000000000:ℚ), (45046359/100000000:ℚ), (462230153/1000000000:ℚ)], ![(87529831/1000000000:ℚ), (447725433/1000000000:ℚ), (14523273/31250000:ℚ)], ![(3735461/62500000:ℚ), (23591987/50000000:ℚ), (117098221/250000000:ℚ)], ![(59844901/1000000000:ℚ), (117336649/250000000:ℚ), (470808503/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 7,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_6_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_6_r1 x y ⟨hxLo,hxHi⟩ ⟨half,hyHi⟩

#print axioms solution
