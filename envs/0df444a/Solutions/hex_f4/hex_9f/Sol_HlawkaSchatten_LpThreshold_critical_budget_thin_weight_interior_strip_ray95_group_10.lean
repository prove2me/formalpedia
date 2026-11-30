-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T21:03:15.406735+00:00
-- url     : https://prove2.me/submissions/c2ba4f4c-8876-4ee2-8004-5f2ef82c92ad
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_1b.hex_08.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_10_r0
import Theorems.hex_49.hex_93.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_10_r1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (229/800:ℚ), (171/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (229/800:ℚ), (187/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (61/320:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (337/1600:ℚ), (1/100:ℚ)], ![(757/1600:ℚ), (99/320:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (31/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (171/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (117/400:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (3/16:ℚ), (21/1600:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (61/320:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(48119677/200000000:ℚ), (155066151/500000000:ℚ), (449269313/1000000000:ℚ)], ![(60310231/250000000:ℚ), (294478577/1000000000:ℚ), (464280499/1000000000:ℚ)], ![(108157369/500000000:ℚ), (334837251/1000000000:ℚ), (448848011/1000000000:ℚ)], ![(109013427/500000000:ℚ), (317015587/1000000000:ℚ), (464957559/1000000000:ℚ)], ![(42492589/200000000:ℚ), (337638261/1000000000:ℚ), (224949397/500000000:ℚ)], ![(6906031/31250000:ℚ), (312540449/1000000000:ℚ), (466466559/1000000000:ℚ)], ![(55277779/250000000:ℚ), (292895779/1000000000:ℚ), (97198621/200000000:ℚ)], ![(214822507/1000000000:ℚ), (159355633/500000000:ℚ), (466466227/1000000000:ℚ)], ![(39650867/200000000:ℚ), (79639913/250000000:ℚ), (483186013/1000000000:ℚ)], ![(99227469/500000000:ℚ), (315577701/1000000000:ℚ), (485967361/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_10_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_10_r1 x y ⟨hxLo,hxHi⟩ ⟨half,hyHi⟩

#print axioms solution
