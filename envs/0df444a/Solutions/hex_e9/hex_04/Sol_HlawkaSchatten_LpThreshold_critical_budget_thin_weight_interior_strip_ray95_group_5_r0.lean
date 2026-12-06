-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_5_r0
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:06:34.66077+00:00
-- url     : https://prove2.me/submissions/714b62ee-05ae-448b-8dee-aa84ecba81e3

import Theorems.hex_cb.hex_26.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
theorem solution :
    ∀ x y : ℝ, (((-1:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) → (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ)) →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 4 → Fin 4 → ℚ := ![![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)]]
      let A : Fin 4 → Fin 3 → ℚ := ![![(54877007/500000000:ℚ), (436074371/1000000000:ℚ), (90834323/200000000:ℚ)], ![(109956807/1000000000:ℚ), (84169423/200000000:ℚ), (234598039/500000000:ℚ)], ![(9198907/100000000:ℚ), (219514951/500000000:ℚ), (117245257/250000000:ℚ)], ![(46012109/500000000:ℚ), (5312201/12500000:ℚ), (241499851/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 4,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨hxl, hxu⟩ := hx
  obtain ⟨hyl, hyu⟩ := hy
  norm_num at hxl hxu hyl hyu
  exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_5 x y (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
