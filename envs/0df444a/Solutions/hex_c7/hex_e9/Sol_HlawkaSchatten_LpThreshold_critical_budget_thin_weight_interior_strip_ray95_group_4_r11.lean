-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_4_r11
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:06:34.825508+00:00
-- url     : https://prove2.me/submissions/3c33ac15-2af7-417c-867d-eeccbcde5b40

import Theorems.hex_ae.hex_44.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
theorem solution :
    ∀ x y : ℝ, (((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (23/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)]]
      let A : Fin 11 → Fin 3 → ℚ := ![![(146656837/1000000000:ℚ), (40140753/100000000:ℚ), (451935633/1000000000:ℚ)], ![(127083169/1000000000:ℚ), (209719733/500000000:ℚ), (90695473/200000000:ℚ)], ![(127831359/1000000000:ℚ), (403701079/1000000000:ℚ), (234233781/500000000:ℚ)], ![(29559011/200000000:ℚ), (390854663/1000000000:ℚ), (230675141/500000000:ℚ)], ![(111336093/1000000000:ℚ), (427437439/1000000000:ℚ), (115306617/250000000:ℚ)], ![(4483857/31250000:ℚ), (391279429/1000000000:ℚ), (465237147/1000000000:ℚ)], ![(143663039/1000000000:ℚ), (193771719/500000000:ℚ), (468793523/1000000000:ℚ)], ![(1997337/15625000:ℚ), (387638067/1000000000:ℚ), (96906473/200000000:ℚ)], ![(27776581/250000000:ℚ), (423619329/1000000000:ℚ), (465274347/1000000000:ℚ)], ![(53772173/500000000:ℚ), (423710177/1000000000:ℚ), (468745477/1000000000:ℚ)], ![(54022101/500000000:ℚ), (203586687/500000000:ℚ), (60597803/125000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 11,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨hxl, hxu⟩ := hx
  obtain ⟨hyl, hyu⟩ := hy
  norm_num at hxl hxu hyl hyu
  exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_4 x y (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
