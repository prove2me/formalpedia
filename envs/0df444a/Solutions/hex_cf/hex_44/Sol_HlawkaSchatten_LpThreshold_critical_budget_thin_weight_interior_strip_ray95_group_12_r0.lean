-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_12_r0
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:05:56.626395+00:00
-- url     : https://prove2.me/submissions/4214d9db-5b03-4cff-8bdb-99abdb4e5c5d

import Theorems.hex_be.hex_7d.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_12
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
      let W : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (279/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (121/800:ℚ), (11/800:ℚ)], ![(379/800:ℚ), (73/200:ℚ), (121/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (121/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (23/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(178878993/1000000000:ℚ), (366092381/1000000000:ℚ), (227514313/500000000:ℚ)], ![(3263361/20000000:ℚ), (382558437/1000000000:ℚ), (454273513/1000000000:ℚ)], ![(16311357/100000000:ℚ), (185393891/500000000:ℚ), (58262331/125000000:ℚ)], ![(159846969/1000000000:ℚ), (369273899/1000000000:ℚ), (117719783/250000000:ℚ)], ![(287339/1600000:ℚ), (70854993/200000000:ℚ), (5826727/12500000:ℚ)], ![(19996007/125000000:ℚ), (355207347/1000000000:ℚ), (484824597/1000000000:ℚ)], ![(71838073/500000000:ℚ), (195089277/500000000:ℚ), (4661453/10000000:ℚ)], ![(71926019/500000000:ℚ), (92818911/250000000:ℚ), (242436159/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨hxl, hxu⟩ := hx
  obtain ⟨hyl, hyu⟩ := hy
  norm_num at hxl hxu hyl hyu
  exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_12 x y (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
