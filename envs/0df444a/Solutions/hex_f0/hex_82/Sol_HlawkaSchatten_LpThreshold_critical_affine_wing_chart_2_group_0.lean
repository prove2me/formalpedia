-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T15:56:15.016078+00:00
-- url     : https://prove2.me/submissions/3035569d-9d80-4452-9fc0-b09166ff7534
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_9c.hex_cb.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_2_group_0_split_000
import Theorems.hex_f2.hex_a2.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_2_group_0_split_001
import Theorems.hex_a8.hex_9a.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_2_group_0_split_010
import Theorems.hex_b8.hex_d4.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_2_group_0_split_011
import Theorems.hex_f4.hex_22.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_2_group_0_split_10
import Theorems.hex_25.hex_75.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_2_group_0_split_110
import Theorems.hex_3c.hex_5f.Thm_HlawkaSchatten_LpThreshold_critical_affine_wing_chart_2_group_0_split_111
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ h τ t : ℝ, 3/50 ≤ h → h ≤ 2/11 → 13/100 ≤ τ → τ ≤ 1/2 → 0 ≤ t → t ≤ 1 →
      h≤τ → (87/1250)*(2-h)≤τ → ¬(6/53<h ∧ (1/10)*(2-h)<τ) →
      let q := Real.log 3/Real.log 2
      let p := 1/(q-1)
      let a := -239/500-(227/250)*τ+(3277/1000)*h
      let b := 213/500+(713/500)*τ-(3237/1000)*h
      let β : Fin 3 → ℝ := ![a,b,1-a-b]
      let u : Fin 3 → ℝ := ![1-h,1-τ,τ]
      let x := t*u 2/u 0
      let y := (1-t)*u 2/u 1
      0<β 2+β 0*x^(p+1)+β 1*y^(p+1)-|x^p+y^p-1|^q := by 
  intro h τ t hh₀ hh₁ hτ₀ hτ₁ ht₀ ht₁ hSort hSmall hRegular
  rcases le_total τ (63/200:ℝ) with cut | cut
  · rcases le_total τ (89/400:ℝ) with cut0 | cut0
    · rcases le_total t (1/2:ℝ) with cut00 | cut00
      · exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0_split_000 h τ t hh₀ hh₁ hτ₀ cut0 ht₀ cut00 hSort hSmall hRegular
      · exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0_split_001 h τ t hh₀ hh₁ hτ₀ cut0 cut00 ht₁ hSort hSmall hRegular
    · rcases le_total t (1/2:ℝ) with cut01 | cut01
      · exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0_split_010 h τ t hh₀ hh₁ cut0 cut ht₀ cut01 hSort hSmall hRegular
      · exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0_split_011 h τ t hh₀ hh₁ cut0 cut cut01 ht₁ hSort hSmall hRegular
  · rcases le_total t (1/2:ℝ) with cut1 | cut1
    · exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0_split_10 h τ t hh₀ hh₁ cut hτ₁ ht₀ cut1 hSort hSmall hRegular
    · rcases le_total τ (163/400:ℝ) with cut11 | cut11
      · exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0_split_110 h τ t hh₀ hh₁ cut cut11 cut1 ht₁ hSort hSmall hRegular
      · exact HlawkaSchatten.LpThreshold.critical_affine_wing_chart_2_group_0_split_111 h τ t hh₀ hh₁ cut11 hτ₁ cut1 ht₁ hSort hSmall hRegular

#print axioms solution
