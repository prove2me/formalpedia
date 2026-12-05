-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_12_i_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:12:33.05958+00:00
-- url     : https://prove2.me/submissions/83ca1899-b699-41c6-bc2c-271a9684da20

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9b.hex_a2.Thm_Kyprianou_Ch08_StageB_source_stable_upper_before_lower_probability
import Theorems.hex_90.hex_af.Thm_Kyprianou_Ch08_StageB_source_stable_downward_overshoot_beta_prime
import Theorems.hex_7a.hex_27.Thm_Kyprianou_Ch08_StageB_source_terminal_overshoot_markov_subtraction

open MeasureTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : exercise8_12_i := by
  intro Ω m P hProb D α x y hα hα₂ hx hx₁ hy hStable
  letI : IsProbabilityMeasure P := hProb
  let L := tauMinus (shifted D.X x) 0
  let U := tauPlus (shifted D.X x) 1
  have hEq : {w | StableOvershootEvent D.X x y w} =
      {w | L w < U w ∧ -(x + D.X ((L w).untopD 0) w) ≤ y} := by
    ext w
    change (L w < U w ∧ ∃ v : ℝ,
      postPassageValue (shifted D.X x) (L w) w = some v ∧ -v ≤ y) ↔ _
    by_cases hL : L w = ⊤
    · simp [hL, postPassageValue]
    · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hL
      simp [← ht, postPassageValue, shifted]
      intro _
      exact Iff.rfl
  rw [hEq, source_terminal_overshoot_markov_subtraction Ω P D (fun β : ℝ => β^α)
    hStable x 1 y zero_lt_one hx₁.le]
  rw [source_stable_downward_overshoot_beta_prime Ω P D α ⟨hα,hα₂⟩ hStable x y hx hy,
    source_stable_downward_overshoot_beta_prime Ω P D α ⟨hα,hα₂⟩ hStable 1 y zero_lt_one hy,
    source_stable_upper_before_lower_probability Ω P D α x 1 hα hx hx₁.le hStable]
  simp
