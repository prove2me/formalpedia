-- Prove2me | solution 1 for Mata2024.Bridges.alternatingWidthRenewalContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:46:09.03786+00:00
-- url     : https://prove2.me/submissions/1617c4b2-404a-459b-88c2-50ea3183b0e5

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ea.hex_ba.Thm_Noba2021_Bridges_lowerExitDiscountRightContinuous
import Theorems.hex_60.hex_b5.Thm_Noba2021_Bridges_drawdownDiscountRightLevelContinuous
import Theorems.hex_f5.hex_96.Thm_Noba2021_Bridges_discountedBarrierDenominator
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q x a : ℝ) (hq : 0<q) (ha : 0<a) :
    let den (b : ℝ) := 1-nu M q b*nuX M q 0 b
    let l (b : ℝ) := nuX M q x b / den b
    let r (b : ℝ) := nuX M q x b*nu M q b / den b
    0 < den a ∧
    Tendsto (fun ε : ℝ => l (a+ε)) (𝓝[>]0) (𝓝 (l a)) ∧
    Tendsto (fun ε : ℝ => r (a+ε)) (𝓝[>]0) (𝓝 (r a)) := by
  dsimp only
  let den (b : ℝ) := 1-nu M q b*nuX M q 0 b
  let l (b : ℝ) := nuX M q x b/den b
  let r (b : ℝ) := nuX M q x b*nu M q b/den b
  have hn := Noba2021.Bridges.drawdownDiscountRightLevelContinuous M q hq a
  have h₀ := Noba2021.Bridges.lowerExitDiscountRightContinuous M q 0 a hq
  have hx := Noba2021.Bridges.lowerExitDiscountRightContinuous M q x a hq
  have hD : ContinuousWithinAt den (Ioi a) a := continuousWithinAt_const.sub (hn.mul h₀)
  have hpos : 0 < den a := (Noba2021.Bridges.discountedBarrierDenominator M q a hq ha).2.2.2
  have hl : ContinuousWithinAt l (Ioi a) a := hx.div hD hpos.ne'
  have hr : ContinuousWithinAt r (Ioi a) a := (hx.mul hn).div hD hpos.ne'
  have ht : Tendsto (fun ε : ℝ => a+ε) (𝓝[>]0) (𝓝[>]a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Continuous (fun ε : ℝ => a+ε) := continuous_const.add continuous_id
      simpa only [add_zero] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      exact lt_add_of_pos_right _ hε
  exact ⟨hpos,hl.tendsto.comp ht,hr.tendsto.comp ht⟩
