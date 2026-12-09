-- Prove2me | solution 1 for Noba2021.Bridges.lowerExitDiscountRightContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:44:12.463465+00:00
-- url     : https://prove2.me/submissions/f0a37b7b-8da9-4fa9-8cd6-d4f8393bdbc7

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1b.hex_f3.Thm_Noba2021_Bridges_lowerReflectedUpperStopping
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_6f.hex_b4.Thm_Noba2021_Bridges_strictPassageRightLevelContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q x a : ℝ) (hq : 0 < q) :
    ContinuousWithinAt (nuX M q x) (Ioi a) a := by
  let G (a : ℝ) (ω : Ω) := disc q (firstAbove (lower M x) a ω)
  have hc := Noba2021.Bridges.discountContinuous q hq
  have hm (a : ℝ) : Measurable (G a) := by
    have H := Noba2021.Bridges.lowerReflectedUpperStopping M a x
    exact hc.measurable.comp (H.measurable.mono H.measurableSpace_le le_rfl)
  have hDq := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
  have hb (a : ℝ) (ω : Ω) : ‖G a ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hDq _).1]
    exact (hDq _).2
  change Tendsto (fun b => ∫ ω, G b ω ∂P) (𝓝[>] a) (𝓝 (∫ ω, G a ω ∂P))
  exact tendsto_integral_filter_of_dominated_convergence (μ:=P) (l:=𝓝[>] a) (F:=G)
    (f:=G a) (fun _ => 1)
    (Eventually.of_forall (fun i => (hm i).aestronglyMeasurable))
    (Eventually.of_forall (fun i => Eventually.of_forall (hb i))) (integrable_const _)
    (Eventually.of_forall fun ω => hc.continuousAt.tendsto.comp
      (Noba2021.Bridges.strictPassageRightLevelContinuous (fun t => lower M x t ω) a))
