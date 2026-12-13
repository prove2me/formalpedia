-- Prove2me | solution 1 for RefractedLevy2010.Bridges.truncatedSpectrallyNegativeExponentLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:41.776253+00:00
-- url     : https://prove2.me/submissions/6a2f2c99-d3f9-42b8-9c81-5a3cdc17ffac

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_1f.hex_95.Thm_AvramDividend_Classical_levy_compensated_jump_integrable_nonneg

open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology NNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0≤θ) (r : ℕ → ℝ) (hr : ∀ n,0≤r n)
    (hR : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => laplaceExponent X.c X.σ (X.ν.restrict (Iic (-r n))) θ) atTop (𝓝 (X.ψ θ)) := by
  let μ := X.ν.restrict (Iio (0:ℝ))
  let f (z : ℝ) := Real.exp (θ*z)-1-θ*z*(Ioo (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) z
  have hFm : Measurable f := by
    dsimp only [f]
    exact (((measurable_id.const_mul θ).exp.sub_const 1).sub
      ((measurable_id.const_mul θ).mul (measurable_const.indicator measurableSet_Ioo)))
  have hF : Integrable f μ := levy_compensated_jump_integrable_nonneg X θ hθ
  have he (n : ℕ) : laplaceExponent X.c X.σ (X.ν.restrict (Iic (-r n))) θ =
      X.c*θ+X.σ^2*θ^2/2+∫ z,(Iic (-r n)).indicator f z ∂μ := by
    rw [integral_indicator measurableSet_Iic]
    unfold laplaceExponent
    rw [Measure.restrict_restrict measurableSet_Iio,Measure.restrict_restrict measurableSet_Iic,
      inter_comm]
    rfl
  simp_rw [he]
  apply Tendsto.const_add
  apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
  · exact fun n => (hFm.indicator measurableSet_Iic).aestronglyMeasurable
  · exact hF.norm
  · intro n
    apply Eventually.of_forall
    intro z
    by_cases hz : z∈Iic (-r n) <;> simp [Set.indicator_apply,hz]
  · filter_upwards [ae_restrict_mem measurableSet_Iio (μ := X.ν)] with z hz
    refine tendsto_const_nhds.congr' ?_
    have hz' : z<0 := hz
    filter_upwards [(tendsto_order.mp hR).2 (-z) (neg_pos.mpr hz')] with n hn
    exact (indicator_of_mem (show z∈Iic (-r n) from by
      change z≤-r n; linarith) f).symm
