-- Prove2me | solution 1 for LogSobolev.T_value_in_dualEntropySet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:06.885836+00:00
-- url     : https://prove2.me/submissions/9aeb75d7-05f5-4bfe-a0de-0f42d65ada5f

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
attribute [local simp] LogSobolev.logExtendedReal_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_nn : 0 ≤ᵐ[μ] Y)
    (T : Ω → ℝ) (hT_meas : Measurable T) (hT_nn : 0 ≤ᵐ[μ] T)
    (hT_int : Integrable T μ) (hT_mean_pos : 0 < ∫ ω, T ω ∂μ)
    (hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω)
    (hYlogT_int : Integrable (fun ω => Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ))) μ) :
    ∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ ∈ dualEntropySet μ Y := by
  -- Define U = log T - log E[T] on {T > 0}, ⊥ on {T = 0}
  let mean := ∫ ω, T ω ∂μ
  let U : Ω → EReal := fun ω => if 0 < T ω then ((Real.log (T ω) - Real.log mean) : ℝ) else ⊥
  -- Define the real-valued part
  let u : Ω → ℝ := fun ω => if 0 < T ω then Real.log (T ω) - Real.log mean else 0
  refine ⟨U, ?_, ?_, u, ?_, ?_, ?_, ?_⟩
  · -- U is measurable
    apply Measurable.ite
    · exact measurableSet_lt measurable_const hT_meas
    · exact (hT_meas.log.sub measurable_const).coe_real_ereal
    · exact measurable_const
  · -- E[e^U] = 1
    -- The key: e^U = T/mean on {T > 0}, 0 on {T = 0}
    unfold expIntegralEReal
    have h_exp : ∀ᵐ ω ∂μ, (U ω).exp = ENNReal.ofReal (T ω / mean) := by
      filter_upwards [hT_nn] with ω hT_nn_ω
      simp only [U]
      split_ifs with hT_pos
      · rw [EReal.exp_coe, Real.exp_sub, Real.exp_log hT_pos, Real.exp_log hT_mean_pos]
      · rw [EReal.exp_bot]
        have hT_zero : T ω = 0 := le_antisymm (le_of_not_gt hT_pos) hT_nn_ω
        simp [hT_zero]
    rw [lintegral_congr_ae h_exp]
    rw [← ENNReal.ofReal_one]
    have h_div : ∫ ω, T ω / mean ∂μ = 1 := by
      have : (∫ ω, T ω / mean ∂μ) = (∫ ω, mean⁻¹ * T ω ∂μ) := by
        apply integral_congr_ae
        filter_upwards with ω
        ring
      rw [this, integral_const_mul]
      simp only [mean]
      rw [mul_comm, mul_inv_cancel₀ (ne_of_gt hT_mean_pos)]
    rw [← h_div]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact hT_int.div_const _
    · filter_upwards [hT_nn] with ω hω
      exact div_nonneg hω (le_of_lt hT_mean_pos)
  · -- u is measurable
    apply Measurable.ite
    · exact measurableSet_lt measurable_const hT_meas
    · exact hT_meas.log.sub measurable_const
    · exact measurable_const
  · -- U = u on {Y > 0}
    filter_upwards [hT_pos_on_Y] with ω hT_pos_ω
    intro hY_pos
    simp only [U, u, if_pos (hT_pos_ω hY_pos)]
  · -- u * Y is integrable
    have h_eq : (fun ω => u ω * Y ω) =ᵐ[μ]
        (fun ω => Y ω * (Real.log (T ω) - Real.log mean)) := by
      filter_upwards [hT_nn, hY_nn, hT_pos_on_Y] with ω hT_nn_ω hY_nn_ω hT_pos_ω
      simp only [u]
      by_cases hY_pos : 0 < Y ω
      · rw [if_pos (hT_pos_ω hY_pos)]
        ring
      · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
        simp [hY_zero]
    exact Integrable.congr hYlogT_int h_eq.symm
  · -- x = ∫ u * Y
    have h_eq : (fun ω => u ω * Y ω) =ᵐ[μ]
        (fun ω => Y ω * (Real.log (T ω) - Real.log mean)) := by
      filter_upwards [hT_nn, hY_nn, hT_pos_on_Y] with ω hT_nn_ω hY_nn_ω hT_pos_ω
      simp only [u]
      by_cases hY_pos : 0 < Y ω
      · rw [if_pos (hT_pos_ω hY_pos)]
        ring
      · have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
        simp [hY_zero]
    rw [integral_congr_ae h_eq]
end LogSobolev
