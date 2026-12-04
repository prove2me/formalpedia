-- Prove2me | solution 1 for PI.AprimeInfW.CVI.ratio_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:04:14.814947+00:00
-- url     : https://prove2.me/submissions/48311de7-ffc3-431d-9389-2ae41999a2c4

import Mathlib
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_3d.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpTop
import Definitions.hex_a6.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayValId
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Filter Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped ENNReal
open PI.AprimeInfW.CVI
namespace PI.AprimeInfW.CVI
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (g : E → ℝ) (hg : ContinuousAt g 0) :
    Tendsto (fun ρ : ℝ => (∫⁻ p in ball (0 : E) ρ, ENNReal.ofReal (g p) ∂μ).toReal / (μ (ball (0 : E) ρ)).toReal)
      (𝓝[>] 0) (𝓝 (max (g 0) 0)) := by
  set c := max (g 0) 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  have hofr : ∀ p, ENNReal.ofReal (g p) = ENNReal.ofReal (max (g p) 0) := by
    intro p
    rcases le_total (g p) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hg (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun ρ hρ hρδ => ?_⟩
  have hρ0 : 0 < ρ := hρ
  have hρδ' : ρ < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ0] at hρδ
    exact hρδ
  have hbd : ∀ p ∈ ball (0 : E) ρ, |max (g p) 0 - c| < ε / 2 := by
    intro p hp
    have h1 : dist p 0 < δ := lt_trans (mem_ball.1 hp) hρδ'
    have h2 := hδg h1
    rw [Real.dist_eq] at h2
    exact lt_of_le_of_lt (abs_max_sub_max_le_abs _ _ _) h2
  have hBpos : μ (ball (0 : E) ρ) ≠ 0 := (measure_ball_pos μ 0 hρ0).ne'
  have hBfin : μ (ball (0 : E) ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hBr : 0 < (μ (ball (0 : E) ρ)).toReal := ENNReal.toReal_pos hBpos hBfin
  have hup : ∫⁻ p in ball (0 : E) ρ, ENNReal.ofReal (g p) ∂μ ≤
      ENNReal.ofReal (c + ε / 2) * μ (ball (0 : E) ρ) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun p hp => ?_
    rw [hofr]
    apply ENNReal.ofReal_le_ofReal
    have := hbd p hp
    rw [abs_lt] at this
    linarith
  have hlo : ENNReal.ofReal (c - ε / 2) * μ (ball (0 : E) ρ) ≤
      ∫⁻ p in ball (0 : E) ρ, ENNReal.ofReal (g p) ∂μ := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun p hp => ?_
    rw [hofr]
    apply ENNReal.ofReal_le_ofReal
    have := hbd p hp
    rw [abs_lt] at this
    linarith
  have hfin : ENNReal.ofReal (c + ε / 2) * μ (ball (0 : E) ρ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin
  have hup' := ENNReal.toReal_mono hfin hup
  have hlo' := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin hup) hlo
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hup'
  rw [ENNReal.toReal_mul] at hlo'
  have hlo'' : (c - ε / 2) * (μ (ball (0 : E) ρ)).toReal ≤
      (∫⁻ p in ball (0 : E) ρ, ENNReal.ofReal (g p) ∂μ).toReal := by
    refine le_trans ?_ hlo'
    apply mul_le_mul_of_nonneg_right _ hBr.le
    rw [ENNReal.toReal_ofReal']
    exact le_max_left _ _
  have hA1 : c - ε / 2 ≤ (∫⁻ p in ball (0 : E) ρ, ENNReal.ofReal (g p) ∂μ).toReal / (μ (ball (0 : E) ρ)).toReal := by
    rw [le_div_iff₀ hBr]
    exact hlo''
  have hA2 : (∫⁻ p in ball (0 : E) ρ, ENNReal.ofReal (g p) ∂μ).toReal / (μ (ball (0 : E) ρ)).toReal ≤ c + ε / 2 := by
    rw [div_le_iff₀ hBr]
    exact hup'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
end PI.AprimeInfW.CVI
