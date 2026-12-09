-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.primitiveGeneratorDerivativeOffOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:05:50.686989+00:00
-- url     : https://prove2.me/submissions/cf67325f-ae4a-41c6-a124-bd2b3966eeb1

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_94.hex_a4.Thm_Renaud2019_Parisian_Bridges_integrableJumpEnvelopeOnBand
import Theorems.hex_41.hex_7f.Thm_Renaud2019_Parisian_Bridges_generatorDifferentiationOfPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g : ℝ → ℝ) (N : ℝ) (hN : 0 ≤ N) (hg : Continuous g) (hB : ∀ y, ‖g y‖ ≤ N)
    (hF : ∀ y, HasDerivAt F (g y) y) (hIF : ∀ y, L.GeneratorIntegrable F y)
    (hC : ∀ y ≠ 0, ContDiffAt ℝ 1 g y)
    (hCC : ¬ L.BoundedVariation → ∀ y ≠ 0, ContDiffAt ℝ 2 g y) :
    ∀ x ≠ 0, L.GeneratorIntegrable g x ∧ HasDerivAt (L.generator F) (L.generator g x) x := by
  intro x hx
  let δ : ℝ := min 1 (|x|/4)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (abs_pos.mpr hx) (by norm_num))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ |x|/4 := min_le_right _ _
  let a := x-δ
  let b := x+δ
  let S := Icc a b
  have ha (y : ℝ) (hy : y ∈ Icc (a-δ) b) : y ≠ 0 := by
    intro hyz
    change x-δ-δ ≤ y ∧ y ≤ x+δ at hy
    rcases lt_or_gt_of_ne hx with h|h
    · rw [abs_of_neg h] at hδ₂
      linarith [hy.2]
    · rw [abs_of_pos h] at hδ₂
      linarith [hy.1]
  have H (y : ℝ) (hy : y ∈ S) : y ∈ Icc (a-δ) b := ⟨by linarith [hy.1],hy.2⟩
  have hD₁ (y : ℝ) (hy : y ∈ Icc (a-δ) b) : ContDiffAt ℝ 0 (deriv g) y :=
    (hC y (ha y hy)).derivWithin (m := 0) (by norm_num)
  have hD₂ (h : ¬ L.BoundedVariation) (y : ℝ) (hy : y ∈ Icc (a-δ) b) :
      ContDiffAt ℝ 1 (deriv g) y :=
    (hCC h y (ha y hy)).derivWithin (m := 1) (by norm_num)
  obtain ⟨w,_,hInt,hw⟩ := Renaud2019.Parisian.Bridges.integrableJumpEnvelopeOnBand L g
    a b δ N hδ hδ₁ hN (fun y hy => (hC y (ha y hy)).differentiableAt_one)
    (fun y hy => (hD₁ y hy).continuousAt.continuousWithinAt)
    (fun h y hy => (hD₂ h y hy).differentiableAt_one)
    (fun h y hy => ((hD₂ h y hy).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
    (fun y _ => hB y)
  have hxS : x ∈ S := ⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩
  have hS : S ∈ 𝓝 x := Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  have hGauss (h : L.σ ≠ 0) :
      HasDerivAt (iteratedDeriv 2 F) (iteratedDeriv 2 g x) x := by
    have hFit : ¬ L.BoundedVariation := fun H => h H.1
    have hFG : deriv F = g := funext (fun z => (hF z).deriv)
    simp only [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_one,iteratedDeriv_zero,hFG]
    exact (hD₂ hFit x (H _ hxS)).differentiableAt_one.hasDerivAt
  have hm : Measurable (SpectrallyNegativeLevy.generatorIntegrand g x) :=
    (((hg.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).sub
      ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo)))
  refine ⟨?_, Renaud2019.Parisian.Bridges.generatorDifferentiationOfPrimitive L F g hF x S hxS hS
    (fun y hy => (hC y (ha y (H y hy))).differentiableAt_one) hGauss (hIF x) w hInt hw⟩
  apply hInt.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with z hz
  exact hw x hxS z hz
