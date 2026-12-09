-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.shiftedJumpProductIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:58:36.941765+00:00
-- url     : https://prove2.me/submissions/7597b195-a5c9-4c9f-b711-8690deb0b041

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (g ρ w : ℝ → ℝ)
    (ε x : ℝ) (hg : Measurable g) (hρ : Measurable ρ)
    (hmw : Measurable w) (hw : IntegrableOn w (Iio (0:ℝ)) L.ν)
    (hρi : IntegrableOn ρ (Ioo 0 ε)) (hN : SFinite (L.ν.restrict (Iio (0:ℝ))))
    (hb : ∀ t ∈ Ioo (0:ℝ) ε, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand g (x+t) z‖ ≤ w z) :
    Integrable (fun z : ℝ × ℝ => ρ z.2*SpectrallyNegativeLevy.generatorIntegrand g (x+z.2) z.1)
      ((L.ν.restrict (Iio (0:ℝ))).prod ((volume : Measure ℝ).restrict (Ioo 0 ε))) := by
  let μ := L.ν.restrict (Iio (0:ℝ))
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) ε)
  letI : SFinite μ := hN
  letI : IsFiniteMeasure V := ⟨by
    change ((volume : Measure ℝ).restrict (Ioo 0 ε)) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let J (z : ℝ × ℝ) := ρ z.2*SpectrallyNegativeLevy.generatorIntegrand g (x+z.2) z.1
  have hm : Measurable J := by
    refine (hρ.comp measurable_snd).mul ?_
    unfold SpectrallyNegativeLevy.generatorIntegrand
    have H : Measurable (fun z : ℝ × ℝ => x+z.2) := measurable_const.add measurable_snd
    exact ((hg.comp (H.add measurable_fst)).sub (hg.comp H)).sub
      ((((measurable_deriv _).comp H).mul measurable_fst).mul
      ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst))
  have hd : Integrable (fun z : ℝ × ℝ => w z.1*ρ z.2) (μ.prod V) := hw.mul_prod hρi
  apply hd.mono hm.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_le hm.norm ((hmw.comp measurable_fst).mul (hρ.comp measurable_snd)).norm)).2
  filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with z hz
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  change ‖ρ t*SpectrallyNegativeLevy.generatorIntegrand g (x+t) z‖ ≤ ‖w z*ρ t‖
  rw [norm_mul,norm_mul,mul_comm ‖w z‖]
  exact mul_le_mul_of_nonneg_left ((hb t ht z hz).trans (le_abs_self _)) (norm_nonneg _)
