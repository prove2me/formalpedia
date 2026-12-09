-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.correctedResidualGeneratorBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:00.48093+00:00
-- url     : https://prove2.me/submissions/23f65dd4-9d66-45fd-9701-379a95dc7890

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_30.hex_de.Thm_AvramDividend_Classical_levy_large_negative_jump_unit_integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hσ : L.σ = 0) (f w : ℝ → ℝ) (u : ℝ)
    (hf : ∀ z ∈ Ioo (-1 : ℝ) 0, f (u+z) = w (u+z))
    (hfu : f u = w u) (hdu : deriv f u = deriv w u)
    (hLip : |deriv w u| ≤ 1) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    (hI : L.GeneratorIntegrable w u) :
    (∫ z in Ioo (-1 : ℝ) 0, f (u+z)-f u-deriv f u*z+z^2 ∂L.ν) ≤
      L.generator w u + |L.c| +
      (∫ z in Iic (-1 : ℝ), (1 : ℝ) ∂L.ν) +
      (∫ z in Ioo (-1 : ℝ) 0, z^2 ∂L.ν) := by
  let J := SpectrallyNegativeLevy.generatorIntegrand w u
  let S := Ioo (-1 : ℝ) 0
  let B := Iic (-1 : ℝ)
  have hS : MeasurableSet S := measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Iic
  have hS' : S ⊆ Iio 0 := fun _ hz => hz.2
  have hB' : B ⊆ Iio 0 := fun _ hz => (show _ ≤ (-1 : ℝ) from hz).trans_lt (by norm_num)
  have hdis : Disjoint S B := Set.disjoint_left.mpr (fun z hz hzb => hz.1.not_ge hzb)
  have hUnion : S ∪ B = Iio 0 := by
    ext z
    constructor
    · exact fun hz => hz.elim (fun h => hS' h) (fun h => hB' h)
    · intro hz
      by_cases h : -1 < z
      · exact Or.inl ⟨h,hz⟩
      · exact Or.inr (le_of_not_gt h)
  have hJS : IntegrableOn J S L.ν := hI.mono_set hS'
  have hJB : IntegrableOn J B L.ν := hI.mono_set hB'
  have h2I : IntegrableOn (fun z : ℝ => z^2) S L.ν := by
    apply (levyWeight_integrable L).integrableOn.congr_fun _ hS
    intro z hz
    change min 1 (z^2) = z^2
    rw [min_eq_right]
    have hab : |z| ≤ |(1 : ℝ)| := by
      rw [abs_one]
      exact abs_le.mpr ⟨hz.1.le,hz.2.le.trans zero_le_one⟩
    simpa using sq_le_sq.mpr hab
  have hs : (∫ z in S, f (u+z)-f u-deriv f u*z+z^2 ∂L.ν) =
      (∫ z in S, J z ∂L.ν) + (∫ z in S, z^2 ∂L.ν) := by
    rw [← integral_add hJS h2I]
    apply setIntegral_congr_fun hS
    intro z hz
    have hz' : z ∈ Ioo (-1 : ℝ) 1 := ⟨hz.1,hz.2.trans zero_lt_one⟩
    simp only [hf z hz,hfu,hdu,Pi.add_apply,J,
      SpectrallyNegativeLevy.generatorIntegrand,indicator_of_mem hz',Pi.one_apply,mul_one]
  have hblow : -(∫ z in B, (1 : ℝ) ∂L.ν) ≤ ∫ z in B, J z ∂L.ν := by
    rw [← integral_neg]
    apply integral_mono_ae (levy_large_negative_jump_unit_integrable L).neg hJB
    filter_upwards [ae_restrict_mem (μ := L.ν) hB] with z hz
    have hz' : z ∉ Ioo (-1 : ℝ) 1 := fun hh => hh.1.not_ge hz
    simp only [Pi.neg_apply,J,SpectrallyNegativeLevy.generatorIntegrand,indicator_of_notMem hz',
      mul_zero,sub_zero]
    linarith [(hw (u+z)).1,(hw u).2]
  have hsplit : (∫ z in Iio (0 : ℝ), J z ∂L.ν) =
      (∫ z in S, J z ∂L.ν) + (∫ z in B, J z ∂L.ν) := by
    rw [← hUnion, setIntegral_union hdis hB hJS hJB]
  have hd : -|L.c| ≤ L.c * deriv w u := by
    have h := abs_mul L.c (deriv w u)
    have h' := mul_le_mul_of_nonneg_left hLip (abs_nonneg L.c)
    rw [← h,mul_one] at h'
    exact (abs_le.mp h').1
  change (∫ z in S, _ ∂L.ν) ≤ _
  rw [hs,SpectrallyNegativeLevy.generator,hσ]
  rw [show (∫ y in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand w u y ∂L.ν) =
    (∫ z in Iio (0:ℝ), J z ∂L.ν) from rfl]
  rw [hsplit]
  norm_num only [zero_pow, Nat.succ_ne_zero, zero_div, zero_mul, zero_add]
  linarith
