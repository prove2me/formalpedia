-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hyperExponentialDriverExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:43:30.773259+00:00
-- url     : https://prove2.me/submissions/91ceb3bf-b138-4f96-afad-d154fea92e79

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_48.hex_6c.Thm_RefractedLevy2010_Bridges_hyperExponentialMixtureTransform
open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal BigOperators Topology Classical
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    {n : ℕ} (c l : ℝ) (A α : Fin (n+1) → ℝ)
    (hl : 0 < l) (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i)
    (hsum : ∑ i, A i = 1) (hBV : X.BoundedVariation) (hc : X.drift = c)
    (hν : X.ν = volume.withDensity (fun y : ℝ => if y < 0 then
      ENNReal.ofReal (l*∑ i,A i*α i*Real.exp (α i*y)) else 0)) :
    ∀ θ ≥ (0:ℝ), X.ψ θ = hyperExponent c l A α θ := by
  intro θ hθ
  let f (t : ℝ) := l*∑ i,A i*α i*Real.exp (α i*t)
  let g (t : ℝ) := if t < 0 then ENNReal.ofReal (f t) else 0
  let μ := X.ν.restrict (Iio (0:ℝ))
  let ν := volume.restrict (Iio (0:ℝ))
  have hfm : Measurable f := by dsimp only [f]; fun_prop
  have hgm : Measurable g := hfm.ennreal_ofReal.ite measurableSet_Iio measurable_const
  have hf0 (t : ℝ) : 0 ≤ f t :=
    mul_nonneg hl.le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hA i).le (hα i).le) (Real.exp_pos _).le)
  have hgTop : ∀ᵐ t ∂ν, g t < ⊤ := Eventually.of_forall fun t => by
    dsimp only [g]
    split <;> simp
  have hgReal : (fun t => (g t).toReal) =ᵐ[ν] f := by
    filter_upwards [ae_restrict_mem measurableSet_Iio (μ := volume)] with t ht
    have ht' : t < 0 := ht
    simp [g,ht',ENNReal.toReal_ofReal (hf0 t)]
  have hμ : μ = ν.withDensity g := by
    dsimp only [μ,ν]
    rw [hν,restrict_withDensity measurableSet_Iio]
  have hE (s : ℝ) (hs : 0 ≤ s) :
      Integrable (fun t => Real.exp (s*t)) μ ∧
      (∫ t, Real.exp (s*t) ∂μ) = l*∑ i,A i*α i/(α i+s) := by
    obtain ⟨hm,hI⟩ := Bridges.hyperExponentialMixtureTransform l s A α hα hs
    rw [hμ]
    refine ⟨?_,?_⟩
    · rw [integrable_withDensity_iff_integrable_smul' hgm hgTop]
      exact hm.congr (hgReal.mono fun t ht => by
        change (g t).toReal = f t at ht
        change f t*Real.exp (s*t) = (g t).toReal*Real.exp (s*t)
        rw [ht])
    · rw [integral_withDensity_eq_integral_toReal_smul hgm hgTop]
      calc
        _ = ∫ t,f t*Real.exp (s*t) ∂ν := integral_congr_ae (hgReal.mono fun t ht => by
          change (g t).toReal = f t at ht
          change (g t).toReal*Real.exp (s*t) = f t*Real.exp (s*t)
          rw [ht])
        _ = _ := hI
  obtain ⟨hEi,hEf⟩ := hE θ hθ
  obtain ⟨hO,hOf⟩ := hE 0 le_rfl
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) μ := by simpa only [zero_mul,Real.exp_zero] using hO
  have hOneI : (∫ _ : ℝ,(1:ℝ) ∂μ) = l := by
    simp only [zero_mul,Real.exp_zero,add_zero,mul_div_cancel_right₀ _ (hα _).ne'] at hOf
    simpa only [hsum,mul_one] using hOf
  let J := (Ioo (-1:ℝ) 1).indicator (fun y => y)
  have hJm : Measurable J := measurable_id.indicator measurableSet_Ioo
  have hJ : Integrable J μ := by
    refine hOne.mono' hJm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioo (-1:ℝ) 1
    · rw [show J t = t from indicator_of_mem ht _,Real.norm_eq_abs,abs_le]
      exact ⟨ht.1.le,ht.2.le⟩
    · simp [J,ht]
  have hJI : (∫ t,J t ∂μ) = ∫ t in Ioo (-1:ℝ) 0,t ∂X.ν := by
    rw [integral_indicator measurableSet_Ioo]
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ioo]
    have he : Ioo (-1:ℝ) 1 ∩ Iio 0 = Ioo (-1:ℝ) 0 := by
      ext t
      simp only [mem_inter_iff,mem_Ioo,mem_Iio]
      constructor
      · exact fun H => ⟨H.1.1,H.2⟩
      · exact fun H => ⟨⟨H.1,H.2.trans zero_lt_one⟩,H.2⟩
    rw [he]
  unfold SpectrallyNegativeLevy.ψ laplaceExponent hyperExponent
  rw [hBV.1]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div,add_zero]
  have hSplit : (fun t => Real.exp (θ*t)-1-θ*t*(Ioo (-1:ℝ) 1).indicator 1 t) =
      (fun t => Real.exp (θ*t)-1)-fun t => θ*J t := by
    funext t
    by_cases ht : t ∈ Ioo (-1:ℝ) 1 <;> simp [J,ht]
  rw [hSplit]
  change X.c*θ + (∫ t, (Real.exp (θ*t)-1)-θ*J t ∂μ) = c*θ-l+l*∑ i,A i*α i/(α i+θ)
  have hI₁ : Integrable (fun t => Real.exp (θ*t)-1) μ := hEi.sub hOne
  have hI₂ : Integrable (fun t => θ*J t) μ := hJ.const_mul θ
  have hSplit₁ := integral_sub hI₁ hI₂
  have hSplit₂ := integral_sub hEi hOne
  try simp only [Pi.sub_apply] at hSplit₁ hSplit₂
  rw [hSplit₁,hSplit₂,integral_const_mul,hEf,hOneI,hJI]
  unfold SpectrallyNegativeLevy.drift at hc
  rw [← hc]
  ring
