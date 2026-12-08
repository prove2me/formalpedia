-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_finite_discounted_source_jump_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:52:45.921892+00:00
-- url     : https://prove2.me/submissions/de270914-1377-44aa-8975-0e01b37dc23f

import Theorems.hex_1e.hex_f1.Thm_LoeffenRenaud2010_Bridges_actual_avram_finite_horizon_large_jump_mean
import Theorems.hex_a0.hex_3b.Thm_LoeffenRenaud2010_Bridges_avram_jump_measure_sigma_finite
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Theorems.hex_15.hex_a7.Thm_LoeffenRenaud2010_Bridges_discounted_time_linear_mass
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

open AvramDividend.Classical

private theorem finiteDiscEnvelope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (κ : Kernel Ω (ℝ≥0 × ℝ)) [IsSFiniteKernel κ] (m : ℝ → ℝ≥0∞) (hm : Measurable m)
    (M : ℝ≥0∞) (hM : M < ⊤)
    (hH : ∀ n : ℕ, (∫⁻ w, ∫⁻ p in Iic ((n+1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ),
      m p.2 ∂(κ w) ∂P) ≤ ((n+1 : ℕ) : ℝ≥0∞) * M)
    (a : ℝ) (ha : 0 < a) :
    (∫⁻ w, ∫⁻ p, m p.2 * ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ))) ∂(κ w) ∂P) < ⊤ := by
  let t (z : Ω × (ℝ≥0 × ℝ)) := z.2.1
  let g (z : Ω × (ℝ≥0 × ℝ)) := m z.2.2
  have ht : Measurable t := measurable_fst.comp measurable_snd
  have hg : Measurable g := hm.comp (measurable_snd.comp measurable_snd)
  let μ := (((P ⊗ₘ κ).withDensity g).map t)
  have he (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ s, f s ∂μ) = ∫⁻ w, ∫⁻ p, m p.2 * f p.1 ∂(κ w) ∂P := by
    change (∫⁻ s, f s ∂Measure.map t ((P ⊗ₘ κ).withDensity g)) = _
    rw [lintegral_map hf ht]
    change (∫⁻ s, (f ∘ t) s ∂(P ⊗ₘ κ).withDensity g) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hg (hf.comp ht)]
    exact Measure.lintegral_compProd (hg.mul (hf.comp ht))
  have hμ (n : ℕ) : μ (Iic ((n+1 : ℕ) : ℝ≥0)) ≤ ((n+1 : ℕ) : ℝ≥0∞) * M := by
    let B := Iic ((n+1 : ℕ) : ℝ≥0)
    have hB : MeasurableSet B := measurableSet_Iic
    have H := he (B.indicator (fun _ => 1)) (measurable_const.indicator hB)
    rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, one_mul] at H
    change μ B ≤ _
    rw [H]
    refine le_trans (le_of_eq ?_) (hH n)
    apply lintegral_congr
    intro w
    rw [← lintegral_indicator (hB.prod MeasurableSet.univ)]
    apply lintegral_congr
    intro p
    by_cases hp : p.1 ∈ B <;> simp [hp,Set.indicator]
  have hf : Measurable (fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-a * (t : ℝ)))) :=
    (Real.continuous_exp.measurable.comp (measurable_coe_nnreal_real.const_mul (-a))).ennreal_ofReal
  rw [← he (fun t => ENNReal.ofReal (Real.exp (-a * (t : ℝ)))) hf]
  exact LoeffenRenaud2010.Bridges.discounted_time_linear_mass μ M hM hμ a ha


theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (a : ℝ) (ha : 0 < a) :
    ∃ B : Ω → ℝ≥0∞, Measurable B ∧ (∫⁻ w, B w ∂P) < ⊤ ∧
      ∀ w,
        let j := fun t : ℝ≥0 => X.X t w - Function.leftLim (fun s => X.X s w) t
        B w = ∫⁻ p, ((Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2) *
          ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ)))
          ∂((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ j s ≠ 0}).map (fun s => (s,j s))) := by
  letI : IsProbabilityMeasure P := X.isProbability
  letI : SigmaFinite X.ν := LoeffenRenaud2010.Bridges.avram_jump_measure_sigma_finite X
  obtain ⟨κ,hSf,hκ,hH⟩ := LoeffenRenaud2010.Bridges.actual_avram_finite_horizon_large_jump_mean X
  letI : IsSFiniteKernel κ := hSf
  let m := (Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z))
  let M := ∫⁻ z in Iic (-1 : ℝ), ENNReal.ofReal (-z) ∂X.ν
  let g (p : ℝ≥0 × ℝ) := m p.2 * ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ)))
  have hm : Measurable m := measurable_id.neg.ennreal_ofReal.indicator measurableSet_Iic
  have hg : Measurable g := (hm.comp measurable_snd).mul
    ((Real.continuous_exp.measurable.comp
      (measurable_coe_nnreal_real.const_mul (-a))).ennreal_ofReal.comp measurable_fst)
  let B (w : Ω) := ∫⁻ p, g p ∂(κ w)
  have hB : Measurable B := hg.lintegral_kernel
  refine ⟨B,hB,?_,?_⟩
  · have hh (n : ℕ) : (∫⁻ w, ∫⁻ p in Iic ((n+1 : ℕ) : ℝ≥0) ×ˢ (univ : Set ℝ),
      m p.2 ∂(κ w) ∂P) ≤ ((n+1 : ℕ) : ℝ≥0∞) * M := by
      exact le_of_eq (by simpa only [ENNReal.coe_natCast] using hH ((n+1 : ℕ) : ℝ≥0))
    exact finiteDiscEnvelope P κ m hm M hmean hh a ha
  · intro w
    dsimp [B,g,m]
    rw [hκ w]
