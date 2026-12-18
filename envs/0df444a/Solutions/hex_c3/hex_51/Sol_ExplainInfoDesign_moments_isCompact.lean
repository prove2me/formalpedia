-- Prove2me | solution 1 for ExplainInfoDesign.moments_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:38:46.75749+00:00
-- url     : https://prove2.me/submissions/b5d2ad4b-e144-4fb2-a44e-2c4ee58ef8a9

import Mathlib
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction
set_option linter.unusedSectionVars false

namespace SLCaux
open ExplainInfoDesign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

lemma sig_le_one {K : ℕ} (π : Scheme E K) (s : Fin K) (θ : E) : π.sig s θ ≤ 1 := by
  have h := Finset.single_le_sum (f := fun t => π.sig t θ) (fun t _ => π.sig_nonneg t θ)
    (Finset.mem_univ s)
  simpa [π.sum_sig θ] using h

lemma wd_moments (F : Measure E) [IsFiniteMeasure F] (g : E → ℝ) (hg : Measurable g)
    (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1) :
    (F.withDensity (fun θ => ENNReal.ofReal (g θ)) univ).toReal = ∫ θ, g θ ∂F ∧
    ∫ θ, θ ∂(F.withDensity (fun θ => ENNReal.ofReal (g θ))) = ∫ θ, g θ • θ ∂F := by
  have hint : Integrable g F := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h0 θ, h1 θ])
  constructor
  · rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0),
      ENNReal.toReal_ofReal (integral_nonneg h0)]
  · rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1; ext θ; rw [ENNReal.toReal_ofReal (h0 θ)]

lemma wd_finite (F : Measure E) [IsFiniteMeasure F] (g : E → ℝ) (hg : Measurable g)
    (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1) :
    IsFiniteMeasure (F.withDensity (fun θ => ENNReal.ofReal (g θ))) := by
  have hint : Integrable g F := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h0 θ, h1 θ])
  exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral

end SLCaux

open ExplainInfoDesign SLCaux

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    (Θ : Set E) (hΘ : IsCompact Θ) (F : Measure E) [IsFiniteMeasure F] (hF : F Θᶜ = 0) (K : ℕ) :
    IsCompact (Set.range fun π : Scheme E K => fun s : Fin K =>
      (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F)) := by
  classical
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have : IsEmpty (Scheme E 0) := ⟨fun π => by have := π.sum_sig 0; simp at this⟩
    rw [Set.range_eq_empty]
    exact isCompact_empty
  -- basis and clamped coordinate functions
  set d := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let ℓ : Fin d → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have hℓ : ∀ i v, ℓ i v = b.repr v i := fun i v => by simp [ℓ]
  have hR : ∀ i, ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ Θ, |ℓ i x| ≤ R := fun i => by
    obtain ⟨C, hC⟩ := hΘ.exists_bound_of_continuousOn (ℓ i).continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  choose R hR0 hRb using hR
  let c : Fin d → E → ℝ := fun i θ => max (-(R i)) (min (R i) (ℓ i θ))
  have hc_cont : ∀ i, Continuous (c i) := fun i => by
    have := (ℓ i).continuous; fun_prop
  have hc_bd : ∀ i θ, ‖c i θ‖ ≤ R i := fun i θ => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [hR0 i]) (min_le_left _ _)⟩
  let g : Fin d → E →ᵇ ℝ := fun i =>
    BoundedContinuousFunction.ofNormedAddCommGroup (c i) (hc_cont i) (R i) (hc_bd i)
  have hg_apply : ∀ i θ, g i θ = c i θ := fun i θ => rfl
  -- expansion lemma
  have expand : ∀ ν : Measure E, IsFiniteMeasure ν → ν Θᶜ = 0 →
      ∑ i, (∫ θ, g i θ ∂ν) • b i = ∫ θ, θ ∂ν := by
    intro ν hνf hν
    have hae : ∀ᵐ θ ∂ν, θ ∈ Θ := (ae_iff).2 hν
    obtain ⟨C, hC⟩ := hΘ.exists_bound_of_continuousOn (continuousOn_id (s := Θ))
    have hint : Integrable (fun θ : E => θ) ν :=
      Integrable.of_bound measurable_id.aestronglyMeasurable C
        (by filter_upwards [hae] with θ hθ using hC θ hθ)
    have hi : ∀ i, ∫ θ, g i θ ∂ν = b.repr (∫ θ, θ ∂ν) i := by
      intro i
      rw [← hℓ, ← ContinuousLinearMap.integral_comp_comm (ℓ i) hint]
      apply integral_congr_ae
      filter_upwards [hae] with θ hθ
      rw [hg_apply]
      have h1 := abs_le.1 (hRb i θ hθ)
      simp only [c]
      rw [min_eq_right h1.2, max_eq_right h1.1]
    simp_rw [hi]
    exact b.sum_repr _
  -- the compact set of measure tuples
  let F' : FiniteMeasure E := ⟨F, inferInstance⟩
  let A : Set (FiniteMeasure E) := {μ | μ.mass ≤ F'.mass ∧ μ Θᶜ = 0}
  have hA : IsCompact A := isCompact_setOfPred_finiteMeasure_le_of_isCompact F'.mass hΘ
  let T : Set (Fin K → FiniteMeasure E) :=
    (Set.pi univ fun _ => A) ∩ {ν | ∑ s, ν s = F'}
  have hT : IsCompact T :=
    (isCompact_univ_pi fun _ => hA).inter_right
      (isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const)
  let Φ : (Fin K → FiniteMeasure E) → (Fin K → ℝ × E) := fun ν s =>
    (((ν s).mass : ℝ), ∑ i, (∫ θ, g i θ ∂(ν s : Measure E)) • b i)
  have hΦ : Continuous Φ := by
    refine continuous_pi fun s => Continuous.prodMk ?_ ?_
    · exact NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp (continuous_apply s))
    · exact continuous_finsetSum _ fun i _ =>
        ((FiniteMeasure.continuous_integral_boundedContinuousFunction (g i)).comp
          (continuous_apply s)).smul continuous_const
  have hmass : ∀ μ : FiniteMeasure E, (μ.mass : ℝ) = ((μ : Measure E) univ).toReal := by
    intro μ; rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  have hΘm : MeasurableSet Θᶜ := hΘ.isClosed.measurableSet.compl
  suffices hsuff : (Set.range fun π : Scheme E K => fun s : Fin K =>
      (sigProb F π s, ∫ θ, π.sig s θ • θ ∂F)) = Φ '' T by
    rw [hsuff]; exact hT.image hΦ
  apply Set.Subset.antisymm
  · -- scheme to measures
    rintro _ ⟨π, rfl⟩
    have hfin := fun s => wd_finite F (π.sig s) (π.measurable_sig s) (π.sig_nonneg s)
      (sig_le_one π s)
    let ν : Fin K → FiniteMeasure E := fun s =>
      ⟨F.withDensity (fun θ => ENNReal.ofReal (π.sig s θ)), hfin s⟩
    have hνm : ∀ s, (ν s : Measure E) = F.withDensity (fun θ => ENNReal.ofReal (π.sig s θ)) :=
      fun s => rfl
    refine ⟨ν, ⟨fun s _ => ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass, hνm s,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      calc ∫⁻ θ, ENNReal.ofReal (π.sig s θ) ∂F ≤ ∫⁻ _, 1 ∂F :=
            lintegral_mono fun θ => ENNReal.ofReal_le_one.2 (sig_le_one π s θ)
        _ = (F' : Measure E) univ := by simp [F']
    · rw [← ENNReal.coe_eq_zero, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hνm s,
        withDensity_apply _ hΘm, Measure.restrict_eq_zero.2 hF, lintegral_zero_measure]
    · apply Subtype.ext
      change ((∑ s, ν s : FiniteMeasure E) : Measure E) = F
      rw [FiniteMeasure.toMeasure_sum]
      ext S hS
      rw [Measure.coe_finsetSum, Finset.sum_apply]
      simp_rw [hνm, withDensity_apply _ hS]
      rw [← lintegral_finsetSum _ (fun s _ => by have := π.measurable_sig s; fun_prop)]
      have : ∀ θ, ∑ s, ENNReal.ofReal (π.sig s θ) = 1 := fun θ => by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => π.sig_nonneg s θ), π.sum_sig θ,
          ENNReal.ofReal_one]
      simp_rw [this]
      simp
    · funext s
      obtain ⟨h1, h2⟩ := wd_moments F (π.sig s) (π.measurable_sig s) (π.sig_nonneg s)
        (sig_le_one π s)
      have hz : (ν s : Measure E) Θᶜ = 0 := by
        rw [hνm s, withDensity_apply _ hΘm, Measure.restrict_eq_zero.2 hF, lintegral_zero_measure]
      simp only [Φ]
      rw [expand _ inferInstance hz, hmass, hνm s, h1, h2]
      rfl
  · -- measures to scheme
    rintro _ ⟨ν, ⟨hνA, hνsum⟩, rfl⟩
    have hsumM : ∑ s, (ν s : Measure E) = F := by
      rw [← FiniteMeasure.toMeasure_sum, hνsum]; rfl
    have hle : ∀ s, (ν s : Measure E) ≤ F := by
      intro s
      rw [← hsumM, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      exact Measure.le_add_right le_rfl
    let f : Fin K → E → ℝ≥0∞ := fun s => (ν s : Measure E).rnDeriv F
    have hfm : ∀ s, Measurable (f s) := fun s => Measure.measurable_rnDeriv _ _
    have hwd : ∀ s, F.withDensity (f s) = ν s := fun s =>
      Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (hle s))
    have hsum_ae : (fun θ => ∑ s, f s θ) =ᵐ[F] fun _ => 1 := by
      refine (withDensity_eq_iff_of_sigmaFinite
        (Finset.measurable_sum _ fun s _ => hfm s).aemeasurable aemeasurable_const).1 ?_
      ext S hS
      rw [withDensity_apply _ hS, withDensity_apply _ hS,
        lintegral_finsetSum _ (fun s _ => hfm s)]
      simp_rw [← withDensity_apply _ hS, hwd]
      rw [← Finset.sum_apply, ← Measure.coe_finsetSum, hsumM]
      simp
    let G : Set E := {θ | ∑ s, f s θ = 1}
    have hG : MeasurableSet G :=
      measurableSet_eq_fun (Finset.measurable_sum _ fun s _ => hfm s) measurable_const
    have hGae : ∀ᵐ θ ∂F, θ ∈ G := hsum_ae
    have hfin : ∀ θ ∈ G, ∀ s, f s θ ≠ ∞ := by
      intro θ hθ s
      have h := Finset.single_le_sum (f := fun t => f t θ) (fun t _ => bot_le)
        (Finset.mem_univ s)
      have : (∑ t, f t θ) = 1 := hθ
      rw [this] at h
      exact ne_top_of_le_ne_top ENNReal.one_ne_top h
    let s0 : Fin K := ⟨0, hK⟩
    let sig : Fin K → E → ℝ := fun s θ =>
      if θ ∈ G then (f s θ).toReal else if s = s0 then 1 else 0
    have sig_meas : ∀ s, Measurable (sig s) := fun s =>
      Measurable.ite hG (hfm s).ennreal_toReal measurable_const
    have sig_nn : ∀ s θ, 0 ≤ sig s θ := fun s θ => by
      simp only [sig]; split_ifs <;> simp
    have sig_sum : ∀ θ, ∑ s, sig s θ = 1 := fun θ => by
      by_cases hθ : θ ∈ G
      · simp only [sig, hθ, if_true]
        rw [← ENNReal.toReal_sum (fun s _ => hfin θ hθ s)]
        have : (∑ t, f t θ) = 1 := hθ
        rw [this, ENNReal.toReal_one]
      · simp only [sig, hθ, if_false]
        simp
    let π : Scheme E K := ⟨sig, sig_meas, sig_nn, sig_sum⟩
    have sig_le : ∀ s θ, sig s θ ≤ 1 := sig_le_one π
    have hνeq : ∀ s, (ν s : Measure E) = F.withDensity (fun θ => ENNReal.ofReal (sig s θ)) := by
      intro s
      rw [← hwd s]
      apply withDensity_congr_ae
      filter_upwards [hGae] with θ hθ
      simp only [sig, hθ, if_true]
      rw [ENNReal.ofReal_toReal (hfin θ hθ s)]
    refine ⟨π, ?_⟩
    funext s
    obtain ⟨h1, h2⟩ := wd_moments F (sig s) (sig_meas s) (sig_nn s) (sig_le s)
    have hz : (ν s : Measure E) Θᶜ = 0 := by
      rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, (hνA s (mem_univ s)).2]; rfl
    simp only [Φ]
    rw [expand _ inferInstance hz, hmass, hνeq s, h1, h2]
    rfl
