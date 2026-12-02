-- Prove2me | solution 1 for GMCPBandit.Regret.margin_regret_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:15:38.424502+00:00
-- url     : https://prove2.me/submissions/537165da-d75b-4f8a-acee-163fa88c97d0

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma mg_sfinite {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) :
    SFinite ν := by
  set f : ℝ → ENNReal := fun r => ENNReal.ofReal (g r 0) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (hglm.measurable_g.comp (measurable_id.prodMk measurable_const))
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hne0 : ∀ᵐ r ∂ν, f r ≠ 0 := hae.mono fun r hr => by
    simp only [hf, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hglm.pos r hr 0
  have hneT : ∀ᵐ r ∂ν, f r ≠ ⊤ := Filter.Eventually.of_forall fun r => ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure (ν.withDensity f) :=
    isFiniteMeasure_withDensity_ofReal (hglm.integrable 0).2
  have hsig : SigmaFinite ((ν.withDensity f).withDensity (fun r => (f r)⁻¹)) := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    have : ∀ᵐ r ∂(ν.withDensity f), f r ≠ 0 := (withDensity_absolutelyContinuous ν f).ae_le hne0
    exact this.mono fun r hr => ENNReal.inv_ne_top.mpr hr
  rw [withDensity_inv_same hfm hne0 hneT] at hsig
  infer_instance

private lemma mg_measurable_meanFn {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ}
    (hglm : IsGLMFamily ν g Rmax) : Measurable (meanFn ν g) := by
  have := mg_sfinite hglm
  have hm : Measurable (Function.uncurry fun (η r : ℝ) => r * g r η) :=
    measurable_snd.mul (hglm.measurable_g.comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right (ν := ν)).measurable

private lemma mg_measurable_gap {d K : ℕ} (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (β : Fin K → Fin d → ℝ) (j : Fin K) :
    Measurable (fun x : Fin d → ℝ => (⨆ k, meanFn ν g (x ⬝ᵥ β k)) - meanFn ν g (x ⬝ᵥ β j)) := by
  have hmf := mg_measurable_meanFn hglm
  have hk : ∀ k : Fin K, Measurable (fun x : Fin d → ℝ => meanFn ν g (x ⬝ᵥ β k)) := fun k =>
    hmf.comp (continuous_id.dotProduct continuous_const).measurable
  exact (Measurable.iSup fun k => hk k).sub (hk j)

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d K : ℕ} [NeZero K] (PX : Measure (Fin d → ℝ))
    [IsFiniteMeasure PX] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax C : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hA2 : A2 PX ν g β Rmax C) (j : Fin K) (γ : ℝ) (hγ : 0 ≤ γ) :
    ∫ x, {x | 0 < (⨆ k, meanFn ν g (x ⬝ᵥ β k)) - meanFn ν g (x ⬝ᵥ β j) ∧
        (⨆ k, meanFn ν g (x ⬝ᵥ β k)) - meanFn ν g (x ⬝ᵥ β j) ≤ γ}.indicator
        (fun x => (⨆ k, meanFn ν g (x ⬝ᵥ β k)) - meanFn ν g (x ⬝ᵥ β j)) x ∂PX ≤
      K * C * Rmax * γ ^ 2 := by
  classical
  have hC : 0 < C := hA2.1
  have hR : 0 < Rmax := hglm.Rmax_pos
  set gap : (Fin d → ℝ) → ℝ := fun x => (⨆ k, meanFn ν g (x ⬝ᵥ β k)) - meanFn ν g (x ⬝ᵥ β j)
    with hgap
  set S := {x | 0 < gap x ∧ gap x ≤ γ} with hS
  have hgm : Measurable gap := mg_measurable_gap ν g Rmax hglm β j
  have hSm : MeasurableSet S := (measurableSet_lt measurable_const hgm).inter
    (measurableSet_le hgm measurable_const)
  -- measure of S via A2
  have hsub : S ⊆ ⋃ i ∈ (Finset.univ.erase j), {x | 0 < |meanFn ν g (x ⬝ᵥ β i) -
      meanFn ν g (x ⬝ᵥ β j)| ∧ |meanFn ν g (x ⬝ᵥ β i) - meanFn ν g (x ⬝ᵥ β j)| ≤ γ} := by
    intro x hx
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun k => meanFn ν g (x ⬝ᵥ β k))
      Finset.univ_nonempty
    have hsup : meanFn ν g (x ⬝ᵥ β i0) = ⨆ k, meanFn ν g (x ⬝ᵥ β k) :=
      le_antisymm (le_ciSup (f := fun k => meanFn ν g (x ⬝ᵥ β k)) (Finite.bddAbove_range _) i0)
        (ciSup_le fun k => hi0 k (Finset.mem_univ k))
    have hx' : 0 < gap x ∧ gap x ≤ γ := hx
    simp only [hgap, ← hsup] at hx'
    have hne : i0 ≠ j := by intro h; rw [h] at hx'; linarith [hx'.1]
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨i0, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
    rw [abs_of_pos hx'.1]; exact hx'
  have hmeas : PX S ≤ ENNReal.ofReal (K * C * Rmax * γ) := by
    by_cases hγ0 : γ = 0
    · have : S = ∅ := by
        ext x; simp only [hS, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and,
          not_le]; intro h; rw [hγ0]; exact h
      rw [this, measure_empty]; exact bot_le
    have hγp : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    calc PX S ≤ ∑ i ∈ Finset.univ.erase j, PX {x | 0 < |meanFn ν g (x ⬝ᵥ β i) -
          meanFn ν g (x ⬝ᵥ β j)| ∧ |meanFn ν g (x ⬝ᵥ β i) - meanFn ν g (x ⬝ᵥ β j)| ≤ γ} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ i ∈ Finset.univ.erase j, ENNReal.ofReal (C * Rmax * γ) :=
          Finset.sum_le_sum fun i hi => hA2.2 i j (Finset.ne_of_mem_erase hi) γ hγp
      _ ≤ ∑ _i : Fin K, ENNReal.ofReal (C * Rmax * γ) :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = ENNReal.ofReal (K * C * Rmax * γ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show (K : ℝ) * C * Rmax * γ = K * (C * Rmax * γ) by ring,
            ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
  have hmeasR : PX.real S ≤ K * C * Rmax * γ := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas
  -- integral bound
  calc ∫ x, S.indicator gap x ∂PX ≤ ∫ x, S.indicator (fun _ => γ) x ∂PX := by
        refine integral_mono_of_nonneg ?_ ((integrable_const γ).indicator hSm) ?_
        · exact Filter.Eventually.of_forall fun x => by
            by_cases hx : x ∈ S
            · rw [Set.indicator_of_mem hx]; exact hx.1.le
            · rw [Set.indicator_of_notMem hx]; exact le_refl _
        · exact Filter.Eventually.of_forall fun x => by
            by_cases hx : x ∈ S
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact hx.2
            · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    _ = PX.real S * γ := by rw [integral_indicator_const _ hSm, smul_eq_mul]
    _ ≤ (K * C * Rmax * γ) * γ := mul_le_mul_of_nonneg_right hmeasR hγ
    _ = K * C * Rmax * γ ^ 2 := by ring

