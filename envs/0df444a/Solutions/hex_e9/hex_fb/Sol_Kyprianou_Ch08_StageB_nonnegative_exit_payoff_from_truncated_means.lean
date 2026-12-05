-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.nonnegative_exit_payoff_from_truncated_means
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:30:06.693159+00:00
-- url     : https://prove2.me/submissions/a1a49598-127e-4b7a-b914-29547cc2ccba

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (hf : AEStronglyMeasurable f P) (hfn : 0 ≤ f)
    (A : ℕ → Set Ω) (hA : Monotone A)
    (hcover : ∀ᵐ w ∂P, ∃ n, w ∈ A n)
    (hI : ∀ n, Integrable ((A n).indicator f) P)
    (a : ℝ) (ha : 0 ≤ a)
    (hlim : Tendsto (fun n => ∫ w, (A n).indicator f w ∂P) atTop (𝓝 a)) :
    Integrable f P ∧ (∫ w, f w ∂P) = a := by
  let F := fun n w => ENNReal.ofReal ((A n).indicator f w)
  have hFm (n : ℕ) : AEMeasurable (F n) P := (hI n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hFi (n : ℕ) : 0 ≤ (A n).indicator f := fun w => by
    by_cases hw : w ∈ A n
    · rw [Set.indicator_of_mem hw]
      exact hfn w
    · rw [Set.indicator_of_notMem hw]
      exact le_rfl
  have hFle (n : ℕ) (w : Ω) : F n w ≤ ENNReal.ofReal (f w) := by
    by_cases hw : w ∈ A n <;> simp [F, Set.indicator, hw]
  have hFmono : Monotone F := by
    intro n m hnm w
    by_cases hw : w ∈ A n
    · simp [F, Set.indicator, hw, hA hnm hw]
    · simp [F, Set.indicator, hw]
  have he : (fun w => ⨆ n, F n w) =ᵐ[P] fun w => ENNReal.ofReal (f w) := by
    filter_upwards [hcover] with w hw
    refine le_antisymm (iSup_le (fun n => hFle n w)) ?_
    obtain ⟨n, hn⟩ := hw
    exact le_iSup_of_le n (by simp [F, Set.indicator, hn])
  have hlim' : Tendsto (fun n => ∫⁻ w, F n w ∂P) atTop (𝓝 (ENNReal.ofReal a)) := by
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    have h (n : ℕ) : ENNReal.ofReal (∫ w, (A n).indicator f w ∂P) = ∫⁻ w, F n w ∂P :=
      ofReal_integral_eq_lintegral_ofReal (hI n) (Filter.Eventually.of_forall (hFi n))
    simpa only [Function.comp_def,h] using ht
  have hlim'' : Tendsto (fun n => ∫⁻ w, F n w ∂P) atTop
      (𝓝 (∫⁻ w, ENNReal.ofReal (f w) ∂P)) := by
    have hlimRaw := tendsto_atTop_iSup (fun n m hnm => lintegral_mono (hFmono hnm) :
      Monotone (fun n => ∫⁻ w, F n w ∂P))
    rwa [← lintegral_iSup' hFm (Filter.Eventually.of_forall (fun w n m h => hFmono h w)), lintegral_congr_ae he] at hlimRaw
  have hE := tendsto_nhds_unique hlim'' hlim'
  have hfn' : 0 ≤ᵐ[P] f := Filter.Eventually.of_forall hfn
  refine ⟨⟨hf, (hasFiniteIntegral_iff_ofReal hfn').mpr ?_⟩, ?_⟩
  · rw [hE]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hfn' hf, hE, ENNReal.toReal_ofReal ha]
