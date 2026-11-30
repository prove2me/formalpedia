-- Prove2me | solution 1 for KallMayerSLP.GenConcave.theorem_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:30:40.308041+00:00
-- url     : https://prove2.me/submissions/b1bd72bb-92e9-422a-8b9b-87443304b75e

import Mathlib
import Definitions.hex_06.hex_3d.Def_KallMayerSLP_GenConcave_concavityExponent
import Definitions.hex_ca.hex_43.Def_KallMayerSLP_GenConcave_IsGammaConcaveFun
import Definitions.hex_bc.hex_3f.Def_KallMayerSLP_GenConcave_IsGammaConcaveMeasure
import Theorems.hex_42.hex_7e.Thm_KallMayerSLP_GenConcave_borell_brascamp_lieb
import Theorems.hex_b7.hex_2c.Thm_KallMayerSLP_GenConcave_gammaConcave_antitone

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace KallMayerSLP.GenConcave.Thm28Aux

theorem aemeasurable_of_quasiconcave {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : QuasiconcaveOn ℝ univ f) : AEMeasurable f volume := by
  have h : NullMeasurable f volume := by
    refine measurable_of_Ici (δ := NullMeasurableSpace (Fin n → ℝ) volume) (f := f) ?_
    intro t
    show NullMeasurableSet (f ⁻¹' Ici t) volume
    have hc : Convex ℝ {x | t ≤ f x} := by simpa using hf t
    exact hc.nullMeasurableSet (μ := volume)
  exact h.aemeasurable

end KallMayerSLP.GenConcave.Thm28Aux

open KallMayerSLP.GenConcave KallMayerSLP.GenConcave.Thm28Aux

theorem solution {r : ℕ} (hr : 0 < r) (γ : EReal)
    (hγ : (((-1 : ℝ) / r : ℝ) : EReal) ≤ γ) (f : (Fin r → ℝ) → ℝ)
    (hf : IsGammaConcaveFun γ f) (μ : Measure (Fin r → ℝ))
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (f x))) [IsProbabilityMeasure μ] :
    IsGammaConcaveMeasure (concavityExponent r γ) μ := by
  have hq := (gammaConcave_antitone f).2 γ hf
  have hfae := aemeasurable_of_quasiconcave f hq
  have hf0 := hf.1
  refine ⟨inferInstance, ?_⟩
  intro A B _ _ hA hB lam hlam hC
  set C := lam • A + (1 - lam) • B with hCdef
  have hμset : ∀ S : Set (Fin r → ℝ), MeasurableSet S → μ S = ∫⁻ x in S, ENNReal.ofReal (f x) := by
    intro S hS; rw [hμ, withDensity_apply _ hS]
  have hfin : ∀ S : Set (Fin r → ℝ), MeasurableSet S → ∫⁻ x in S, ENNReal.ofReal (f x) ≠ ⊤ := by
    intro S hS; rw [← hμset S hS]; exact measure_ne_top μ S
  have hfi : Integrable f := by
    refine ⟨hfae.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)]
    have := hfin univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    exact lt_top_iff_ne_top.2 this
  have hint : ∀ S : Set (Fin r → ℝ), MeasurableSet S →
      ∫ x, S.indicator f x = (μ S).toReal := by
    intro S hS
    rw [integral_indicator hS, hμset S hS,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
        hfae.aestronglyMeasurable.restrict]
  have key := borell_brascamp_lieb hr γ hγ lam hlam (A.indicator f) (B.indicator f)
    (C.indicator f) (fun x => indicator_nonneg (fun y _ => hf0 y) x)
    (fun x => indicator_nonneg (fun y _ => hf0 y) x)
    (fun x => indicator_nonneg (fun y _ => hf0 y) x)
    (hfi.indicator hA) (hfi.indicator hB) (hfae.indicator hC) ?_
  · rw [hint A hA, hint B hB] at key
    have hCeq : ∫⁻ x, ENNReal.ofReal (C.indicator f x) = μ C := by
      rw [hμset C hC, ← lintegral_indicator hC]
      congr 1; funext x
      by_cases hx : x ∈ C <;> simp [hx]
    rw [hCeq] at key
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ C)).1 key
  · intro x y
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · have hmem : lam • x + (1 - lam) • y ∈ C :=
          Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)
        rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hmem]
        exact hf.2 x y lam hlam
      · rw [indicator_of_notMem hy]
        simp only [genMean, mul_zero, if_true]
        exact indicator_nonneg (fun z _ => hf0 z) _
    · rw [indicator_of_notMem hx]
      simp only [genMean, zero_mul, if_true]
      exact indicator_nonneg (fun z _ => hf0 z) _
