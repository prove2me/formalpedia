-- Prove2me | solution 1 for InfoRelaxTS.Gap.corollary_1_cond_jensen
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:17:10.307423+00:00
-- url     : https://prove2.me/submissions/3ddd235a-1a04-43b1-9442-1bcedef69c87

import Mathlib

open MeasureTheory

namespace InfoRelaxTS.Gap.C1

theorem pointwise (φ : ℝ → ℝ) (hφ : Monotone φ) (μ x : ℝ) :
    max (μ + φ x) 0 + (x - μ) * (if 0 ≤ μ + φ μ then 1 else 0) ≤ max (x + φ x) 0 := by
  split_ifs with h
  · rw [mul_one]
    rcases le_total μ x with hx | hx
    · have := hφ hx
      rw [max_eq_left (by linarith)]
      exact le_trans (by linarith) (le_max_left _ _)
    · rcases le_total 0 (μ + φ x) with h2 | h2
      · rw [max_eq_left h2]; exact le_trans (by linarith) (le_max_left _ _)
      · rw [max_eq_right h2]; exact le_trans (by linarith) (le_max_right _ _)
  · rw [mul_zero, add_zero]
    rcases le_total μ x with hx | hx
    · exact max_le_max (by linarith) le_rfl
    · have := hφ hx
      rw [max_eq_right (by push Not at h; linarith)]
      exact le_max_right _ _

theorem main {Ω : Type} (H : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (hH : H ≤ m0)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (φ : ℝ → Ω → ℝ)
    (hmono : ∀ ω, Monotone (fun x => φ x ω))
    (hmeas : Measurable[@Prod.instMeasurableSpace ℝ Ω _ H] (fun p : ℝ × Ω => φ p.1 p.2))
    (hX : Integrable X P) (hint : Integrable (fun ω => max (X ω + φ (X ω) ω) 0) P) :
    ∫ ω, max ((P[X|H]) ω + φ (X ω) ω) 0 ∂P ≤ ∫ ω, max (X ω + φ (X ω) ω) 0 ∂P := by
  set μ := P[X|H] with hμ
  have hμm : StronglyMeasurable[H] μ := stronglyMeasurable_condExp
  have hμi : Integrable μ P := integrable_condExp
  have hprod : @Prod.instMeasurableSpace ℝ Ω _ H ≤ @Prod.instMeasurableSpace ℝ Ω _ m0 :=
    sup_le_sup_left (MeasurableSpace.comap_mono hH) _
  have hφ0 : Measurable (fun p : ℝ × Ω => φ p.1 p.2) :=
    Measurable.mono hmeas hprod le_rfl
  have hcomp : AEMeasurable (fun ω => φ (X ω) ω) P :=
    hφ0.comp_aemeasurable (hX.aemeasurable.prodMk aemeasurable_id')
  have hint2 : Integrable (fun ω => max (μ ω + φ (X ω) ω) 0) P := by
    have hmeas2 : AEStronglyMeasurable (fun ω => max (μ ω + φ (X ω) ω) 0) P :=
      ((hμm.mono hH).measurable.aemeasurable.add hcomp).max aemeasurable_const
        |>.aestronglyMeasurable
    refine Integrable.mono' (hint.add (hX.sub hμi).abs) hmeas2
      (Filter.Eventually.of_forall fun ω => ?_)
    have h0 : 0 ≤ max (μ ω + φ (X ω) ω) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    simp only [Pi.add_apply, Pi.sub_apply]
    rcases le_total 0 (μ ω + φ (X ω) ω) with h | h
    · rw [max_eq_left h]
      have := le_abs_self (μ ω - X ω)
      rw [abs_sub_comm] at this
      have h4 := le_max_left (X ω + φ (X ω) ω) 0
      linarith
    · rw [max_eq_right h]; positivity
  set s : Set Ω := {ω | 0 ≤ μ ω + φ (μ ω) ω} with hs
  have hsH : MeasurableSet[H] s := by
    have h1 : @Measurable Ω (ℝ × Ω) H (@Prod.instMeasurableSpace ℝ Ω _ H) (fun ω => (μ ω, ω)) :=
      @Measurable.prodMk Ω H ℝ Ω _ H μ (fun ω => ω) hμm.measurable (@measurable_id Ω H)
    have h1' : @Measurable Ω ℝ H _ (fun ω => φ (μ ω) ω) :=
      @Measurable.comp Ω (ℝ × Ω) ℝ H (@Prod.instMeasurableSpace ℝ Ω _ H) _ _ _ hmeas h1
    have h2 : Measurable[H] (fun ω => μ ω + φ (μ ω) ω) :=
      Measurable.add (m := H) hμm.measurable h1'
    exact measurableSet_le (mδ := H) (@measurable_const ℝ Ω _ H 0) h2
  set I : Ω → ℝ := s.indicator (fun _ => 1) with hI
  have hIval : ∀ ω, I ω = if 0 ≤ μ ω + φ (μ ω) ω then 1 else 0 := by
    intro ω; simp only [hI, Set.indicator, hs, Set.mem_setOf_eq]
  have hlin : Integrable (fun ω => (X ω - μ ω) * I ω) P := by
    have : (fun ω => (X ω - μ ω) * I ω) = s.indicator (fun ω => X ω - μ ω) := by
      funext ω; simp only [hI, Set.indicator]; split_ifs <;> simp
    rw [this]
    exact (hX.sub hμi).indicator (hH _ hsH)
  have hzero : ∫ ω, (X ω - μ ω) * I ω ∂P = 0 := by
    have : (fun ω => (X ω - μ ω) * I ω) = s.indicator (fun ω => X ω - μ ω) := by
      funext ω; simp only [hI, Set.indicator]; split_ifs <;> simp
    rw [this, integral_indicator (hH _ hsH), integral_sub hX.integrableOn hμi.integrableOn,
      setIntegral_condExp hH hX hsH, sub_self]
  calc ∫ ω, max (μ ω + φ (X ω) ω) 0 ∂P
      = ∫ ω, (max (μ ω + φ (X ω) ω) 0 + (X ω - μ ω) * I ω) ∂P := by
        rw [integral_add hint2 hlin, hzero, add_zero]
    _ ≤ ∫ ω, max (X ω + φ (X ω) ω) 0 ∂P := by
        refine integral_mono (hint2.add hlin) hint fun ω => ?_
        have := pointwise (fun x => φ x ω) (hmono ω) (μ ω) (X ω)
        rw [hIval ω]
        exact this

end InfoRelaxTS.Gap.C1

theorem solution {Ω : Type} (H : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (hH : H ≤ m0)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (φ : ℝ → Ω → ℝ)
    (hmono : ∀ ω, Monotone (fun x => φ x ω))
    (hmeas : Measurable[@Prod.instMeasurableSpace ℝ Ω _ H] (fun p : ℝ × Ω => φ p.1 p.2))
    (hX : Integrable X P) (hint : Integrable (fun ω => max (X ω + φ (X ω) ω) 0) P) :
    ∫ ω, max ((P[X|H]) ω + φ (X ω) ω) 0 ∂P ≤ ∫ ω, max (X ω + φ (X ω) ω) 0 ∂P :=
  InfoRelaxTS.Gap.C1.main H hH P X φ hmono hmeas hX hint
