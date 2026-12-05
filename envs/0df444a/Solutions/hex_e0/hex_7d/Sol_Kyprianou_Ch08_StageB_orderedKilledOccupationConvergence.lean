-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.orderedKilledOccupationConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:55:38.081025+00:00
-- url     : https://prove2.me/submissions/51dc7a0f-ebe2-461d-b83c-cd3143aa45d8

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

/-- For nested upper approximations of the reserve and killing clock, the
closed upper-reserve occupation decreases exactly to the killed occupation.
The only possible failure is a point on the graph of the killing clock, which
has zero product measure because the time measure has no atoms. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (μ : Measure ℝ≥0) [SFinite μ] [NullSingletonClass μ]
    (k : ℝ≥0 → ℝ≥0∞) (hk : Measurable k) (l : ℝ)
    (τ : Ω → WithTop ℝ≥0) (τn : ℕ → Ω → WithTop ℝ≥0)
    (hτ : Measurable τ) (hτn : ∀ n, Measurable (τn n))
    (V : ℝ≥0 × Ω → ℝ) (Vn : ℕ → ℝ≥0 × Ω → ℝ)
    (hVn : ∀ n, Measurable (Vn n))
    (hpath : ∀ᵐ p ∂(μ.prod P),
      Antitone (fun n => τn n p.2) ∧ (∀ n, τ p.2 ≤ τn n p.2) ∧
      Tendsto (fun n => τn n p.2) atTop (𝓝 (τ p.2)) ∧
      Antitone (fun n => Vn n p) ∧ (∀ n, V p ≤ Vn n p) ∧
      Tendsto (fun n => Vn n p) atTop (𝓝 (V p))) :
    let G (s : Ω → WithTop ℝ≥0) (R : ℝ≥0 × Ω → ℝ) : ℝ≥0∞ :=
      ∫⁻ p, if (p.1 : WithTop ℝ≥0) < s p.2 ∧ l ≤ R p then k p.1 else 0 ∂(μ.prod P)
    (∀ n : ℕ, G (τn n) (Vn n) < ⊤) →
    G τ V = ⨅ n : ℕ, G (τn n) (Vn n) := by
  classical
  intro G hFin
  let f (n : ℕ) (p : ℝ≥0 × Ω) := if (p.1 : WithTop ℝ≥0) < τn n p.2 ∧ l ≤ Vn n p then k p.1 else 0
  let g (p : ℝ≥0 × Ω) := if (p.1 : WithTop ℝ≥0) < τ p.2 ∧ l ≤ V p then k p.1 else 0
  have hf (n : ℕ) : Measurable (f n) := Measurable.ite
    ((measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) ((hτn n).comp measurable_snd)).inter
      (measurableSet_le measurable_const (hVn n))) (hk.comp measurable_fst) measurable_const
  have hanti : ∀ᵐ p ∂(μ.prod P), Antitone (fun n => f n p) := hpath.mono fun p h i j hij => by
    change f j p ≤ f i p
    by_cases hj : (p.1 : WithTop ℝ≥0) < τn j p.2 ∧ l ≤ Vn j p
    · have hi : (p.1 : WithTop ℝ≥0) < τn i p.2 ∧ l ≤ Vn i p :=
        ⟨hj.1.trans_le (h.1 hij), hj.2.trans (h.2.2.2.1 hij)⟩
      rw [show f j p = k p.1 from if_pos hj, show f i p = k p.1 from if_pos hi]
    · rw [show f j p = 0 from if_neg hj]
      exact bot_le
  let C := {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) = τ p.2}
  have hC : MeasurableSet C := by
    change MeasurableSet {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) = τ p.2}
    simp only [le_antisymm_iff]
    exact (measurableSet_le (WithTop.measurable_coe.comp measurable_fst) (hτ.comp measurable_snd)).inter
      (measurableSet_le (hτ.comp measurable_snd) (WithTop.measurable_coe.comp measurable_fst))
  have hnull : (μ.prod P) C = 0 := by
    rw [Measure.prod_apply_symm hC]
    have hh (w : Ω) : μ ((fun t => (t,w)) ⁻¹' C) = 0 := by
      cases he : τ w with
      | top =>
        have he' : (fun t => (t,w)) ⁻¹' C = ∅ := by
          ext t
          change (((t : WithTop ℝ≥0) = τ w) ↔ t ∈ (∅ : Set ℝ≥0))
          rw [he]
          exact iff_of_false WithTop.coe_ne_top (by simp)
        simp [he']
      | coe r =>
        have he' : (fun t => (t,w)) ⁻¹' C = {r} := by
          ext t
          change (((t : WithTop ℝ≥0) = τ w) ↔ t ∈ ({r} : Set ℝ≥0))
          rw [he, WithTop.coe_eq_coe, Set.mem_singleton_iff]
        simp [he']
    simp [hh]
  have hne : ∀ᵐ p ∂(μ.prod P), (p.1 : WithTop ℝ≥0) ≠ τ p.2 := by
    rw [ae_iff]
    simpa [C] using hnull
  have hlim : (fun p => ⨅ n, f n p) =ᵐ[μ.prod P] g := by
    filter_upwards [hpath,hne] with p h hp
    rcases h with ⟨_ , hτlo, hτlim, _ , hVlo, hVlim⟩
    by_cases hpos : (p.1 : WithTop ℝ≥0) < τ p.2 ∧ l ≤ V p
    · have hj (j : ℕ) : (p.1 : WithTop ℝ≥0) < τn j p.2 ∧ l ≤ Vn j p :=
        ⟨hpos.1.trans_le (hτlo j), hpos.2.trans (hVlo j)⟩
      rw [show g p = k p.1 from if_pos hpos]
      simp_rw [show ∀ j, f j p = k p.1 from fun j => if_pos (hj j), iInf_const]
    · suffices h0 : ∃ n, f n p = 0 by
        obtain ⟨n,hn⟩ := h0
        rw [show g p = 0 from if_neg hpos]
        exact le_antisymm ((iInf_le (fun j => f j p) n).trans hn.le) bot_le
      by_cases hm : (p.1 : WithTop ℝ≥0) < τ p.2
      · have hv : V p < l := lt_of_not_ge fun hh => hpos ⟨hm,hh⟩
        obtain ⟨n,hn⟩ := ((tendsto_order.mp hVlim).2 l hv).exists
        exact ⟨n,show f n p = 0 from if_neg fun h => hn.not_ge h.2⟩
      · have hstrict : τ p.2 < (p.1 : WithTop ℝ≥0) := lt_of_le_of_ne (le_of_not_gt hm) hp.symm
        obtain ⟨n,hn⟩ := ((tendsto_order.mp hτlim).2 (p.1 : WithTop ℝ≥0) hstrict).exists
        exact ⟨n,show f n p = 0 from if_neg fun h => hn.asymm h.1⟩
  change (∫⁻ p, g p ∂(μ.prod P)) = ⨅ n, ∫⁻ p, f n p ∂(μ.prod P)
  rw [← lintegral_congr_ae hlim, lintegral_iInf' (fun n => (hf n).aemeasurable) hanti (hFin 0).ne]
