-- Prove2me | solution 1 for MinimaxAltRegret.Main.alternatingRegret_integrable_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:44.331799+00:00
-- url     : https://prove2.me/submissions/a5bd2af1-403e-4b2e-9ab9-eb0e67ccefc1

import Mathlib
import Definitions.hex_fe.hex_e9.Def_MinimaxAltRegret_Main_Protocol

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main.HInteg

lemma sSup_translate {α : Type*} (S : Set α) (hS : S.Nonempty) (g : α → ℝ)
    (hbdd : BddAbove (g '' S)) (A : ℝ) :
    sSup ((fun u => A + g u) '' S) = A + sSup (g '' S) := by
  obtain ⟨B, hB⟩ := hbdd
  have hbdd' : BddAbove ((fun u => A + g u) '' S) := by
    refine ⟨A + B, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    exact add_le_add_right (hB ⟨u, hu, rfl⟩) A
  apply le_antisymm
  · apply csSup_le (hS.image _)
    rintro y ⟨u, hu, rfl⟩
    exact add_le_add_right (le_csSup ⟨B, hB⟩ ⟨u, hu, rfl⟩) A
  · rw [← le_sub_iff_add_le']
    apply csSup_le (hS.image _)
    rintro y ⟨u, hu, rfl⟩
    rw [le_sub_iff_add_le']
    exact le_csSup hbdd' ⟨u, hu, rfl⟩

end MinimaxAltRegret.Main.HInteg

open MinimaxAltRegret.Main MinimaxAltRegret.Main.HInteg in
theorem solution {A : Type} [TopologicalSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Set A) (T : ℕ) (f : ℕ → A → ℝ)
    (x : ℕ → Ω → X) (hx : ∀ t, Measurable (x t)) (hc : ∀ t < T, Continuous (f t))
    (M : ℝ) (hb : ∀ t < T, ∀ a ∈ X, |f t a| ≤ M) (u : A) (hu : u ∈ X) :
    Integrable (fun ω => alternatingRegret X T f (fun t => (x t ω).val)) μ ∧
    ∀ ω, comparatorRegret T f (fun t => (x t ω).val) u ≤
      alternatingRegret X T f (fun t => (x t ω).val) := by
  have hXne : X.Nonempty := ⟨u, hu⟩
  -- comparator part
  set g : A → ℝ := fun v => ∑ t ∈ Finset.range T, (-(2 * f t v)) with hg
  have hgb : ∀ v ∈ X, |g v| ≤ 2 * T * M := by
    intro v hv
    calc |g v| ≤ ∑ t ∈ Finset.range T, |-(2 * f t v)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range T, 2 * M := by
          apply Finset.sum_le_sum; intro t ht
          rw [abs_neg, abs_mul]
          have := hb t (Finset.mem_range.mp ht) v hv
          norm_num; linarith
      _ = 2 * T * M := by simp; ring
  have hgbdd : BddAbove (g '' X) := ⟨2 * T * M, by
    rintro y ⟨v, hv, rfl⟩; exact (abs_le.mp (hgb v hv)).2⟩
  set C := sSup (g '' X) with hC
  have hCb : |C| ≤ 2 * T * M := by
    rw [abs_le]; constructor
    · have := le_csSup hgbdd ⟨u, hu, rfl⟩
      linarith [(abs_le.mp (hgb u hu)).1]
    · exact csSup_le (hXne.image _) (by rintro y ⟨v, hv, rfl⟩; exact (abs_le.mp (hgb v hv)).2)
  -- learner part
  set P : Ω → ℝ := fun ω => ∑ t ∈ Finset.range T,
    (f t (x t ω).val + f t (x (t+1) ω).val) with hP
  have hPb : ∀ ω, |P ω| ≤ 2 * T * M := by
    intro ω
    calc |P ω| ≤ ∑ t ∈ Finset.range T, |f t (x t ω).val + f t (x (t+1) ω).val| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range T, 2 * M := by
          apply Finset.sum_le_sum; intro t ht
          have h1 := hb t (Finset.mem_range.mp ht) _ (x t ω).2
          have h2 := hb t (Finset.mem_range.mp ht) _ (x (t+1) ω).2
          calc _ ≤ |f t (x t ω).val| + |f t (x (t+1) ω).val| := abs_add_le _ _
            _ ≤ 2 * M := by linarith
      _ = 2 * T * M := by simp; ring
  have hPm : Measurable P := by
    apply Finset.measurable_sum
    intro t ht
    have hft := (hc t (Finset.mem_range.mp ht)).measurable
    exact (hft.comp (measurable_subtype_coe.comp (hx t))).add
      (hft.comp (measurable_subtype_coe.comp (hx (t+1))))
  have heq : ∀ ω, alternatingRegret X T f (fun t => (x t ω).val) = P ω + C := by
    intro ω
    unfold alternatingRegret
    rw [← sSup_translate X hXne g hgbdd (P ω)]
    congr 1
    apply Set.image_congr
    intro v _
    simp only [hP, hg]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _; ring
  refine ⟨?_, ?_⟩
  · have hfun : (fun ω => alternatingRegret X T f (fun t => (x t ω).val)) = fun ω => P ω + C := by
      funext ω; exact heq ω
    rw [hfun]
    refine Integrable.add ?_ (integrable_const C)
    refine Integrable.of_bound hPm.aestronglyMeasurable (2 * T * M) ?_
    exact Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hPb ω)
  · intro ω
    rw [heq ω]
    have := le_csSup hgbdd ⟨u, hu, rfl⟩
    unfold comparatorRegret
    have hsplit : ∑ t ∈ Finset.range T, (f t (x t ω).val + f t (x (t+1) ω).val - 2 * f t u)
        = P ω + g u := by
      simp only [hP, hg]; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [hsplit]; linarith
