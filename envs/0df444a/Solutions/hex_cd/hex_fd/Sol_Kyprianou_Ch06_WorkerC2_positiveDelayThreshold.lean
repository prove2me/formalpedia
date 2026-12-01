-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.positiveDelayThreshold
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:36:54.501679+00:00
-- url     : https://prove2.me/submissions/9970b185-e435-4f5b-94b4-d6ecd0dc4ad4

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → WithTop NNReal) (hH : Measurable H)
    (hzero : P {w | H w = 0} = 0) :
    ∃ d : NNReal, 0 < d ∧ P {w | H w ≤ (d : WithTop NNReal)} < 1 := by
  by_contra hcon
  push_neg at hcon
  have hall : ∀ n : ℕ, P {w | H w ≤ (((1 : NNReal) / (n + 1) : NNReal) : WithTop NNReal)} = 1 := by
    intro n
    exact le_antisymm prob_le_one (hcon _ (by positivity))
  have hmeas : ∀ n : ℕ, MeasurableSet {w | H w ≤ (((1 : NNReal) / (n + 1) : NNReal) : WithTop NNReal)} :=
    fun n => measurableSet_le hH measurable_const
  have hnull : ∀ n : ℕ, P {w | H w ≤ (((1 : NNReal) / (n + 1) : NNReal) : WithTop NNReal)}ᶜ = 0 := by
    intro n; rw [prob_compl_eq_zero_iff (hmeas n)]; exact hall n
  have hU : P (⋃ n : ℕ, {w | H w ≤ (((1 : NNReal) / (n + 1) : NNReal) : WithTop NNReal)}ᶜ) = 0 :=
    measure_iUnion_null hnull
  have hsub : {w | H w = 0}ᶜ ⊆ ⋃ n : ℕ, {w | H w ≤ (((1 : NNReal) / (n + 1) : NNReal) : WithTop NNReal)}ᶜ := by
    intro w hw
    simp only [mem_compl_iff, mem_setOf_eq] at hw
    simp only [mem_iUnion, mem_compl_iff, mem_setOf_eq, not_le]
    induction h : H w using WithTop.recTopCoe with
    | top =>
      exact ⟨0, WithTop.coe_lt_top _⟩
    | coe x =>
      rw [h] at hw
      have hx : 0 < x := pos_iff_ne_zero.mpr (fun h0 => hw (by rw [h0]; rfl))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      refine ⟨n, ?_⟩
      rw [WithTop.coe_lt_coe]
      rw [← NNReal.coe_lt_coe]; push_cast; exact_mod_cast hn
  have h1 : P {w | H w = 0}ᶜ = 0 := measure_mono_null hsub hU
  have h2 : P {w | H w = 0} = 1 := by
    rw [← prob_compl_eq_zero_iff]; exact h1
    exact measurableSet_eq_fun hH measurable_const
  rw [h2] at hzero; exact one_ne_zero hzero
