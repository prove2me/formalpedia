-- Prove2me | solution 1 for IncoherentPurity.Adaptive.mixedness_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:31:15.807766+00:00
-- url     : https://prove2.me/submissions/9fbd6ee8-7e7d-4b79-8a65-1e0e6ef3ca46

import Theorems.hex_34.hex_19.Thm_IncoherentPurity_Adaptive_mixedness_testing_lower

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

lemma aux_ml_excess {d : ℕ} (hd : 0 < d) (ρ : State d) :
    excess ρ.val = powerSum ρ.val 2 - 1 / (d : ℝ) := by
  have htr : ρ.val.trace = 1 := ρ.2.2
  unfold excess powerSum centered
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : (ρ.val - (1 / (d : ℝ)) • (1 : Op d)) ^ 2 =
      ρ.val ^ 2 - (2 / (d : ℝ)) • ρ.val + (1 / (d : ℝ) ^ 2) • (1 : Op d) := by
    rw [sq, sq]
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      smul_smul]
    module
  rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htr,
    Matrix.trace_one]
  simp only [Fintype.card_fin, Complex.add_re, Complex.sub_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.natCast_re, Complex.natCast_im, mul_one, mul_zero, sub_zero]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

theorem solution : ∃ (c ε₀ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < ε₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ (N : ℕ) (P : Protocol d), Succeeds P N ε → c * ((d : ℝ)*Real.sqrt d/ε) ≤ (N : ℝ) := by
  obtain ⟨c, η₀, d₀, hc, hη₀, hd₀, h⟩ := mixedness_testing_lower
  refine ⟨c / 4, min (1/4) (η₀^2/4), d₀, by positivity, by positivity, hd₀, ?_⟩
  intro d hd ε hε hεle N P hS
  have hdpos : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdpos
  have hε4 : ε ≤ 1/4 := le_trans hεle (min_le_left _ _)
  have hεη : ε ≤ η₀^2/4 := le_trans hεle (min_le_right _ _)
  set η := 2 * Real.sqrt ε with hη
  have hηpos : 0 < η := by positivity
  have hη2 : η^2 = 4 * ε := by rw [hη, mul_pow, Real.sq_sqrt hε.le]; ring
  have hηle : η ≤ η₀ := by
    have : η^2 ≤ η₀^2 := by rw [hη2]; linarith
    nlinarith
  let A := {h : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) | P.output h ≤ (1 + ε) / (d : ℝ)}
  have hA : MeasurableSet A := measurableSet_le P.measurable_output measurable_const
  have key := h d hd η hηpos hηle N P A hA ?_ ?_
  · rw [hη2] at key
    have : c / 4 * ((d : ℝ) * Real.sqrt d / ε) = c * ((d : ℝ) * Real.sqrt d / (4 * ε)) := by
      field_simp
    rw [this]; exact key
  · intro ρ hρ
    have hP : powerSum ρ.val 2 = 1 / (d : ℝ) := by
      have := aux_ml_excess hdpos ρ
      have hx : excess ρ.val = 0 := by
        unfold excess centered; rw [hρ, sub_self]; simp [powerSum]
      linarith
    refine le_trans (hS ρ) (measure_mono ?_)
    intro x hx
    simp only [Set.mem_ofPred_eq, abs_le, hP] at hx
    show P.output x ≤ (1 + ε) / (d : ℝ)
    have : (1 + ε) / (d : ℝ) = 1 / d + ε * (1 / d) := by ring
    linarith [hx.2]
  · intro ρ hρ
    have hx := aux_ml_excess hdpos ρ
    rw [hη2] at hρ
    refine le_trans (hS ρ) (measure_mono ?_)
    intro x hxs
    simp only [Set.mem_ofPred_eq, abs_le] at hxs
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hP : (1 + 4 * ε) / (d : ℝ) < powerSum ρ.val 2 := by
      have : (1 + 4 * ε) / (d : ℝ) = 1 / d + 4 * ε / d := by ring
      linarith
    have h1 : (1 - ε) * ((1 + 4 * ε) / (d : ℝ)) ≥ (1 + ε) / (d : ℝ) := by
      rw [mul_div_assoc', ge_iff_le, div_le_div_iff_of_pos_right hdR]; nlinarith
    have h2 : (1 - ε) * ((1 + 4 * ε) / (d : ℝ)) < (1 - ε) * powerSum ρ.val 2 :=
      mul_lt_mul_of_pos_left hP (by linarith)
    nlinarith [hxs.1]
