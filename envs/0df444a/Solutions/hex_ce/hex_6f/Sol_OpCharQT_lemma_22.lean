-- Prove2me | solution 1 for OpCharQT.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:26:34.905589+00:00
-- url     : https://prove2.me/submissions/bb6ba102-d558-46c8-8e8b-060ef1deecde

import Mathlib

set_option autoImplicit false
open MeasureTheory

theorem solution {Λ : Type*} [MeasurableSpace Λ] (m : MeasureTheory.Measure Λ)
    [MeasureTheory.IsProbabilityMeasure m] (n : ℕ) (Cfam : Λ → Matrix (Fin n) (Fin n) ℝ)
    (hL2 : ∀ i j, MeasureTheory.MemLp (fun x => Cfam x i j) 2 m)
    (Cm : Matrix (Fin n) (Fin n) ℝ) (hC : ∀ i j, Cm i j = ∫ x, Cfam x i j ∂m)
    (horth : Cm * Cm.transpose = 1) :
    (∀ᵐ x ∂m, Cfam x = Cm) ↔ ∀ i j, ∫ x, (Cfam x * (Cfam x).transpose) i j ∂m = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  constructor
  · intro h i j
    rw [← horth]
    have : (fun x => (Cfam x * (Cfam x).transpose) i j) =ᵐ[m] fun _ => (Cm * Cm.transpose) i j := by
      filter_upwards [h] with x hx; rw [hx]
    rw [integral_congr_ae this]; simp
  · intro h
    have hint : ∀ i j, Integrable (fun x => Cfam x i j) m := fun i j => (hL2 i j).integrable (by norm_num)
    have hsq : ∀ i j, Integrable (fun x => (Cfam x i j)^2) m := fun i j => (hL2 i j).integrable_sq
    have hexp : ∀ i j, (fun x => (Cfam x i j - Cm i j)^2) = fun x => (Cfam x i j)^2 - 2 * Cm i j * Cfam x i j + (Cm i j)^2 := by
      intro i j; ext x; ring
    have hd : ∀ i j, Integrable (fun x => (Cfam x i j - Cm i j)^2) m := by
      intro i j
      rw [hexp]
      exact ((hsq i j).sub ((hint i j).const_mul _)).add (integrable_const _)
    have key : ∀ i, ∑ j, ∫ x, (Cfam x i j - Cm i j)^2 ∂m = 0 := by
      intro i
      have h1 : ∀ j, ∫ x, (Cfam x i j - Cm i j)^2 ∂m = ∫ x, (Cfam x i j)^2 ∂m - (Cm i j)^2 := by
        intro j
        have i1 : Integrable (fun x => 2 * Cm i j * Cfam x i j) m := (hint i j).const_mul _
        have i2 : Integrable (fun x => Cfam x i j ^ 2 - 2 * Cm i j * Cfam x i j) m := (hsq i j).sub i1
        rw [hexp, integral_add i2 (integrable_const _), integral_sub (hsq i j) i1, integral_const_mul, ← hC]
        simp; ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib]
      have h2 := h i i
      have h3 : ∑ j, (Cm i j)^2 = 1 := by
        have := congrFun (congrFun horth i) i
        simp [Matrix.mul_apply] at this
        rw [← this]; exact Finset.sum_congr rfl (fun j _ => by ring)
      have h4 : ∑ j, ∫ x, (Cfam x i j)^2 ∂m = 1 := by
        rw [← integral_finsetSum _ (fun j _ => hsq i j)]
        simp at h2
        rw [← h2]; congr 1; ext x; simp [Matrix.mul_apply, pow_two]
      rw [h3, h4]; ring
    have hz : ∀ i j, ∫ x, (Cfam x i j - Cm i j)^2 ∂m = 0 := by
      intro i j
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => integral_nonneg (fun x => sq_nonneg _))).1 (key i) j (Finset.mem_univ _)
    have hae : ∀ i j, ∀ᵐ x ∂m, Cfam x i j = Cm i j := by
      intro i j
      have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (hd i j)).1 (hz i j)
      filter_upwards [this] with x hx
      have h5 : (Cfam x i j - Cm i j)^2 = 0 := hx
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h5)
    have := ae_all_iff.2 (fun i => ae_all_iff.2 (hae i))
    filter_upwards [this] with x hx
    ext i j; exact hx i j
