-- Prove2me | solution 1 for RobustQueueRatio.SPStability.lemma_1_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:51:21.256758+00:00
-- url     : https://prove2.me/submissions/054b3ecf-7aba-40f0-a06f-3555c8e50665

import Mathlib
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
open Matrix

open RobustQueueRatio.SPStability in
theorem solution {J : ℕ} (R : Matrix (Fin J) (Fin J) ℝ) (θ : Fin J → ℝ)
    (h : Fin J → ℝ) (hh : ∀ j, 1 ≤ h j) (ε : ℝ) (hε : 0 < ε)
    (α η : Finset (Fin J) → Fin J → ℝ)
    (hθ : ∀ a : Finset (Fin J), a.Nonempty →
      ∑ i ∈ a, h i * θ i - ∑ i ∈ aᶜ, α a i * θ i ≤ -ε)
    (hR : ∀ a : Finset (Fin J), a.Nonempty → ∀ j ∈ aᶜ,
      ∑ i ∈ a, h i * R i j ≤ ∑ i ∈ aᶜ, α a i * R i j)
    (hη₁ : ∀ b : Finset (Fin J), b.Nonempty → ∀ i ∈ b, 1 ≤ η b i)
    (hη₂ : ∀ b : Finset (Fin J), b.Nonempty → ∀ i ∈ b, ε ≤ ∑ j ∈ b, R i j * η b j) :
    RobustQueueRatio.SPStability.IsChenS R θ := by
  refine ⟨?_, h, fun j => lt_of_lt_of_le one_pos (hh j), ?_⟩
  · intro b hb
    refine ⟨fun i => η b i.1, fun i => lt_of_lt_of_le one_pos (hη₁ b hb i.1 i.2), fun i => ?_⟩
    have e : (R.submatrix (Subtype.val : b → Fin J) (Subtype.val : b → Fin J) *ᵥ
        fun i => η b i.1) i = ∑ j ∈ b, R i.1 j * η b j := by
      simp only [mulVec, dotProduct, submatrix_apply]
      exact Finset.sum_coe_sort b (fun j => R i.1 j * η b j)
    rw [e]; exact lt_of_lt_of_le hε (hη₂ b hb i.1 i.2)
  · intro a ha u hu heq
    -- extend u by zero
    let U : Fin J → ℝ := fun j => if hj : j ∈ aᶜ then u ⟨j, hj⟩ else 0
    have hU : ∀ j : (aᶜ : Finset (Fin J)), U j.1 = u j := fun j => by simp only [U, dif_pos j.2]
    have hU0 : ∀ j, 0 ≤ U j := fun j => by
      by_cases hj : j ∈ aᶜ
      · simp only [U, dif_pos hj]; exact hu _
      · simp only [U, dif_neg hj]; rfl
    have hmv : ∀ i' : a, (R.submatrix (Subtype.val : a → Fin J) (Subtype.val : (aᶜ : Finset (Fin J)) → Fin J)
        *ᵥ u) i' = ∑ j ∈ aᶜ, R i'.1 j * U j := by
      intro i'
      simp only [mulVec, dotProduct, submatrix_apply]
      rw [← Finset.sum_coe_sort aᶜ (fun j => R i'.1 j * U j)]
      exact Finset.sum_congr rfl (fun j _ => by rw [hU])
    have heq' : ∀ i ∈ aᶜ, θ i + ∑ j ∈ aᶜ, R i j * U j = 0 := by
      intro i hi
      have := heq ⟨i, hi⟩
      simp only [mulVec, dotProduct, submatrix_apply] at this
      rw [← Finset.sum_coe_sort aᶜ (fun j => R i j * U j)]
      convert this using 2
      exact Finset.sum_congr rfl (fun j _ => by rw [hU])
    simp_rw [hmv]
    rw [Finset.sum_coe_sort a (fun i => h i * (θ i + ∑ j ∈ aᶜ, R i j * U j))]
    have step1 : ∑ i ∈ a, h i * (θ i + ∑ j ∈ aᶜ, R i j * U j) =
        ∑ i ∈ a, h i * θ i + ∑ j ∈ aᶜ, U j * ∑ i ∈ a, h i * R i j := by
      rw [Finset.sum_congr rfl (fun i _ => (show h i * (θ i + ∑ j ∈ aᶜ, R i j * U j) =
          h i * θ i + ∑ j ∈ aᶜ, U j * (h i * R i j) by
            rw [mul_add, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl (fun j _ => by ring))),
        Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
    have step2 : ∑ j ∈ aᶜ, U j * ∑ i ∈ a, h i * R i j ≤
        ∑ j ∈ aᶜ, U j * ∑ i ∈ aᶜ, α a i * R i j :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hR a ha j hj) (hU0 j))
    have step3 : ∑ j ∈ aᶜ, U j * ∑ i ∈ aᶜ, α a i * R i j = - ∑ i ∈ aᶜ, α a i * θ i := by
      have : ∑ j ∈ aᶜ, U j * ∑ i ∈ aᶜ, α a i * R i j =
          ∑ i ∈ aᶜ, α a i * ∑ j ∈ aᶜ, R i j * U j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      rw [this, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have := heq' i hi
      have e2 : ∑ j ∈ aᶜ, R i j * U j = -θ i := by linarith
      rw [e2]; ring
    have h4 := hθ a ha
    rw [step1]
    linarith
