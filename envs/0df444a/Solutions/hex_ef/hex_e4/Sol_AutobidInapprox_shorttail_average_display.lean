-- Prove2me | solution 1 for AutobidInapprox.shorttail_average_display
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:28:28.488889+00:00
-- url     : https://prove2.me/submissions/ed381102-ce67-4aed-8fee-9aa474becc90

import Mathlib

theorem solution (ε s M α : ℝ) (t₀ T : ℕ) (x p : ℕ → ℝ) (hT1 : 1 ≤ T)
    (hT : t₀ ≤ T) (hx0 : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ x τ) (hp : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ p τ)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (hM : (1 + ε) / M ≤ (1 + s) * (1 + ε))
    (h20 : (1 + ε) * t₀ + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t₀, x τ <
      (1 + s) * (∑ τ ∈ Finset.Icc 1 t₀, p τ + (1 + ε) * ∑ τ ∈ Finset.Icc 1 t₀, x τ))
    (hshort : (T : ℝ) - t₀ - 1 ≤ α * T) :
    (1 + ε) + (1 + ε) / M * ((1 / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, x τ) <
      (1 + s) * ((1 / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, p τ +
        (1 + ε) * ((1 / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, x τ)) + (1 + ε) * (α + 1 / T) := by
  set A := ∑ τ ∈ Finset.Icc 1 T, x τ with hA
  set a := ∑ τ ∈ Finset.Icc 1 t₀, x τ with ha
  set P := ∑ τ ∈ Finset.Icc 1 T, p τ with hP
  set p0 := ∑ τ ∈ Finset.Icc 1 t₀, p τ with hp0
  have hsub : Finset.Icc 1 t₀ ⊆ Finset.Icc 1 T := Finset.Icc_subset_Icc le_rfl hT
  have haA : a ≤ A := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hx0 i hi)
  have hpP : p0 ≤ P := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hp i hi)
  have h1 : 0 ≤ (A - a) * ((1 + s) * (1 + ε) - (1 + ε) / M) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 + s) * (P - p0) := mul_nonneg (by linarith) (by linarith)
  have h3 : (1 + ε) * ((T : ℝ) - t₀) ≤ (1 + ε) * (α * T + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have key : (1 + ε) * T + (1 + ε) / M * A <
      (1 + s) * (P + (1 + ε) * A) + (1 + ε) * (α * T + 1) := by
    nlinarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hL : (1 + ε) + (1 + ε) / M * ((1 / (T : ℝ)) * A) =
      (1 / (T : ℝ)) * ((1 + ε) * T + (1 + ε) / M * A) := by
    field_simp
  have hR : (1 + s) * ((1 / (T : ℝ)) * P + (1 + ε) * ((1 / (T : ℝ)) * A)) + (1 + ε) * (α + 1 / T) =
      (1 / (T : ℝ)) * ((1 + s) * (P + (1 + ε) * A) + (1 + ε) * (α * T + 1)) := by
    field_simp
  rw [hL, hR]
  exact mul_lt_mul_of_pos_left key (by positivity)
