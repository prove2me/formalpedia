-- Prove2me | solution 1 for StationaryBipMatching.cmp_test_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:07:10.566787+00:00
-- url     : https://prove2.me/submissions/5669d1a5-5f5f-46f6-a78a-8e8173033426

import Theorems.hex_48.hex_a5.Thm_StationaryBipMatching_cmp_slot_test_function
import Theorems.hex_21.hex_93.Thm_StationaryBipMatching_slot_avail_disc_bound
import Theorems.hex_ee.hex_31.Thm_StationaryBipMatching_slot_disc_bound_limit
import Theorems.hex_4c.hex_d4.Thm_StationaryBipMatching_cmp_phi_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical

open StationaryBipMatching DynStochMatching.Reward

theorem solution : ∃ ζ₀ δ : ℝ, 0 < ζ₀ ∧ 0 < δ ∧
    ∀ (m k : ℕ) (lam mu : Fin m → ℝ) (gam w : Fin k → ℝ) (E : Fin m → Fin k → Prop)
      (x : Fin m → Fin k → ℝ) (xa : Fin m → ℝ) (ε' : ℝ),
      (∀ i, 0 < lam i) → (∀ i, 0 < mu i) → (∀ j, 0 < gam j) → (∀ j, 0 ≤ w j) →
      0 < ε' → ε' < δ →
      (∀ i j, 0 ≤ x i j) → (∀ i, 0 ≤ xa i) →
      (∀ i, xa i + ∑ j ∈ Finset.univ.filter (fun j => E i j), x i j ≤ lam i) →
      (∀ j (H : Finset (Fin m)), ∑ i ∈ H.filter (fun i => E i j), x i j ≤
        gam j * (1 - Real.exp (-(∑ i ∈ H, lam i / mu i)))) →
      (∀ i j, E i j → (1 - ε') * (xa i / mu i) ≤ x i j / gam j ∧ x i j / gam j ≤ xa i / mu i) →
      (∀ j, ((∃ i, E i j) ∨ 0 < w j) →
        1 - 2 * ε' ≤ ∑ i ∈ Finset.univ.filter (fun i => E i j), x i j / gam j) →
      ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (W : CmpState m n → ℝ) (C : ℝ), Monotone W ∧
        (∀ y, |W y| ≤ C) ∧ ∀ y, (1 - 1 / Real.exp 1 + ζ₀) * ∑ j, w j - η - cmpAvail w E y ≤
          cmpGen lam mu gam E n W y := by
  obtain ⟨ζ₀, δ, hζ₀, hδ, PHI⟩ := cmp_phi_bound
  refine ⟨ζ₀, min δ (1 / 4), hζ₀, lt_min hδ (by norm_num), ?_⟩
  intro m k lam mu gam w E x xa ε' hlam hmu hgam hw hε' hεδ hx hxa h1 h2 h3 h4 η hη
  have hεδ' : ε' < δ := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hε14 : ε' < 1 / 4 := lt_of_lt_of_le hεδ (min_le_right _ _)
  set Wt := ∑ j, w j with hWt
  have hWt0 : 0 ≤ Wt := Finset.sum_nonneg (fun j _ => hw j)
  set ε := η / (2 * (Wt + 1)) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨L, S, N₀, hL, hS, LIM⟩ := slot_disc_bound_limit lam mu gam E hlam hmu hgam ε hεpos
  obtain ⟨N₁, TF⟩ :=
    cmp_slot_test_function lam mu gam w E hlam hmu hgam hw L hL S hS (η / 2) (by positivity)
  obtain ⟨hNpos, hnu, hp, hB⟩ := LIM (max N₀ N₁) (le_max_left _ _)
  obtain ⟨W, C, hWm, hWb, hG⟩ := TF (max N₀ N₁) (le_max_right _ _)
  refine ⟨0, W, C, hWm, hWb, fun y => ?_⟩
  have hA := slot_avail_disc_bound lam mu gam w E hlam hmu hgam hw L hL (S / (max N₀ N₁ : ℕ))
    (by positivity) (max N₀ N₁) hnu hp
  have hj : ∀ j, w j * (1 - 1 / Real.exp 1 + ζ₀) - w j * ε ≤
      w j * (1 - slotDiscBound lam mu gam E L (S / (max N₀ N₁ : ℕ)) (max N₀ N₁) j) := by
    intro j
    by_cases hwj : w j = 0
    · simp [hwj]
    · have hwpos : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hwj)
      have hex : ∃ i, E i j := by
        by_contra hne
        simp only [not_exists] at hne
        have h4j := h4 j (Or.inr hwpos)
        have hempty : Finset.univ.filter (fun i => E i j) = ∅ := by
          ext i; simp [hne i]
        rw [hempty, Finset.sum_empty] at h4j
        linarith
      have hφ := PHI m k lam mu gam E x xa ε' hlam hmu hgam hε' hεδ' hx hxa h1 h2 h3
        (fun j hj => h4 j (Or.inl hj)) j hex
      have hBj := hB j
      have hle : 1 - 1 / Real.exp 1 + ζ₀ - ε ≤
          1 - slotDiscBound lam mu gam E L (S / (max N₀ N₁ : ℕ)) (max N₀ N₁) j := by linarith
      have := mul_le_mul_of_nonneg_left hle (hw j)
      linarith
  have hsum : (1 - 1 / Real.exp 1 + ζ₀) * Wt - Wt * ε ≤
      ∑ j, w j * (1 - slotDiscBound lam mu gam E L (S / (max N₀ N₁ : ℕ)) (max N₀ N₁) j) := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at this
    rw [hWt]; linarith
  have hWe : Wt * ε ≤ η / 2 := by
    have h' : Wt * ε = η / 2 * (Wt / (Wt + 1)) := by rw [hε]; field_simp
    rw [h']
    have : Wt / (Wt + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  have := hG y
  linarith
