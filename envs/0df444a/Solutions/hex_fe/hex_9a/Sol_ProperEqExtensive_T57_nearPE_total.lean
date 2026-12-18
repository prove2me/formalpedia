-- Prove2me | solution 1 for ProperEqExtensive.T57.nearPE_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:27:53.323167+00:00
-- url     : https://prove2.me/submissions/9902ed66-a4eb-48aa-af80-a43b0b72bbe5

import Theorems.hex_92.hex_c7.Thm_ProperEqExtensive_T57_exists_nfProperEq

open ProperEqExtensive ProperEqExtensive.T57

theorem npt_approx (Γ : EFG) (xs : Γ.Profile) (δ : ℚ) (hδ : 0 < δ) :
    ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, Γ.profDist (Γ.ofRat x) xs ≤ δ := by
  set N : ℕ := ∑ i, (Γ.T i).m with hN
  set η : ℝ := (δ : ℝ) / (N + 1) with hη
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hηpos : 0 < η := by positivity
  have hq : ∀ r : ℝ, ∃ q : ℚ, |(q : ℝ) - r| < η := by
    intro r
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show r - η < r + η by linarith)
    exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose f hf using hq
  refine ⟨fun i σ => f (xs i σ), ?_⟩
  unfold EFG.profDist EFG.ofRat
  have hsum : ∑ i, ∑ σ, (((f (xs i σ) : ℚ) : ℝ) - xs i σ) ^ 2 ≤ ∑ i : Fin Γ.n, ∑ _σ : Fin (Γ.T i).m, η ^ 2 := by
    apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro σ _
    have := hf (xs i σ)
    have h0 := abs_nonneg ((f (xs i σ) : ℝ) - xs i σ)
    rw [← sq_abs]; nlinarith
  have hsum2 : ∑ i : Fin Γ.n, ∑ _σ : Fin (Γ.T i).m, η ^ 2 = (N : ℝ) * η ^ 2 := by
    simp [hN, Finset.sum_mul]
  rw [hsum2] at hsum
  have hb : (N : ℝ) * η ^ 2 ≤ ((N + 1) * η) ^ 2 := by
    have : (N : ℝ) ≤ (N + 1) ^ 2 := by nlinarith
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hη' : ((N : ℝ) + 1) * η = δ := by rw [hη]; field_simp
  calc Real.sqrt _ ≤ Real.sqrt (((N + 1) * η) ^ 2) := Real.sqrt_le_sqrt (hsum.trans hb)
    _ = (N + 1) * η := Real.sqrt_sq (by positivity)
    _ = δ := hη'

theorem solution (C : EFG → Prop) : (nearPEProblem C).Total := by
  intro c
  by_cases h : ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ
  · obtain ⟨Γ, δ, hC, hδ, hc⟩ := h
    obtain ⟨xs, hxs⟩ := exists_nfProperEq Γ
    obtain ⟨x, hx⟩ := npt_approx Γ xs δ hδ
    exact ⟨Γ.encProfile x, Or.inr ⟨Γ, δ, hC, hδ, hc, x, rfl, xs, hxs, hx⟩⟩
  · exact ⟨[], Or.inl h⟩
