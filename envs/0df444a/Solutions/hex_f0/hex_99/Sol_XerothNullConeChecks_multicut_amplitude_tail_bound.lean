-- Prove2me | solution 1 for XerothNullConeChecks.multicut_amplitude_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:41:29.858576+00:00
-- url     : https://prove2.me/submissions/b9ef48ed-c989-49da-8404-c02c20f85338

import Mathlib

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →L[ℂ] E)
    (hP : ∀ j z, ‖P j z‖ ≤ ‖z‖) (last : E ≃ₗᵢ[ℂ] E) (φ ψ : E) (n : ℕ) :
    let full : ℕ → E := Nat.rec ψ (fun j x => U j x)
    let cut : ℕ → E := Nat.rec ψ (fun j x => P j (U j x))
    ‖inner ℂ φ (last (full n)) - inner ℂ φ (last (cut n))‖ ≤
      ‖φ‖ * ∑ j ∈ Finset.range n, ‖full (j + 1) - P j (full (j + 1))‖ := by
  intro full cut
  have tailBound (k : ℕ) :
      ‖full k - cut k‖ ≤ ∑ j ∈ Finset.range k, ‖full (j + 1) - P j (full (j + 1))‖ := by
    induction k with
    | zero => simp [full, cut]
    | succ k ih =>
      let y := U k (cut k)
      have tri : ‖full (k+1) - P k y‖ ≤
          ‖full (k+1) - P k (full (k+1))‖ + ‖P k (full (k+1)) - P k y‖ := by
        simpa only [dist_eq_norm] using dist_triangle (full (k+1)) (P k (full (k+1))) (P k y)
      have h : ‖P k (full (k+1)) - P k y‖ ≤ ‖full k - cut k‖ := by
        rw [← (P k).map_sub]
        calc _ ≤ ‖full (k+1) - y‖ := hP k _
          _ = _ := by change ‖U k (full k) - U k (cut k)‖ = _; rw [← (U k).map_sub, (U k).norm_map]
      rw [Finset.sum_range_succ]
      change ‖full (k+1) - P k y‖ ≤ _
      linarith
  rw [← inner_sub_right, ← last.map_sub]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (by rw [last.norm_map]; exact mul_le_mul_of_nonneg_left (tailBound n) (norm_nonneg _))
#print axioms solution
