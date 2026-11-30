-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.ellipsoid_row_max_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:26:12.731225+00:00
-- url     : https://prove2.me/submissions/b8210e00-546e-4a7d-a2dd-ec33e5f1eafe

import Mathlib
import Theorems.hex_2e.hex_af.Thm_RobustOpt2009_RobustMDP_RobustDP_ellipsoid_row_max_bound

open Matrix in
theorem solution {n : ℕ} (q v y : Fin n → ℝ) (κ ρ : ℝ) (hρ : 0 ≤ ρ)
    (hq : ∑ j, q j = 1) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (hy : ∀ i, ∑ j, H i j * y j = v i - κ) (hy0 : ∑ j, y j = 0)
    (hpos : ∀ j, 0 ≤ q j + ρ * y j / Real.sqrt (∑ i, ∑ k, y i * H i k * y k)) :
    IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
        {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧
          ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) ≤ ρ ^ 2})
      (∑ j, q j * v j + ρ * Real.sqrt (∑ i, ∑ j, y i * H i j * y j)) := by
  set B := ∑ i, ∑ j, y i * H i j * y j with hBdef
  have hB0 : 0 ≤ B := by
    by_cases hz : y = 0
    · simp [hBdef, hz]
    · have := hH.dotProduct_mulVec_pos hz
      have e2 : star y ⬝ᵥ (H *ᵥ y) = B := by
        simp only [hBdef, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e2] at this; exact this.le
  set s := ρ / Real.sqrt B with hs
  have hpos' : ∀ j, 0 ≤ q j + s * y j := fun j => by
    have := hpos j
    rwa [show s * y j = ρ * y j / Real.sqrt B by rw [hs]; ring]
  have hsB : s * B = ρ * Real.sqrt B := by
    rcases eq_or_lt_of_le hB0 with h0 | h0
    · rw [← h0]; simp
    · have hsq : 0 < Real.sqrt B := Real.sqrt_pos.mpr h0
      rw [hs]; field_simp
      rw [Real.sq_sqrt hB0]
  have hs2B : s ^ 2 * B ≤ ρ ^ 2 := by
    rcases eq_or_lt_of_le hB0 with h0 | h0
    · rw [← h0]; simp; positivity
    · rw [hs, div_pow, Real.sq_sqrt hB0, div_mul_cancel₀ _ h0.ne']
  refine ⟨⟨fun j => q j + s * y j, ⟨⟨hpos', ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hy0, hq]; ring
  · show ∑ i, ∑ j, (q i + s * y i - q i) * H i j * (q j + s * y j - q j) ≤ ρ ^ 2
    have e : ∑ i, ∑ j, (q i + s * y i - q i) * H i j * (q j + s * y j - q j) = s ^ 2 * B := by
      simp only [hBdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]; exact hs2B
  · show ∑ j, (q j + s * y j) * v j = _
    have hyv : ∑ j, y j * v j = B := by
      have h1 : ∑ i, y i * (v i - κ) = ∑ i, y i * v i - κ * ∑ i, y i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ j, y j * v j = ∑ i, y i * (v i - κ) := by rw [h1, hy0]; ring
      rw [h2, hBdef]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hy i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e : ∑ j, (q j + s * y j) * v j = ∑ j, q j * v j + s * ∑ j, y j * v j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hyv, hsB]
  · rintro _ ⟨p, hp, rfl⟩
    exact RobustOpt2009.RobustMDP.RobustDP.ellipsoid_row_max_bound q v y κ ρ hρ hq H hH hy p hp
