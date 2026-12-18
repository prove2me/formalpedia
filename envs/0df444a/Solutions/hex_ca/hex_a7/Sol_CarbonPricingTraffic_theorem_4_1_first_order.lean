-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_1_first_order
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:07:28.98267+00:00
-- url     : https://prove2.me/submissions/a0a694ca-86b8-4e22-886e-64e2438a8657

import Mathlib

theorem solution {P J : Type} [Fintype P] [Fintype J] (F : Set (P → ℝ))
    (hF : Convex ℝ F) (f : (P → ℝ) → ℝ) (τs : P → ℝ) (gs : J → P → ℝ) (lam α : J → ℝ)
    (xs : P → ℝ) (hxs : xs ∈ F) (hmin : ∀ x ∈ F, f xs ≤ f x)
    (hderiv : ∀ x ∈ F, HasDerivWithinAt (fun t : ℝ => f (xs + t • (x - xs)))
      ((τs + ∑ j, (lam j * α j) • gs j) ⬝ᵥ (x - xs)) (Set.Ici 0) 0) :
    ∀ x ∈ F, -∑ j, lam j * ((α j • gs j) ⬝ᵥ (x - xs)) ≤ τs ⬝ᵥ (x - xs) := by
  intro x hx
  set d := (τs + ∑ j, (lam j * α j) • gs j) ⬝ᵥ (x - xs) with hd
  have hnn : 0 ≤ d := by
    have h1 := (hderiv x hx).mono (Set.Ioi_subset_Ici_self)
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Set.Ioi 0)).mp h1
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t htI
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero]
    have hmem : xs + t • (x - xs) ∈ F := by
      have e : xs + t • (x - xs) = (1 - t) • xs + t • x := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [e]; exact hF hxs hx (by linarith [htI.2]) htI.1.le (by ring)
    exact div_nonneg (sub_nonneg.mpr (hmin _ hmem)) htI.1.le
  have hexp : d = τs ⬝ᵥ (x - xs) + ∑ j, lam j * ((α j • gs j) ⬝ᵥ (x - xs)) := by
    rw [hd, add_dotProduct, sum_dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  linarith
