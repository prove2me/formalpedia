-- Prove2me | solution 1 for P2M_GlobalTheory_TwV_AdInt_norm_le_one_of_isIntegral__2abcaf27948f
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:39:05.276204+00:00
-- url     : https://prove2.me/submissions/2b4699ee-89b8-4cde-98ef-6cefe93d2224

import Mathlib
open Polynomial

theorem solution {C : Type} [NormedField C] [IsUltrametricDist C] {x : C}
    (hx : @IsIntegral ℤ C _ _ (Ring.toIntAlgebra C) x) : ‖x‖ ≤ 1 := by
  obtain ⟨p, hm, hr⟩ := hx
  by_contra hlt
  have h1 : 1 < ‖x‖ := not_le.mp hlt
  have hx0 : 0 < ‖x‖ := lt_trans zero_lt_one h1
  have e : ∀ z : ℤ, (algebraMap ℤ C) z = (z : C) := fun z => eq_intCast (algebraMap ℤ C) z
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hr
  have hlc : p.coeff p.natDegree = 1 := hm
  rw [hlc, map_one, one_mul] at hr
  set n := p.natDegree with hn
  -- the tail has small norm
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    rw [this] at hr
    simp at hr
  have hbound : ‖∑ i ∈ Finset.range n, (algebraMap ℤ C) (p.coeff i) * x ^ i‖ ≤ ‖x‖ ^ (n - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    rw [norm_mul, norm_pow, e]
    have hz : ‖((p.coeff i : ℤ) : C)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one C _
    calc ‖((p.coeff i : ℤ) : C)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i :=
          mul_le_mul_of_nonneg_right hz (by positivity)
      _ = ‖x‖ ^ i := one_mul _
      _ ≤ ‖x‖ ^ (n - 1) := pow_le_pow_right₀ h1.le hi'
  have hxn : x ^ n = -∑ i ∈ Finset.range n, (algebraMap ℤ C) (p.coeff i) * x ^ i := by
    linear_combination hr
  have hnorm : ‖x‖ ^ n ≤ ‖x‖ ^ (n - 1) := by
    rw [← norm_pow, hxn, norm_neg]; exact hbound
  have hpow : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := by
    apply pow_lt_pow_right₀ h1; omega
  exact absurd hnorm (not_le.mpr hpow)
