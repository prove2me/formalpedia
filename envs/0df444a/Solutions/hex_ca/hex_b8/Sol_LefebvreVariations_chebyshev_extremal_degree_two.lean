-- Prove2me | solution 1 for LefebvreVariations.chebyshev_extremal_degree_two
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:11:18.770975+00:00
-- url     : https://prove2.me/submissions/34864275-3c58-4e95-9d07-3054a1519235

import Mathlib
import Definitions.hex_bd.hex_82.Def_RobustFcstAgg_ivlSet
import Definitions.hex_9e.hex_6e.Def_RobustFcstAgg_IsIvlMinimizer
import Definitions.hex_5b.hex_d6.Def_RobustFcstAgg_chebHat

set_option autoImplicit false

open Polynomial RobustFcstAgg

namespace ChebW

lemma eval_quad (p : ℝ[X]) (hp : p.natDegree ≤ 2) (x : ℝ) :
    p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 := by
  rw [eval_eq_sum_range' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]

/-- the interpolation identity at the nodes `1, (n+1)/2, n` -/
lemma interp (p : ℝ[X]) (hp : p.natDegree ≤ 2) (n : ℝ) :
    (n - 1) ^ 2 * p.eval 0 = n * (n + 1) * p.eval 1 - 4 * n * p.eval ((n + 1) / 2)
      + (n + 1) * p.eval n := by
  rw [eval_quad p hp, eval_quad p hp, eval_quad p hp, eval_quad p hp]
  ring

lemma chebHat_eq (n : ℕ) : chebHat n 2 =
    C ((2 * (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ 2 - 1)⁻¹) *
      (2 * (C (2 / ((n : ℝ) - 1)) * X - C (((n : ℝ) + 1) / ((n : ℝ) - 1))) ^ 2 - 1) := by
  unfold chebHat
  simp only [show ((2 : ℕ) : ℤ) = 2 from rfl, Polynomial.Chebyshev.T_two]
  congr 2
  · first | simp | (simp; ring)
  · simp [sub_comp, mul_comp]

lemma chebHat_eval (n : ℕ) (x : ℝ) : (chebHat n 2).eval x =
    (2 * (2 / ((n : ℝ) - 1) * x - ((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ 2 - 1) /
      (2 * (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ 2 - 1) := by
  rw [chebHat_eq]; simp; ring

lemma chebHat_deg (n : ℕ) : (chebHat n 2).natDegree ≤ 2 := by
  rw [chebHat_eq]
  compute_degree

end ChebW

open ChebW in
theorem solution (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (ivlSet n 2) (((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2 + 6 * n + 1)) ∧
    IsIvlMinimizer n 2 (chebHat n 2) ∧
    ∀ p : ℝ[X], IsIvlMinimizer n 2 p → p = chebHat n 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hD : (0 : ℝ) < (n : ℝ) ^ 2 + 6 * n + 1 := by positivity
  set E := ((n : ℝ) - 1) ^ 2 / ((n : ℝ) ^ 2 + 6 * n + 1) with hE
  -- closed form of chebHat
  have hval : ∀ x : ℝ, (chebHat n 2).eval x =
      E * (2 * ((2 * x - ((n : ℝ) + 1)) / ((n : ℝ) - 1)) ^ 2 - 1) := by
    intro x
    have hd' : (n : ℝ) - 1 ≠ 0 := hd.ne'
    have hden : 2 * (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ 2 - 1 = ((n : ℝ) ^ 2 + 6 * n + 1) / ((n : ℝ) - 1) ^ 2 := by
      field_simp; ring
    rw [chebHat_eval, hden, hE]
    field_simp
  have h0 : (chebHat n 2).eval 0 = 1 := by
    rw [hval, hE]; field_simp; ring
  have hbound : ∀ x ∈ Set.Icc (1 : ℝ) n, |(chebHat n 2).eval x| ≤ E := by
    intro x hx
    rw [hval]
    have hE0 : 0 ≤ E := by positivity
    have hm : |(2 * x - ((n : ℝ) + 1)) / ((n : ℝ) - 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hm2 : ((2 * x - ((n : ℝ) + 1)) / ((n : ℝ) - 1)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((2 * x - ((n : ℝ) + 1)) / ((n : ℝ) - 1))]
    rw [abs_mul, abs_of_nonneg hE0]
    have : |2 * ((2 * x - ((n : ℝ) + 1)) / ((n : ℝ) - 1)) ^ 2 - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((2 * x - ((n : ℝ) + 1)) / ((n : ℝ) - 1))]
    nlinarith
  have hmem : E ∈ ivlSet n 2 := ⟨chebHat n 2, chebHat_deg n, h0, hbound⟩
  -- lower bound via interpolation
  have hlow : ∀ p : ℝ[X], p.natDegree ≤ 2 → p.eval 0 = 1 → ∀ F : ℝ,
      (∀ x ∈ Set.Icc (1 : ℝ) n, |p.eval x| ≤ F) →
      ((n : ℝ) - 1) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * p.eval 1 - 4 * (n : ℝ) * p.eval (((n : ℝ) + 1) / 2)
        + ((n : ℝ) + 1) * p.eval (n : ℝ) ∧
      |p.eval 1| ≤ F ∧ |p.eval (((n : ℝ) + 1) / 2)| ≤ F ∧ |p.eval (n : ℝ)| ≤ F := by
    intro p hp hp0 F hF
    refine ⟨?_, hF 1 ⟨le_rfl, by linarith⟩, hF _ ⟨by linarith, by linarith⟩, hF _ ⟨by linarith, le_rfl⟩⟩
    have := interp p hp n
    rw [hp0, mul_one] at this
    exact this
  have hleast : IsLeast (ivlSet n 2) E := by
    refine ⟨hmem, ?_⟩
    rintro F ⟨p, hp, hp0, hF⟩
    obtain ⟨hid, h1, h2, h3⟩ := hlow p hp hp0 F hF
    rw [abs_le] at h1 h2 h3
    rw [hE, div_le_iff₀ hD]
    have hn0 : (0 : ℝ) ≤ n := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1.2 (by positivity : (0:ℝ) ≤ n * (n + 1)),
      mul_le_mul_of_nonneg_left h2.1 (by positivity : (0:ℝ) ≤ 4 * n),
      mul_le_mul_of_nonneg_left h3.2 (by positivity : (0:ℝ) ≤ n + 1)]
  refine ⟨hleast, ⟨chebHat_deg n, h0, E, hleast, hbound⟩, ?_⟩
  rintro p ⟨hp, hp0, F, hFl, hF⟩
  have hFE : F = E := hFl.unique hleast
  rw [hFE] at hF
  obtain ⟨hid, h1, h2, h3⟩ := hlow p hp hp0 E hF
  rw [abs_le] at h1 h2 h3
  have hn0 : (0 : ℝ) < n := by linarith
  -- slack decomposition: all three bounds are tight
  have hsum : n * (n + 1) * (E - p.eval 1) + 4 * n * (E + p.eval (((n : ℝ) + 1) / 2))
      + (n + 1) * (E - p.eval (n : ℝ)) = 0 := by
    have : E * ((n : ℝ) ^ 2 + 6 * n + 1) = ((n : ℝ) - 1) ^ 2 := by
      rw [hE]; field_simp
    nlinarith
  have t1 : 0 ≤ n * (n + 1) * (E - p.eval 1) := by
    apply mul_nonneg (by positivity); linarith
  have t2 : 0 ≤ 4 * n * (E + p.eval (((n : ℝ) + 1) / 2)) := by
    apply mul_nonneg (by positivity); linarith
  have t3 : 0 ≤ (n + 1) * (E - p.eval (n : ℝ)) := by
    apply mul_nonneg (by positivity); linarith
  have e1 : p.eval 1 = E := by
    have : n * (n + 1) * (E - p.eval 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exfalso; have : (0:ℝ) < n * (n + 1) := by positivity
      linarith
    · linarith
  have e2 : p.eval (((n : ℝ) + 1) / 2) = -E := by
    have : 4 * n * (E + p.eval (((n : ℝ) + 1) / 2)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exfalso; have : (0:ℝ) < 4 * n := by positivity
      linarith
    · linarith
  have e3 : p.eval (n : ℝ) = E := by
    have : (n + 1) * (E - p.eval (n : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exfalso; linarith
    · linarith
  -- chebHat takes the same values
  have c1 : (chebHat n 2).eval 1 = E := by
    rw [hval]; field_simp; ring
  have c2 : (chebHat n 2).eval (((n : ℝ) + 1) / 2) = -E := by
    rw [hval]; field_simp; ring
  have c3 : (chebHat n 2).eval (n : ℝ) = E := by
    rw [hval]; field_simp; ring
  have hq : p - chebHat n 2 = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p - chebHat n 2)
      ({1, ((n : ℝ) + 1) / 2, (n : ℝ)} : Finset ℝ)
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [e1, e2, e3, c1, c2, c3]
    · have hne1 : (1 : ℝ) ≠ ((n : ℝ) + 1) / 2 := by intro h; linarith
      have hne2 : (1 : ℝ) ≠ (n : ℝ) := by intro h; linarith
      have hne3 : ((n : ℝ) + 1) / 2 ≠ (n : ℝ) := by intro h; linarith
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
      have := natDegree_sub_le p (chebHat n 2)
      have := chebHat_deg n
      omega
  exact sub_eq_zero.mp hq
