-- Prove2me | solution 1 for OptimalSpectrum.Entangled.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:01:26.200311+00:00
-- url     : https://prove2.me/submissions/40ea53ab-5865-4bcd-aa87-1dde7bed1ac0

import Mathlib
import Definitions.hex_0f.hex_85.Def_OptimalSpectrum_Entangled_phiPoly
import Definitions.hex_3a.hex_fe.Def_OptimalSpectrum_Entangled_psiPoly
import Definitions.hex_72.hex_4f.Def_OptimalSpectrum_Entangled_supNormDeriv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace A1Aux

open Polynomial Polynomial.Chebyshev OptimalSpectrum.Entangled

/-- Derivatives of a composition with an affine map. -/
lemma iterate_derivative_comp_affine (p : ℝ[X]) (a b : ℝ) (r : ℕ) :
    derivative^[r] (p.comp (C a * (X - C b))) = C (a ^ r) * (derivative^[r] p).comp (C a * (X - C b)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp,
      Function.iterate_succ_apply']
    have : derivative (C a * (X - C b)) = C a := by
      rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one]
    rw [this, pow_succ, Polynomial.C_mul]
    ring

lemma iterate_derivative_sub_C (f : ℝ[X]) (c : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    derivative^[r] (f - C c) = derivative^[r] f := by
  rw [iterate_derivative_sub, Polynomial.iterate_derivative_C (by omega), sub_zero]

lemma eval_deriv_cheb (k : ℕ) (a b c : ℝ) (r : ℕ) (hr : 1 ≤ r) (x : ℝ) :
    (derivative^[r] ((T ℝ (k : ℤ)).comp (C a * (X - C b)) - C c)).eval x =
      a ^ r * (derivative^[r] (T ℝ (k : ℤ))).eval (a * (x - b)) := by
  rw [iterate_derivative_sub_C _ _ r hr, iterate_derivative_comp_affine]
  simp [eval_comp]

/-! ### Global bound on `[-1, 1]` from the nonnegative Chebyshev expansion -/

lemma abs_iterate_derivative_le_at_one (k r : ℕ) (y : ℝ) (hy : |y| ≤ 1) :
    |(derivative^[r] (T ℝ (k : ℤ))).eval y| ≤ (derivative^[r] (T ℝ (k : ℤ))).eval 1 := by
  have key : ∀ q ∈ Submodule.span ℕ ((fun m : ℕ => T ℝ (m : ℤ)) '' Set.Icc 0 (k - r)),
      |q.eval y| ≤ q.eval 1 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨m, _, rfl⟩ := hp
      rw [T_eval_one]
      exact abs_eval_T_real_le_one _ hy
    | zero => simp
    | add p q _ _ hp hq =>
      rw [eval_add, eval_add]
      exact (abs_add_le _ _).trans (add_le_add hp hq)
    | smul n p _ hp =>
      rw [nsmul_eq_mul, eval_mul, eval_mul, abs_mul]
      simp only [eval_natCast, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  exact key _ (T_iterate_derivative_mem_span_T (R := ℝ) k r)

lemma deriv_at_one_le (k r : ℕ) (hrk : r ≤ k) :
    (derivative^[r] (T ℝ (k : ℤ))).eval 1 ≤ (k : ℝ) ^ (2 * r) / ∏ l ∈ Finset.range r, (2 * (l : ℝ) + 1) := by
  have h := iterate_derivative_T_eval_one (R := ℝ) (k : ℤ) r
  push_cast at h
  have hpos : 0 < ∏ l ∈ Finset.range r, (2 * (l : ℝ) + 1) := Finset.prod_pos (fun l _ => by positivity)
  rw [le_div_iff₀ hpos, mul_comm, h, pow_mul]
  calc ∏ x ∈ Finset.range r, ((k : ℝ) ^ 2 - (x : ℝ) ^ 2) ≤ ∏ _x ∈ Finset.range r, (k : ℝ) ^ 2 := by
        apply Finset.prod_le_prod
        · intro x hx
          have hx' : x < r := Finset.mem_range.mp hx
          have : (x : ℝ) ≤ k := by exact_mod_cast (by omega : x ≤ k)
          nlinarith [sq_nonneg (x : ℝ)]
        · intro x _
          nlinarith [sq_nonneg (x : ℝ)]
    _ = ((k : ℝ) ^ 2) ^ r := by rw [Finset.prod_const, Finset.card_range]

lemma factorial_two_mul (r : ℕ) :
    ((2 * r).factorial : ℝ) = 2 ^ r * r.factorial * ∏ l ∈ Finset.range r, (2 * (l : ℝ) + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_mul, ih, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

/-! ### Interior bound on `[-1/2, 1/2]` from the Chebyshev differential equation -/

lemma deriv_interior (k : ℕ) (y : ℝ) (hy : |y| ≤ 1 / 2) :
    |(derivative^[1] (T ℝ (k : ℤ))).eval y| ≤ 2 * k := by
  rw [Function.iterate_one, T_derivative_eq_U, eval_mul]
  have hy1 : -1 ≤ y ∧ y ≤ 1 := by constructor <;> linarith [abs_le.mp hy]
  set θ := Real.arccos y with hθ
  have hcos : Real.cos θ = y := Real.cos_arccos hy1.1 hy1.2
  have hsin : 1 / 2 ≤ Real.sin θ := by
    rw [hθ, Real.sin_arccos]
    apply Real.le_sqrt_of_sq_le
    have : y ^ 2 ≤ 1 / 4 := by
      have := sq_abs y
      nlinarith [abs_nonneg y]
    linarith
  have hU := U_real_cos θ ((k : ℤ) - 1)
  rw [hcos] at hU
  have hUb : |(U ℝ ((k : ℤ) - 1)).eval y| ≤ 2 := by
    have h1 : |(U ℝ ((k : ℤ) - 1)).eval y| * Real.sin θ ≤ 1 := by
      have := Real.abs_sin_le_one (((((k : ℤ) - 1 : ℤ) : ℝ) + 1) * θ)
      rw [← hU, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.sin θ)] at this
      exact this
    nlinarith [abs_nonneg ((U ℝ ((k : ℤ) - 1)).eval y)]
  rw [abs_mul]
  simp only [eval_intCast, Int.cast_natCast, eval_natCast]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_of_nonneg hk0]
  nlinarith

lemma interior_bound (k : ℕ) :
    ∀ r, r + 1 ≤ k →
      (∀ y : ℝ, |y| ≤ 1 / 2 → |(derivative^[r] (T ℝ (k : ℤ))).eval y| ≤ (2 * k) ^ r) ∧
      (∀ y : ℝ, |y| ≤ 1 / 2 → |(derivative^[r + 1] (T ℝ (k : ℤ))).eval y| ≤ (2 * k) ^ (r + 1)) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · simp only [Function.iterate_zero, id, pow_zero]
      exact abs_eval_T_real_le_one _ (by linarith)
    · rw [zero_add, pow_one]
      exact deriv_interior k y hy
  | succ r ih =>
    intro hr
    obtain ⟨h0, h1⟩ := ih (by omega)
    refine ⟨h1, fun y hy => ?_⟩
    have hode := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (k : ℤ) r y
    set F0 := (derivative^[r] (T ℝ (k : ℤ))).eval y
    set F1 := (derivative^[r + 1] (T ℝ (k : ℤ))).eval y
    set F2 := (derivative^[r + 2] (T ℝ (k : ℤ))).eval y
    have hF0 := h0 y hy
    have hF1 := h1 y hy
    set M := (2 * (k : ℝ)) ^ r with hM
    have hMpos : 0 ≤ M := by positivity
    have hF1' : |F1| ≤ 2 * k * M := by rw [hM, ← pow_succ']; exact hF1
    have hy2 : y ^ 2 ≤ 1 / 4 := by
      have := sq_abs y
      nlinarith [abs_nonneg y]
    have hrk : (r : ℝ) + 2 ≤ k := by exact_mod_cast hr
    have hkr : (0 : ℝ) ≤ (k : ℝ) ^ 2 - (r : ℝ) ^ 2 := by
      have : (r : ℝ) ≤ k := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    -- bound the right-hand side of the differential equation
    have hrhs : |(2 * (r : ℝ) + 1) * y * F1 - ((k : ℝ) ^ 2 - (r : ℝ) ^ 2) * F0| ≤
        (2 * (r : ℝ) + 1) * (1 / 2) * (2 * k * M) + ((k : ℝ) ^ 2 - (r : ℝ) ^ 2) * M := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r + 1)]
        apply mul_le_mul (mul_le_mul_of_nonneg_left hy (by positivity)) hF1' (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_of_nonneg hkr]
        exact mul_le_mul_of_nonneg_left hF0 hkr
    push_cast at hode
    rw [← hode, abs_mul, abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ 1 - y ^ 2)] at hrhs
    -- conclude
    have hgoal : (2 * (r : ℝ) + 1) * (1 / 2) * (2 * k * M) + ((k : ℝ) ^ 2 - (r : ℝ) ^ 2) * M ≤
        3 / 4 * ((2 * (k : ℝ)) ^ (r + 1 + 1)) := by
      rw [show (2 * (k : ℝ)) ^ (r + 1 + 1) = (2 * k) ^ r * (2 * k) * (2 * k) by ring, ← hM]
      have hk1 : (1 : ℝ) ≤ k := by linarith
      have key : 0 ≤ ((k : ℝ) - r) ^ 2 + (k : ℝ) ^ 2 - k := by nlinarith
      nlinarith
    have h34 : 3 / 4 ≤ 1 - y ^ 2 := by linarith
    have hF2nn := abs_nonneg F2
    have hP := (show (0 : ℝ) ≤ (2 * (k : ℝ)) ^ (r + 1 + 1) by positivity)
    show |F2| ≤ (2 * (k : ℝ)) ^ (r + 1 + 1)
    nlinarith

end A1Aux

open A1Aux Polynomial Polynomial.Chebyshev OptimalSpectrum.Entangled in
/-- Lemma A.1 (Chebyshev derivative bounds). -/
theorem solution (L : ℝ) (hL : 0 < L) (k r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    supNormDeriv (phiPoly L k) r L / r.factorial ≤ (4 * (k : ℝ) ^ 2 / L) ^ r / (2 * r).factorial ∧
    supNormDeriv (psiPoly L k) r L / r.factorial ≤ (2 * (k : ℝ) / L) ^ r / r.factorial := by
  have hne : ((fun x => |(derivative^[r] (phiPoly L k)).eval x|) '' Set.Icc 0 L).Nonempty :=
    ⟨_, 0, ⟨le_rfl, hL.le⟩, rfl⟩
  have hne2 : ((fun x => |(derivative^[r] (psiPoly L k)).eval x|) '' Set.Icc 0 L).Nonempty :=
    ⟨_, 0, ⟨le_rfl, hL.le⟩, rfl⟩
  have hfpos : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hprodpos : 0 < ∏ l ∈ Finset.range r, (2 * (l : ℝ) + 1) := Finset.prod_pos (fun l _ => by positivity)
  constructor
  · have hsup : supNormDeriv (phiPoly L k) r L ≤
        (2 / L) ^ r * ((k : ℝ) ^ (2 * r) / ∏ l ∈ Finset.range r, (2 * (l : ℝ) + 1)) := by
      unfold supNormDeriv
      apply csSup_le hne
      rintro _ ⟨x, hx, rfl⟩
      simp only
      unfold phiPoly
      rw [eval_deriv_cheb k _ _ _ r hr1 x, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (L / 2)⁻¹),
        show (L / 2)⁻¹ = 2 / L by field_simp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hy : |2 / L * (x - L / 2)| ≤ 1 := by
        rw [abs_le]
        obtain ⟨hx0, hxL⟩ := hx
        constructor
        · rw [show 2 / L * (x - L / 2) = 2 * x / L - 1 by field_simp]
          have : 0 ≤ 2 * x / L := by positivity
          linarith
        · rw [show 2 / L * (x - L / 2) = 2 * x / L - 1 by field_simp]
          have : 2 * x / L ≤ 2 := by rw [div_le_iff₀ hL]; linarith
          linarith
      exact (abs_iterate_derivative_le_at_one k r _ hy).trans (deriv_at_one_le k r hrk)
    calc supNormDeriv (phiPoly L k) r L / r.factorial
        ≤ (2 / L) ^ r * ((k : ℝ) ^ (2 * r) / ∏ l ∈ Finset.range r, (2 * (l : ℝ) + 1)) / r.factorial :=
          div_le_div_of_nonneg_right hsup hfpos.le
      _ = (4 * (k : ℝ) ^ 2 / L) ^ r / (2 * r).factorial := by
          have h4 : (4 * (k : ℝ) ^ 2 / L) ^ r = 2 ^ r * ((2 / L) ^ r * (k : ℝ) ^ (2 * r)) := by
            rw [div_pow, mul_pow, ← pow_mul, show (4 : ℝ) ^ r = 2 ^ r * 2 ^ r by rw [← mul_pow]; norm_num,
              div_pow]
            ring
          rw [factorial_two_mul, h4]
          field_simp
  · have hsup : supNormDeriv (psiPoly L k) r L ≤ (2 * (k : ℝ) / L) ^ r := by
      unfold supNormDeriv
      apply csSup_le hne2
      rintro _ ⟨x, hx, rfl⟩
      simp only
      unfold psiPoly
      rw [eval_deriv_cheb k _ _ _ r hr1 x, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < L⁻¹)]
      have hy : |L⁻¹ * (x - L / 2)| ≤ 1 / 2 := by
        rw [abs_le]
        obtain ⟨hx0, hxL⟩ := hx
        constructor
        · rw [show L⁻¹ * (x - L / 2) = x / L - 1 / 2 by field_simp]
          have : 0 ≤ x / L := by positivity
          linarith
        · rw [show L⁻¹ * (x - L / 2) = x / L - 1 / 2 by field_simp]
          have : x / L ≤ 1 := by rw [div_le_iff₀ hL]; linarith
          linarith
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have hb := (interior_bound k r' hrk).2 _ hy
      calc L⁻¹ ^ (r' + 1) * |(derivative^[r' + 1] (T ℝ (k : ℤ))).eval (L⁻¹ * (x - L / 2))|
          ≤ L⁻¹ ^ (r' + 1) * (2 * k) ^ (r' + 1) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (2 * (k : ℝ) / L) ^ (r' + 1) := by rw [← mul_pow]; congr 1; field_simp
    exact div_le_div_of_nonneg_right hsup hfpos.le
