-- Prove2me | solution 1 for LCAntiConc.lemma_4_14
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T10:21:38.495724+00:00
-- url     : https://prove2.me/submissions/491811b5-c594-414d-9f74-f3cd4c1c52af

import Mathlib

section -- ChebOrthog


open MeasureTheory Polynomial Real Set
open scoped BigOperators
open Polynomial.Chebyshev

namespace LCoeff

noncomputable def semicircleWeight (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

private theorem uIcc_pm_one :
    Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1) 1 := Set.uIcc_of_le (by norm_num)

private theorem sqrt_sq_on_unit {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    semicircleWeight x ^ 2 = 1 - x ^ 2 := by
  apply Real.sq_sqrt
  have hab : |x| ≤ 1 := abs_le.mpr hx
  nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1 + |x| by positivity)]

theorem semicircle_as_cos (f : ℝ → ℝ) :
    (∫ x in (-1 : ℝ)..1, f x * semicircleWeight x) =
      ∫ θ in 0..Real.pi, f (Real.cos θ) * Real.sin θ ^ 2 := by
  calc
    _ = ∫ x in (-1 : ℝ)..1, (f x * (1 - x ^ 2)) * (Real.sqrt (1 - x ^ 2))⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_pm_one] at hx
      have hsq := sqrt_sq_on_unit hx
      change f x * semicircleWeight x = (f x * (1 - x ^ 2)) * (semicircleWeight x)⁻¹
      rw [← hsq]
      by_cases h : semicircleWeight x = 0
      · simp [h]
      · field_simp
    _ = ∫ x, f x * (1 - x ^ 2) ∂Polynomial.Chebyshev.measureT := by
      symm
      simpa only [Real.sqrt_inv] using integral_measureT (fun x => f x * (1 - x ^ 2))
    _ = ∫ θ in 0..Real.pi, f (Real.cos θ) * Real.sin θ ^ 2 := by
      rw [integral_measureT_eq_integral_cos]
      apply intervalIntegral.integral_congr
      intro θ _
      rw [← Real.sin_sq_add_cos_sq θ]
      ring

private theorem cos_int_moment (k : ℤ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ)) = if k = 0 then Real.pi else 0 := by
  have h : (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ)) =
       ∫ x, (Polynomial.Chebyshev.T ℝ k).eval x ∂Polynomial.Chebyshev.measureT := by
    rw [integral_measureT_eq_integral_cos]
    simp_rw [T_real_cos]
  rw [h]
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl]
    exact integral_eval_T_real_measureT_zero
  · simp [hk, integral_eval_T_real_measureT_of_ne_zero hk]

theorem U_semicircle_orthog (i j : ℕ) :
    (∫ x in (-1 : ℝ)..1,
        ((Polynomial.Chebyshev.U ℝ (i : ℤ)).eval x * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x) *
          semicircleWeight x) = if i = j then Real.pi / 2 else 0 := by
  rw [semicircle_as_cos]
  have product (θ : ℝ) :
      ((U ℝ (i : ℤ)).eval (Real.cos θ) * (U ℝ (j : ℤ)).eval (Real.cos θ)) * Real.sin θ ^ 2 =
        (Real.cos (((i : ℝ) - (j : ℝ)) * θ) -
          Real.cos (((i : ℝ) + (j : ℝ) + 2) * θ)) / 2 := by
    rw [pow_two, mul_mul_mul_comm, U_real_cos, U_real_cos]
    push_cast
    rw [show ((i : ℝ) - (j : ℝ)) * θ = ((i : ℝ) + 1) * θ - ((j : ℝ) + 1) * θ by ring,
        show ((i : ℝ) + (j : ℝ) + 2) * θ = ((i : ℝ) + 1) * θ + ((j : ℝ) + 1) * θ by ring,
        Real.cos_sub, Real.cos_add]
    ring
  simp_rw [product]
  have h₁ := cos_int_moment ((i : ℤ) - (j : ℤ))
  have h₂ := cos_int_moment ((i : ℤ) + (j : ℤ) + 2)
  push_cast at h₁ h₂
  have hc₁ : Continuous (fun θ : ℝ => Real.cos (((i : ℝ) - (j : ℝ)) * θ)) := by fun_prop
  have hc₂ : Continuous (fun θ : ℝ => Real.cos (((i : ℝ) + (j : ℝ) + 2) * θ)) := by fun_prop
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _), h₁, h₂]
  have hs : (i : ℤ) + (j : ℤ) + 2 ≠ 0 := by omega
  rw [if_neg hs]
  by_cases hij : i = j
  · simp [hij]
  · have hd : (i : ℤ) - (j : ℤ) ≠ 0 := by omega
    simp [hij, hd]

theorem abs_U_mul_semicircle_le_one (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x * semicircleWeight x| ≤ 1 := by
  let θ := Real.arccos x
  have hxθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hθ : Real.sin θ = semicircleWeight x := by
    rw [Real.sin_eq_sqrt_one_sub_cos_sq (Real.arccos_nonneg _) (Real.arccos_le_pi _), hxθ]
    rfl
  rw [← hθ, ← hxθ, U_real_cos]
  exact Real.abs_sin_le_one _

#print axioms U_semicircle_orthog
#print axioms abs_U_mul_semicircle_le_one
end LCoeff

end

section -- ChebIntegral


open MeasureTheory Real Polynomial Set
open Polynomial.Chebyshev
open scoped BigOperators

namespace LCoeff

theorem U_coeff_le_of_unit_mass (q : Polynomial ℝ) (m : ℕ) (c : ℕ → ℝ)
    (hexp : q = ∑ i ∈ Finset.range (m + 1), Polynomial.C (c i) * U ℝ (i : ℤ))
    (hq : ∀ x, 0 ≤ q.eval x)
    (hmass : (∫ x in (-1 : ℝ)..1, q.eval x) ≤ Real.exp 1)
    (j : ℕ) (hj : j ≤ m) : |c j| ≤ Real.exp 1 := by
  let a (i : ℕ) (x : ℝ) : ℝ := (U ℝ (i : ℤ)).eval x
  let f (x : ℝ) := q.eval x * a j x * semicircleWeight x
  have wcont : Continuous semicircleWeight := by unfold semicircleWeight; fun_prop
  have ac (i : ℕ) : Continuous (a i) := (U ℝ (i : ℤ)).continuous
  have fc : Continuous f := (q.continuous.mul (ac j)).mul wcont

  let part (i : ℕ) (x : ℝ) := c i * ((a i x * a j x) * semicircleWeight x)
  have partInt (i : ℕ) : IntervalIntegrable (part i) volume (-1) 1 :=
    (continuous_const.mul (((ac i).mul (ac j)).mul wcont)).intervalIntegrable _ _
  have point (x : ℝ) : f x = ∑ i ∈ Finset.range (m + 1), part i x := by
    unfold f
    rw [hexp, Polynomial.eval_finsetSum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [eval_mul, eval_C, part]
    ring
  have fint : (∫ x in (-1 : ℝ)..1, f x) = c j * (Real.pi / 2) := by
    simp_rw [point]
    rw [intervalIntegral.integral_finsetSum (f := part) (fun i _ => partInt i)]
    simp only [part]
    simp_rw [intervalIntegral.integral_const_mul]
    have orth (i : ℕ) :
        (∫ x in (-1 : ℝ)..1, a i x * a j x * semicircleWeight x) =
          if i = j then Real.pi / 2 else 0 := U_semicircle_orthog i j
    simp_rw [orth]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [h]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  have hnorm : |∫ x in (-1 : ℝ)..1, f x| ≤ ∫ x in (-1 : ℝ)..1, q.eval x := by
    apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    apply intervalIntegral.integral_mono_on (by norm_num)
      (fc.abs.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)
    intro x hx
    rw [show f x = q.eval x * (a j x * semicircleWeight x) by unfold f; ring,
      abs_mul, abs_of_nonneg (hq x)]
    exact mul_le_of_le_one_right (hq x) (abs_U_mul_semicircle_le_one j hx)
  have hh : 0 ≤ Real.pi / 2 := by positivity
  have h1 : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  calc
    _ ≤ |c j| * (Real.pi / 2) := le_mul_of_one_le_right (abs_nonneg _) h1
    _ = |c j * (Real.pi / 2)| := by rw [abs_mul, abs_of_nonneg hh]
    _ = |∫ x in (-1 : ℝ)..1, f x| := by rw [fint]
    _ ≤ _ := hnorm.trans hmass

#print axioms U_coeff_le_of_unit_mass
end LCoeff

end

section -- ChebCoeff


open scoped BigOperators
open Polynomial

namespace LCoeff

/-- The degree-(m) Chebyshev polynomials of the second kind span every
polynomial of degree at most (m). -/
theorem exists_U_expansion (q : Polynomial ℝ) (m : ℕ) (hm : q.natDegree ≤ m) :
    ∃ c : ℕ → ℝ, q = ∑ j ∈ Finset.range (m+1), C (c j) * Chebyshev.U ℝ (j : ℤ) := by
  let S : Polynomial.Sequence ℝ := ⟨fun j => Chebyshev.U ℝ (j : ℤ),
    Chebyshev.degree_U_natCast ℝ⟩
  have hunit (j : ℕ) : IsUnit (S j).leadingCoeff := by
    change IsUnit (Chebyshev.U ℝ (j : ℤ)).leadingCoeff
    rw [Chebyshev.leadingCoeff_U_natCast]
    exact isUnit_iff_ne_zero.mpr (by positivity)
  have hrange : (↑(Finset.range (m+1)) : Set ℕ) = Set.Iic m := by
    ext j
    simp
  have hmem : q ∈ Submodule.span ℝ (S '' (↑(Finset.range (m+1)) : Set ℕ)) := by
    rw [hrange, S.span_degreeLE (fun j _ => hunit j), Polynomial.mem_degreeLE]
    exact q.degree_le_natDegree.trans (Nat.cast_le.mpr hm)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hmem
  exact ⟨c, by simpa only [S, smul_eq_C_mul] using hc.symm⟩

private def coeffMass (m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ k ∈ Finset.range m, |p.coeff k|

private theorem coeffMass_C_le (m : ℕ) (a : ℝ) : coeffMass m (C a) ≤ |a| := by
  cases m with
  | zero => simp [coeffMass]
  | succ n => simp [coeffMass, Finset.sum_range_succ', coeff_C]

private theorem coeffMass_C_mul (m : ℕ) (a : ℝ) (p : ℝ[X]) :
    coeffMass m (C a * p) = |a| * coeffMass m p := by
  simp only [coeffMass, coeff_C_mul, abs_mul, Finset.mul_sum]

private theorem coeffMass_X_mul_le (m : ℕ) (p : ℝ[X]) :
    coeffMass m (X * p) ≤ coeffMass m p := by
  cases m with
  | zero => simp [coeffMass]
  | succ n =>
    calc
      coeffMass (n+1) (X * p) = coeffMass n p := by
        simp [coeffMass, Finset.sum_range_succ', coeff_X_mul]
      _ ≤ coeffMass (n+1) p := by
        unfold coeffMass
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_succ n)) (fun j _ _ => abs_nonneg _)

private theorem coeffMass_sub_le (m : ℕ) (p q : ℝ[X]) :
    coeffMass m (p - q) ≤ coeffMass m p + coeffMass m q := by
  unfold coeffMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [coeff_sub]
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (p.coeff j) (-q.coeff j)

private theorem coeffMass_U_le (m n : ℕ) : coeffMass m (Chebyshev.U ℝ (n : ℤ)) ≤ 3 ^ n := by
  have htwo : (2 : ℝ[X]) = C (2 : ℝ) := (Polynomial.C_ofNat (R := ℝ) 2).symm
  induction n using Nat.twoStepInduction with
  | zero =>
    simpa using coeffMass_C_le m (1 : ℝ)
  | one =>
    rw [Nat.cast_one, Chebyshev.U_one, htwo, coeffMass_C_mul]
    have hx := coeffMass_X_mul_le m (1 : ℝ[X])
    rw [mul_one] at hx
    have h1 : coeffMass m (1 : ℝ[X]) ≤ 1 := by simpa using coeffMass_C_le m (1 : ℝ)
    norm_num
    linarith
  | more n ih0 ih1 =>
    push_cast
    rw [Chebyshev.U_add_two, mul_assoc, htwo]
    calc
      _ ≤ coeffMass m (C 2 * (X * Chebyshev.U ℝ ((n : ℤ) + 1))) +
            coeffMass m (Chebyshev.U ℝ (n : ℤ)) := coeffMass_sub_le _ _ _
      _ ≤ 2 * 3 ^ (n+1) + 3 ^ n := by
        rw [coeffMass_C_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        exact add_le_add (mul_le_mul_of_nonneg_left ((coeffMass_X_mul_le _ _).trans
          (by simpa only [Nat.cast_add, Nat.cast_one] using ih1)) (by norm_num)) ih0
      _ ≤ 3 ^ (n+2) := by
        rw [pow_succ (3 : ℝ) (n+1), pow_succ (3 : ℝ) n]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n]

theorem coeff_sum_U_le (m : ℕ) (c : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m+1),
      |(∑ j ∈ Finset.range (m+1), C (c j) * Chebyshev.U ℝ (j : ℤ)).coeff k|) ≤
    ∑ j ∈ Finset.range (m+1), |c j| * (3 : ℝ)^j := by
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1),
          ∑ j ∈ Finset.range (m+1), |(C (c j) * Chebyshev.U ℝ (j : ℤ)).coeff k| := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [finsetSum_coeff]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (m+1), |c j| * coeffMass (m+1) (Chebyshev.U ℝ (j : ℤ)) := by
      rw [Finset.sum_comm]
      simp only [coeffMass, coeff_C_mul, abs_mul, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (coeffMass_U_le (m+1) j) (abs_nonneg _)

theorem coeff_sum_le_of_expansion (q : ℝ[X]) (m : ℕ) (c : ℕ → ℝ)
    (he : q = ∑ j ∈ Finset.range (m+1), C (c j) * Chebyshev.U ℝ (j : ℤ))
    (hc : ∀ j ≤ m, |c j| ≤ Real.exp 1) :
    ∑ k ∈ Finset.range (m+1), |q.coeff k| ≤
      Real.exp 1 * ((m : ℝ) + 1)^2 * 4^m := by
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), |c j| * (3 : ℝ)^j := by
      rw [he]
      exact coeff_sum_U_le m c
    _ ≤ ∑ _j ∈ Finset.range (m+1), Real.exp 1 * (4 : ℝ)^m := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hpow : (3 : ℝ)^j ≤ (4 : ℝ)^m :=
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) j).trans
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hjm)
      exact mul_le_mul (hc j hjm) hpow (by positivity) (Real.exp_nonneg _)
    _ = Real.exp 1 * ((m : ℝ) + 1) * 4^m := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := by
      gcongr
      nlinarith [sq_nonneg (m : ℝ)]

#print axioms coeff_sum_le_of_expansion

theorem coarse_coeff_bound (m : ℕ) (hm : 2 ≤ m) :
    Real.exp 1 * ((m : ℝ)+1)^2 * 4^m ≤ (m : ℝ)^((5 : ℝ)*m) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (m : ℝ) + 1 ≤ (m : ℝ)^2 := by
    nlinarith [sq_nonneg ((m : ℝ)-2)]
  have h4 : (4 : ℝ) ≤ (m : ℝ)^2 := by
    nlinarith [sq_nonneg ((m : ℝ)-2)]
  have he : Real.exp 1 ≤ (m : ℝ)^2 :=
    Real.exp_one_lt_three.le.trans ((by norm_num : (3 : ℝ) ≤ 4).trans h4)
  calc
    _ ≤ (m : ℝ)^2 * ((m : ℝ)^2)^2 * ((m : ℝ)^2)^m :=
      mul_le_mul (mul_le_mul he (pow_le_pow_left₀ (by positivity) hsq 2)
        (by positivity) (by positivity)) (pow_le_pow_left₀ (by norm_num) h4 m)
        (by positivity) (by positivity)
    _ = (m : ℝ)^(2*m+6) := by
      simp only [← pow_mul, ← pow_add]
      congr 1 <;> omega
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      linarith

#print axioms coarse_coeff_bound

#print axioms exists_U_expansion
#print axioms coeff_sum_U_le

end LCoeff

end

section -- ChebWeight


open MeasureTheory Polynomial Real Set

namespace LCoeff

private theorem integrable_abs_power_weight (n p : ℕ) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-a * |x| ^ p)) := by
  have hnR : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow hnR hpR ha
  have hright : IntegrableOn (fun x : ℝ => |x| ^ n * Real.exp (-a * |x| ^ p)) (Set.Ioi 0) := by
    apply hbase.congr_fun _ measurableSet_Ioi
    intro x hx
    simp [Real.rpow_natCast, abs_of_pos (Set.mem_Ioi.mp hx)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hright⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Iio, neg_zero] using hright

theorem integrable_poly_ABSpower_weight (q : Polynomial ℝ) (p : ℕ) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => q.eval x * Real.exp (-a * |x| ^ p)) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
      have h := hq.add hr
      change Integrable (fun x : ℝ => q.eval x * Real.exp (-a * |x| ^ p) +
                                     r.eval x * Real.exp (-a * |x| ^ p)) at h
      simpa only [eval_add, add_mul] using h
  | monomial n c =>
      have h := (integrable_abs_power_weight n p hp ha).const_mul |c|
      have hcont : Continuous fun x : ℝ => (monomial n c).eval x * Real.exp (-a * |x| ^ p) := by fun_prop
      refine h.mono' hcont.aestronglyMeasurable ?_
      filter_upwards with x
      simp [Real.norm_eq_abs, eval_monomial, abs_of_nonneg (Real.exp_nonneg _), mul_assoc]

theorem unit_interval_mass_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (w : ℝ → ℝ)
    (hw : (w = fun t => Real.exp (-a * |t|)) ∨ (w = fun t => Real.exp (-a * t ^ 2)))
    (q : Polynomial ℝ) (hq : ∀ t, 0 ≤ q.eval t) (hmass : (∫ t, q.eval t * w t) ≤ 1) :
    (∫ t in (-1 : ℝ)..1, q.eval t) ≤ Real.exp 1 := by
  have hwint : Integrable (fun t => q.eval t * w t) := by
    rcases hw with rfl | rfl
    · simpa only [pow_one] using integrable_poly_ABSpower_weight q 1 (by omega) ha
    · simpa only [sq_abs] using integrable_poly_ABSpower_weight q 2 (by omega) ha
  have hwpos (t : ℝ) : 0 ≤ w t := by
    rcases hw with rfl | rfl <;> exact Real.exp_nonneg _
  have hlow (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : Real.exp (-1) ≤ w t := by
    have hab : |t| ≤ 1 := abs_le.mpr ht
    have hsq : t ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1 + |t| by positivity)]
    rcases hw with rfl | rfl
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (abs_nonneg t)]
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg t)]
  have hconst : IntervalIntegrable (fun t : ℝ => Real.exp (-1) * q.eval t) volume (-1) 1 :=
    (continuous_const.mul q.continuous).intervalIntegrable _ _
  have hle : (∫ t in (-1 : ℝ)..1, Real.exp (-1) * q.eval t) ≤
      ∫ t in (-1 : ℝ)..1, q.eval t * w t :=
    intervalIntegral.integral_mono_on (by norm_num) hconst hwint.intervalIntegrable
      (fun t ht => by
        rw [mul_comm (Real.exp (-1))]
        exact mul_le_mul_of_nonneg_left (hlow t ht) (hq t))
  have htotal : (∫ t in (-1 : ℝ)..1, q.eval t * w t) ≤ ∫ t, q.eval t * w t := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_le_integral hwint (Filter.Eventually.of_forall
      (fun t => mul_nonneg (hq t) (hwpos t)))
  have hscaled := hle.trans (htotal.trans hmass)
  rw [intervalIntegral.integral_const_mul] at hscaled
  calc
    _ = Real.exp 1 * (Real.exp (-1) * ∫ t in (-1 : ℝ)..1, q.eval t) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ Real.exp 1 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hscaled (Real.exp_nonneg 1)

#print axioms unit_interval_mass_le
end LCoeff

end

section -- CoeffBound


open MeasureTheory Polynomial
open scoped BigOperators

namespace LCoeff

theorem coefficient_bound_of_weight (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (w : ℝ → ℝ)
    (hw : (w = fun t => Real.exp (-a * |t|)) ∨ (w = fun t => Real.exp (-a * t ^ 2)))
    (q : Polynomial ℝ) (hq : ∀ t, 0 ≤ q.eval t) (hmass : (∫ t, q.eval t * w t) ≤ 1) :
    ∑ k ∈ Finset.range (q.natDegree + 1), |q.coeff k| ≤
      Real.exp 1 * ((q.natDegree : ℝ) + 1) ^ 2 * 4 ^ q.natDegree := by
  obtain ⟨c, h⟩ := exists_U_expansion q q.natDegree le_rfl
  have hmass' := unit_interval_mass_le ha ha1 w hw q hq hmass
  exact coeff_sum_le_of_expansion q q.natDegree c h
    (fun j hj => U_coeff_le_of_unit_mass q q.natDegree c h hq hmass' j hj)

theorem lemma_4_14_complete :
    (∀ a : ℝ, 0 < a → a ≤ 1 → ∀ w : ℝ → ℝ,
      (w = fun t => Real.exp (-a * |t|)) ∨ (w = fun t => Real.exp (-a * t ^ 2)) →
      ∀ q : Polynomial ℝ, (∀ t, 0 ≤ q.eval t) → ∫ t, q.eval t * w t ≤ 1 →
        ∑ k ∈ Finset.range (q.natDegree + 1), |q.coeff k| ≤
          Real.exp 1 * ((q.natDegree : ℝ) + 1) ^ 2 * 4 ^ q.natDegree) ∧
    ∃ C : ℝ, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ w : ℝ → ℝ,
      (w = fun t => Real.exp (-a * |t|)) ∨ (w = fun t => Real.exp (-a * t ^ 2)) →
      ∀ q : Polynomial ℝ, (∀ t, 0 ≤ q.eval t) → ∫ t, q.eval t * w t ≤ 1 → 2 ≤ q.natDegree →
        ∑ k ∈ Finset.range (q.natDegree + 1), |q.coeff k| ≤
          (q.natDegree : ℝ) ^ (C * q.natDegree) := by
  refine ⟨coefficient_bound_of_weight, 5, ?_⟩
  intro a ha ha1 w hw q hq hm hdeg
  exact (coefficient_bound_of_weight a ha ha1 w hw q hq hm).trans (coarse_coeff_bound q.natDegree hdeg)

#print axioms lemma_4_14_complete
end LCoeff

end

theorem solution : type_of% @LCoeff.lemma_4_14_complete := @LCoeff.lemma_4_14_complete
