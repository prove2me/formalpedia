-- Prove2me | solution 1 for FractionalTorusHeatTrace.gevrey_remainder_and_optimal_truncation
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T14:30:53.073559+00:00
-- url     : https://prove2.me/submissions/e3dae0e4-669b-433d-b12c-5157435b3bd1

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_c7.hex_0c.Thm_FractionalTorusHeatTrace_stableSubordinator_density_gevrey_truncation
import Theorems.hex_92.hex_cc.Thm_FractionalTorusHeatTrace_stableSubordinator_fourier_density_and_ray_rotation
import Theorems.hex_6b.hex_58.Thm_FractionalTorusHeatTrace_epsteinZeta_summable_and_bound
import Theorems.hex_1a.hex_a8.Thm_FractionalTorusHeatTrace_exists_unique_stableSubordinatorMeasure
import Theorems.hex_de.hex_b3.Thm_FractionalTorusHeatTrace_fractionalHeatTrace_subordination
import Theorems.hex_bd.hex_bd.Thm_FractionalTorusHeatTrace_scale_split_dual_trace_identity
import Theorems.hex_45.hex_60.Thm_FractionalTorusHeatTrace_classicalThetaTrace_poisson_identity
import Theorems.hex_f5.hex_1c.Thm_FractionalTorusHeatTrace_shortestNonzeroLength_pos_and_le
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace FractionalTorusHeatTrace

/-- Any full-rank `ℤ`-lattice in `ℝ^d` is countable. -/
private lemma countable_of_isZLattice_8C {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L] : Countable L := by
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  exact (Module.Free.chooseBasis ℤ L).equivFun.toEquiv.countable_iff.mpr inferInstance

/-- Elementary upper bound `k! ≤ k^k` for all `k : ℕ`. -/
private lemma factorial_le_pow_8C (k : ℕ) : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
  have hnat : k.factorial ≤ k ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (k + 1)
        (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k))
  exact_mod_cast hnat

/-- Elementary lower bound `k^k ≤ e^k * k!` for all `k : ℕ`. -/
private lemma pow_le_exp_pow_mul_factorial_8C (k : ℕ) :
    (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsum := Real.sum_le_exp_of_nonneg hk0 (k + 1)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    refine le_trans ?_ hsum
    exact Finset.single_le_sum
      (f := fun i : ℕ => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hk0 i) (Nat.cast_nonneg i.factorial))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hterm
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rwa [hexp] at h1

/-- Integrability of `x ↦ exp (-x) * x^(s - 1)` on `(0, ∞)` for `s > 0`. -/
private lemma integrableOn_gamma_integrand_8C (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) volume :=
    ((Real.continuous_exp.measurable.comp measurable_neg).mul
      (measurable_id.pow_const (s - 1))).aestronglyMeasurable
  have hint_Ioc : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (s - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.rpow_nonneg hx0.le (s - 1)]
  have hint_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 1) volume := by
    obtain ⟨N, hN⟩ := exists_nat_ge (s + 1)
    have hdom : IntegrableOn (fun x : ℝ => (N.factorial : ℝ) * x ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        (N.factorial : ℝ)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx1 : 1 ≤ x := le_of_lt hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))]
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg i.factorial))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact hterm.trans hsum
    have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
      rw [Real.exp_neg]
      have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
        div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    calc
      Real.exp (-x) * x ^ (s - 1)
          ≤ ((N.factorial : ℝ) / x ^ N) * x ^ (s - 1) :=
            mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hx0.le (s - 1))
      _ = (N.factorial : ℝ) * (x ^ (s - 1) / x ^ (N : ℝ)) := by
            rw [Real.rpow_natCast]; ring
      _ = (N.factorial : ℝ) * x ^ (s - 1 - (N : ℝ)) := by
            rw [← Real.rpow_sub hx0]
      _ ≤ (N.factorial : ℝ) * x ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
              (Nat.cast_nonneg N.factorial)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact hint_Ioc.union hint_Ioi

private lemma lintegral_gamma_integrand_8C (s : ℝ) (hs : 0 < s) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * x ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s) := by
  rw [Real.Gamma_eq_integral hs]
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_gamma_integrand_8C s hs)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      have hx0 : 0 < x := hx
      exact mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))).symm

/-- Elementary Gamma upper bound without Stirling: `Γ(s) ≤ 2 * s^s` for all `s ≥ 1`. -/
private lemma gamma_le_two_mul_rpow_self_8C (s : ℝ) (hs : 1 ≤ s) :
    Real.Gamma s ≤ 2 * s ^ s := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  let n : ℕ := Nat.floor s
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hs)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn_le : (n : ℝ) ≤ s := Nat.floor_le hs0.le
  have hs_lt : s < (n : ℝ) + 1 := Nat.lt_floor_add_one s
  have hΓ_le : Real.Gamma s ≤ Real.Gamma (n : ℝ) + Real.Gamma ((n : ℝ) + 1) := by
    rw [Real.Gamma_eq_integral hs0, Real.Gamma_eq_integral hn_pos,
      Real.Gamma_eq_integral hn1_pos,
      ← integral_add (integrableOn_gamma_integrand_8C (n : ℝ) hn_pos)
        (integrableOn_gamma_integrand_8C ((n : ℝ) + 1) hn1_pos)]
    refine integral_mono_ae (integrableOn_gamma_integrand_8C s hs0)
      ((integrableOn_gamma_integrand_8C (n : ℝ) hn_pos).add
        (integrableOn_gamma_integrand_8C ((n : ℝ) + 1) hn1_pos))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have hu0 : 0 < u := hu
    have h1 : ((n : ℝ) + 1) - 1 = (n : ℝ) := by ring
    rw [h1]
    by_cases hu1 : u ≤ 1
    · have hpow : u ^ (s - 1) ≤ u ^ ((n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
      have hnonneg : 0 ≤ Real.exp (-u) * u ^ (n : ℝ) :=
        mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu0.le (n : ℝ))
      nlinarith [Real.exp_pos (-u)]
    · push Not at hu1
      have hpow : u ^ (s - 1) ≤ u ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
      have hnonneg : 0 ≤ Real.exp (-u) * u ^ ((n : ℝ) - 1) :=
        mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu0.le ((n : ℝ) - 1))
      nlinarith [Real.exp_pos (-u)]
  have hn_sub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have hnat : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
    exact_mod_cast hnat
  have hΓn : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    rw [← hn_sub, Real.Gamma_nat_eq_factorial]
  have hΓn1 : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hfac_sub : ((n - 1).factorial : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le n 1)
  have hpow_le : (n : ℝ) ^ n ≤ s ^ s := by
    rw [← Real.rpow_natCast (n : ℝ) n]
    exact le_trans (Real.rpow_le_rpow hn_pos.le hn_le hn_pos.le)
      (Real.rpow_le_rpow_of_exponent_le hs hn_le)
  calc
    Real.Gamma s
        ≤ Real.Gamma (n : ℝ) + Real.Gamma ((n : ℝ) + 1) := hΓ_le
    _ = ((n - 1).factorial : ℝ) + (n.factorial : ℝ) := by rw [hΓn, hΓn1]
    _ ≤ 2 * (n.factorial : ℝ) := by linarith
    _ ≤ 2 * (n : ℝ) ^ n := mul_le_mul_of_nonneg_left (factorial_le_pow_8C n) zero_le_two
    _ ≤ 2 * s ^ s := mul_le_mul_of_nonneg_left hpow_le zero_le_two

/-- Exact 1D spatial-$u$ `lintegral` for each lattice vector norm `r > 0` and order `k ≥ 1`. -/
private lemma lintegral_spatial_power_term_8C
    (d : ℕ) (hd : 1 ≤ d) (α t r : ℝ) (hα : 0 < α) (ht : 0 < t) (hr : 0 < r)
    (k : ℕ) (hk : 1 ≤ k) :
    ∫⁻ u in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
        Real.exp (-r ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u))) *
        u ^ (-(1 + (k : ℝ) * (α / 2)))) =
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
        Real.Gamma (((d : ℝ) + (k : ℝ) * α) / 2) *
        r ^ (-((d : ℝ) + (k : ℝ) * α)) * t ^ k) := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
  let σ : ℝ := α / 2
  have hσ_pos : 0 < σ := half_pos hα
  have htpow : 0 < t ^ ((2 : ℝ) / α) := Real.rpow_pos_of_pos ht ((2 : ℝ) / α)
  let A : ℝ := r ^ 2 / (4 * t ^ ((2 : ℝ) / α))
  have hA : 0 < A := by dsimp [A]; positivity
  have himg : (fun v : ℝ => A / v) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv0 : 0 < v := hv
      exact div_pos hA hv0
    · intro hu
      have hu0 : 0 < u := hu
      exact ⟨A / u, div_pos hA hu0, div_div_cancel₀ hA.ne'⟩
  have hf' : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => A / x) (-(A / v ^ 2)) (Set.Ioi 0) v := by
    intro v hv
    have hv0 : 0 < v := hv
    have h1 : HasDerivAt (fun x : ℝ => A * x⁻¹) (A * (-(v ^ 2)⁻¹)) v :=
      (hasDerivAt_inv hv0.ne').const_mul A
    have h2 : HasDerivWithinAt (fun x : ℝ => A * x⁻¹) (-(A / v ^ 2)) (Set.Ioi 0) v :=
      h1.hasDerivWithinAt.congr_deriv (by rw [div_eq_mul_inv]; ring)
    simpa only [div_eq_mul_inv] using h2
  have hinj : Set.InjOn (fun v : ℝ => A / v) (Set.Ioi (0 : ℝ)) := by
    intro v₁ hv₁ v₂ hv₂ h
    have hv₁0 : 0 < v₁ := hv₁
    have hv₂0 : 0 < v₂ := hv₂
    have h1 : A * v₂ = A * v₁ := by
      have hmul := congrArg (fun z : ℝ => z * v₁ * v₂) h
      dsimp at hmul
      have hne1 : v₁ ≠ 0 := hv₁0.ne'
      have hne2 : v₂ ≠ 0 := hv₂0.ne'
      field_simp at hmul
      rw [hmul]
    exact (mul_left_cancel₀ hA.ne' h1).symm
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun u : ℝ => ENNReal.ofReal ((4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
      Real.exp (-r ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u))) *
      u ^ (-(1 + (k : ℝ) * σ))))
  rw [himg] at hjac
  rw [hjac]
  let C : ℝ := (2 : ℝ) ^ ((k : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
    r ^ (-((d : ℝ) + (k : ℝ) * α)) * t ^ k
  have hC0 : 0 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ (2 : ℝ) ^ ((k : ℝ) * α) := Real.rpow_nonneg zero_le_two ((k : ℝ) * α)
    have h2 : 0 ≤ Real.pi ^ (-(d : ℝ) / 2) := Real.rpow_nonneg Real.pi_pos.le (-(d : ℝ) / 2)
    have h3 : 0 ≤ r ^ (-((d : ℝ) + (k : ℝ) * α)) := Real.rpow_nonneg hr.le (-((d : ℝ) + (k : ℝ) * α))
    have h4 : 0 ≤ t ^ k := pow_nonneg ht.le k
    positivity
  have hsimpl : ∀ v ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal |-(A / v ^ 2)| *
        ENNReal.ofReal ((4 * Real.pi * t ^ ((2 : ℝ) / α) * (A / v)) ^ (-(d : ℝ) / 2) *
          Real.exp (-r ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * (A / v)))) *
          (A / v) ^ (-(1 + (k : ℝ) * σ))) =
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-v) * v ^ (((d : ℝ) + (k : ℝ) * α) / 2 - 1)) := by
    intro v hv
    have hv0 : 0 < v := hv
    rw [abs_neg, abs_of_pos (div_pos hA (pow_pos hv0 2)),
      ← ENNReal.ofReal_mul (div_pos hA (pow_pos hv0 2)).le,
      ← ENNReal.ofReal_mul hC0]
    congr 1
    have hexp_eq : -r ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * (A / v))) = -v := by
      dsimp [A]
      have hne1 : t ^ ((2 : ℝ) / α) ≠ 0 := htpow.ne'
      have hne2 : v ≠ 0 := hv0.ne'
      have hne3 : r ≠ 0 := hr.ne'
      field_simp
    have h4πA : 4 * Real.pi * t ^ ((2 : ℝ) / α) * (A / v) = Real.pi * r ^ 2 / v := by
      dsimp [A]
      have hne1 : t ^ ((2 : ℝ) / α) ≠ 0 := htpow.ne'
      have hne2 : v ≠ 0 := hv0.ne'
      field_simp
    rw [hexp_eq, h4πA]
    have h1 : (Real.pi * r ^ 2 / v) ^ (-(d : ℝ) / 2) =
        Real.pi ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) * v ^ ((d : ℝ) / 2) := by
      rw [Real.div_rpow (mul_nonneg Real.pi_pos.le (sq_nonneg r)) hv0.le,
        Real.mul_rpow Real.pi_pos.le (sq_nonneg r),
        ← Real.rpow_two r, ← Real.rpow_mul hr.le,
        show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
        div_eq_mul_inv, ← Real.rpow_neg hv0.le,
        show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring]
    have h2 : (A / v ^ 2) * (A / v) ^ (-(1 + (k : ℝ) * σ)) =
        A ^ (-((k : ℝ) * σ)) * v ^ ((k : ℝ) * σ - 1) := by
      rw [Real.div_rpow hA.le hv0.le, div_eq_mul_inv (A ^ (-(1 + (k : ℝ) * σ))),
        ← Real.rpow_neg hv0.le, neg_neg]
      have hA_pow : A * A ^ (-(1 + (k : ℝ) * σ)) = A ^ (-((k : ℝ) * σ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one A]
        rw [← Real.rpow_add hA]; congr 1; ring
      have hv_pow : (v ^ 2)⁻¹ * v ^ (1 + (k : ℝ) * σ) = v ^ ((k : ℝ) * σ - 1) := by
        rw [show (v ^ 2)⁻¹ = v ^ (-2 : ℝ) by rw [Real.rpow_neg hv0.le, Real.rpow_two],
          ← Real.rpow_add hv0]
        congr 1; ring
      calc
        A / v ^ 2 * (A ^ (-(1 + (k : ℝ) * σ)) * v ^ (1 + (k : ℝ) * σ))
            = (A * A ^ (-(1 + (k : ℝ) * σ))) * ((v ^ 2)⁻¹ * v ^ (1 + (k : ℝ) * σ)) := by ring
        _ = A ^ (-((k : ℝ) * σ)) * v ^ ((k : ℝ) * σ - 1) := by rw [hA_pow, hv_pow]
    have hA_val : A ^ (-((k : ℝ) * σ)) = (2 : ℝ) ^ ((k : ℝ) * α) * r ^ (-((k : ℝ) * α)) * t ^ k := by
      dsimp [A]
      have h4t : 0 ≤ 4 * t ^ ((2 : ℝ) / α) := mul_nonneg (by norm_num) htpow.le
      rw [Real.div_rpow (sq_nonneg r) h4t,
        div_eq_mul_inv ((r ^ 2) ^ (-((k : ℝ) * σ))),
        ← Real.rpow_neg h4t, neg_neg,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) htpow.le,
        ← Real.rpow_two r, ← Real.rpow_mul hr.le,
        show (2 : ℝ) * (-((k : ℝ) * σ)) = -((k : ℝ) * α) by dsimp [σ]; ring,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two,
        show (2 : ℝ) * ((k : ℝ) * σ) = (k : ℝ) * α by dsimp [σ]; ring,
        ← Real.rpow_mul ht.le,
        show (2 : ℝ) / α * ((k : ℝ) * σ) = (k : ℝ) by
          dsimp [σ]; have hαne : α ≠ 0 := hα.ne'; field_simp,
        Real.rpow_natCast]
      ring
    have hr_comb : r ^ (-(d : ℝ)) * r ^ (-((k : ℝ) * α)) = r ^ (-((d : ℝ) + (k : ℝ) * α)) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    have hv_comb : v ^ ((d : ℝ) / 2) * v ^ ((k : ℝ) * σ - 1) =
        v ^ (((d : ℝ) + (k : ℝ) * α) / 2 - 1) := by
      rw [← Real.rpow_add hv0]; congr 1; dsimp [σ]; ring
    rw [h1]
    calc
      A / v ^ 2 * (Real.pi ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) * v ^ ((d : ℝ) / 2) *
          Real.exp (-v) * (A / v) ^ (-(1 + (k : ℝ) * σ)))
          = Real.pi ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) * v ^ ((d : ℝ) / 2) *
              (A / v ^ 2 * (A / v) ^ (-(1 + (k : ℝ) * σ))) * Real.exp (-v) := by ring
      _ = Real.pi ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) * A ^ (-((k : ℝ) * σ)) *
            (Real.exp (-v) * (v ^ ((d : ℝ) / 2) * v ^ ((k : ℝ) * σ - 1))) := by rw [h2]; ring
      _ = ((2 : ℝ) ^ ((k : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
            (r ^ (-(d : ℝ)) * r ^ (-((k : ℝ) * α))) * t ^ k) *
          (Real.exp (-v) * v ^ (((d : ℝ) + (k : ℝ) * α) / 2 - 1)) := by
            rw [hA_val, hv_comb]; ring
      _ = C * (Real.exp (-v) * v ^ (((d : ℝ) + (k : ℝ) * α) / 2 - 1)) := by rw [hr_comb]
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hsimpl),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gamma_integrand_8C (((d : ℝ) + (k : ℝ) * α) / 2) (by positivity),
    ← ENNReal.ofReal_mul hC0]
  congr 1
  dsimp [C]
  ring

private lemma gevrey_fixed_truncation_8C
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C₁ A : ℝ, 0 < C₁ ∧ 0 < A ∧ ∀ (M : ℕ) (t : ℝ), 0 < t →
      |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₁ * A ^ (M + 1) * ((M + 1).factorial : ℝ) ^ (α - 1) *
          (t / shortestNonzeroLength Λ ^ α) ^ (M + 1) := by
  have : Countable Λ := countable_of_isZLattice_8C Λ
  have hα0 : 0 < α := lt_trans zero_lt_one hα1
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  let σ : ℝ := α / 2
  have hσ_gt : (1 / 2 : ℝ) < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < 1 := by dsimp [σ]; linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨hlpos, _⟩ := shortestNonzeroLength_pos_and_le d hd Λ
  set l : ℝ := shortestNonzeroLength Λ
  -- Strict positivity of `torusCovolume Λ` via Poisson inversion at `s = 1`
  have hcov_pos : 0 < torusCovolume Λ := by
    have hp1 := classicalThetaTrace_poisson_identity d hd Λ 1 one_pos
    have hth_pos : 0 < classicalThetaTrace Λ 1 := by
      rw [hp1.2.2.1]
      have hsp : 0 ≤ spectralNonzeroSum Λ 1 :=
        tsum_nonneg fun k => (Real.exp_pos (-4 * Real.pi ^ 2 * 1 *
          ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)).le
      linarith
    have hfac1 : 0 < (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) (-(d : ℝ) / 2)
    have hfac2 : 0 < 1 + dualSpatialNonzeroSum Λ 1 := by
      have hsp : 0 ≤ dualSpatialNonzeroSum Λ 1 :=
        tsum_nonneg fun n => (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * 1))).le
      linarith
    have heq : classicalThetaTrace Λ 1 =
        torusCovolume Λ * ((4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (1 + dualSpatialNonzeroSum Λ 1)) := by
      rw [hp1.2.2.2]; ring
    nlinarith [mul_pos hfac1 hfac2]
  -- Unique `(α/2)`-stable subordinator measure, its Fourier density (7C), and truncation bound (8B)
  obtain ⟨μ, hμ, _⟩ := exists_unique_stableSubordinatorMeasure α hα0 hα2
  have : IsProbabilityMeasure μ := hμ.isProb
  let p : ℝ → ℝ := fun u =>
    (1 / Real.pi) *
      (∫ η in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
          ((η ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re
  obtain ⟨hp_cont, hp_nonneg, hμ_dens, _⟩ :=
    stableSubordinator_fourier_density_and_ray_rotation α hα0 hα2 μ hμ
  obtain ⟨C₀, B₀, hC₀_pos, hB₀_pos, h8B⟩ :=
    stableSubordinator_density_gevrey_truncation α hα1 hα2 μ hμ
  -- Epstein zeta baseline at `s = d + α > d` (7A)
  obtain ⟨_, hζ_pos, hζ_tail⟩ :=
    epsteinZeta_summable_and_bound d hd Λ ((d : ℝ) + α) (by linarith)
  have hk_le_two_pow : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  ·
    -- 1. Uniform fixed-`M` Gevrey-(α - 1) remainder bound
    let D : ℝ := (d : ℝ) / 2 + 1
    have hD_pos : 0 < D := by dsimp [D]; positivity
    let C₁ : ℝ := C₀ * torusCovolume Λ * Real.pi ^ (-(d : ℝ) / 2) * l ^ α *
      epsteinZeta Λ ((d : ℝ) + α) * (8 * D ^ ((d : ℝ) / 2))
    let R₁ : ℝ := 2 * (2 : ℝ) ^ σ * (2 : ℝ) ^ ((d : ℝ) / 2) * D ^ σ
    let A : ℝ := B₀ * (2 : ℝ) ^ α * R₁ * Real.exp α
    have hC₁_pos : 0 < C₁ := by
      dsimp [C₁]
      have h1 : 0 < Real.pi ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos (-(d : ℝ) / 2)
      have h2 : 0 < l ^ α := Real.rpow_pos_of_pos hlpos α
      have h3 : 0 < D ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hD_pos ((d : ℝ) / 2)
      positivity
    have hA_pos : 0 < A := by
      dsimp [A, R₁]
      have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
      have h2 : 0 < (2 : ℝ) ^ σ := Real.rpow_pos_of_pos two_pos σ
      have h3 : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos two_pos ((d : ℝ) / 2)
      have h4 : 0 < D ^ σ := Real.rpow_pos_of_pos hD_pos σ
      have h5 : 0 < Real.exp α := Real.exp_pos α
      positivity
    refine ⟨C₁, A, hC₁_pos, hA_pos, fun M t ht => ?_⟩
    have htpow : 0 < t ^ ((2 : ℝ) / α) := Real.rpow_pos_of_pos ht ((2 : ℝ) / α)
    -- Step A: Represent `Z_{Λ,α}(t) - Weyl_{Λ,α}(t)` as `∫ u in (0, ∞), K u * p u ∂volume`
    obtain ⟨_, hInt_theta, hsub⟩ :=
      fractionalHeatTrace_subordination d hd Λ α hα0 hα2 μ hμ t ht
    obtain ⟨_, _, hweyl_int, _⟩ :=
      scale_split_dual_trace_identity d hd Λ α hα0 hα2 μ hμ t ht 1 one_pos
    let W : ℝ → ℝ := fun u =>
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2)
    let K : ℝ → ℝ := fun u => W u * dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)
    have hW_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u := by
      intro u hu
      have hu0 : 0 < u := hu
      dsimp [W]
      exact mul_nonneg hcov_pos.le (Real.rpow_nonneg (by positivity) (-(d : ℝ) / 2))
    have hK_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ K u := by
      intro u hu
      have hsp0 : 0 ≤ dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u) :=
        tsum_nonneg fun n =>
          (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u)))).le
      exact mul_nonneg (hW_nonneg u hu) hsp0
    have hpoisson_Ioi : ∀ u ∈ Set.Ioi (0 : ℝ),
        classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) = W u + K u := by
      intro u hu
      have hu0 : 0 < u := hu
      have hs : 0 < t ^ ((2 : ℝ) / α) * u := mul_pos htpow hu0
      have h := (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / α) * u) hs).2.2.2
      dsimp [W, K]
      have h1 : classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) =
          torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
            (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) := by
        simpa [mul_assoc] using h
      linarith
    have hInt_W : IntegrableOn W (Set.Ioi 0) μ := by
      refine hInt_theta.mono'
        ((measurable_const.mul
          ((measurable_const.mul measurable_id).pow_const (-(d : ℝ) / 2))).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      rw [hpoisson_Ioi u hu, Real.norm_eq_abs, abs_of_nonneg (hW_nonneg u hu)]
      linarith [hK_nonneg u hu]
    have hInt_K_mu : IntegrableOn K (Set.Ioi 0) μ := by
      refine (hInt_theta.sub hInt_W).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      rw [Pi.sub_apply, hpoisson_Ioi u hu]
      ring
    have hdiff_mu : fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t =
        ∫ u in Set.Ioi 0, K u ∂μ := by
      rw [hsub, ← hweyl_int, ← integral_sub hInt_theta hInt_W]
      refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      dsimp only
      rw [hpoisson_Ioi u hu]
      ring
    let K_meas : ℝ → ℝ := fun u =>
      W u * (∑' n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
        ENNReal.ofReal (Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
          (4 * (t ^ ((2 : ℝ) / α) * u))))).toReal
    have hK_meas_meas : Measurable K_meas := by
      refine (measurable_const.mul
        ((measurable_const.mul measurable_id).pow_const (-(d : ℝ) / 2))).mul ?_
      refine ENNReal.measurable_toReal.comp (Measurable.tsum fun n => ?_)
      exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))))
    have hK_eq_meas : ∀ u ∈ Set.Ioi (0 : ℝ), K u = K_meas u := by
      intro u hu
      have hu0 : 0 < u := hu
      have hs : 0 < t ^ ((2 : ℝ) / α) * u := mul_pos htpow hu0
      have hsum_u := (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / α) * u) hs).2.1
      dsimp [K, K_meas, dualSpatialNonzeroSum]
      have hsp0 : 0 ≤ ∑' n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
          Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u))) :=
        tsum_nonneg fun n =>
          (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u)))).le
      rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
              (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
                (4 * (t ^ ((2 : ℝ) / α) * u)))).le) hsum_u,
        ENNReal.toReal_ofReal hsp0]
    have hK_aesm : AEStronglyMeasurable K (volume.restrict (Set.Ioi 0)) :=
      hK_meas_meas.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hK_eq_meas u hu).symm)
    have hnonneg_Kmu : ∀ᵐ u ∂(μ.restrict (Set.Ioi 0)), 0 ≤ K u :=
      ae_restrict_of_forall_mem measurableSet_Ioi hK_nonneg
    have hnonneg_Kp : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)), 0 ≤ K u * p u :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
        mul_nonneg (hK_nonneg u hu) (hp_nonneg u)
    have hlint_Kp_eq : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (K u * p u) =
        ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (K u) ∂μ := by
      have h1 : ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (K u) ∂μ =
          ∫⁻ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (K_meas x)) u ∂μ := by
        rw [lintegral_indicator measurableSet_Ioi]
        exact setLIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [hK_eq_meas u hu]
      have hdens_eq := lintegral_withDensity_eq_lintegral_mul volume
        (f := fun u : ℝ => ENNReal.ofReal (p u))
        (ENNReal.measurable_ofReal.comp hp_cont.measurable)
        (g := (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (K_meas x)))
        ((ENNReal.measurable_ofReal.comp hK_meas_meas).indicator measurableSet_Ioi)
      rw [h1, hμ_dens, hdens_eq]
      have hrew : ∀ u : ℝ,
          ENNReal.ofReal (p u) *
            (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (K_meas x)) u =
          (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (K x * p x)) u := by
        intro u
        by_cases hu : u ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, ← hK_eq_meas u hu,
            mul_comm, ← ENNReal.ofReal_mul (hK_nonneg u hu)]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
      symm
      calc
        ∫⁻ u : ℝ, ((fun x => ENNReal.ofReal (p x)) *
            (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (K_meas x))) u =
          ∫⁻ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (K x * p x)) u :=
            lintegral_congr fun u => by simpa [Pi.mul_apply] using hrew u
        _ = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (K u * p u) :=
            lintegral_indicator measurableSet_Ioi _
    have hlt_top_mu : ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (K u) ∂μ < ⊤ :=
      (hasFiniteIntegral_iff_ofReal hnonneg_Kmu).mp hInt_K_mu.2
    have hInt_Kp : IntegrableOn (fun u : ℝ => K u * p u) (Set.Ioi 0) volume := by
      refine ⟨hK_aesm.mul hp_cont.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnonneg_Kp, hlint_Kp_eq]
      exact hlt_top_mu
    have hdiff_vol : ∫ u in Set.Ioi (0 : ℝ), K u * p u =
        fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t := by
      have hof1 := ofReal_integral_eq_lintegral_ofReal hInt_Kp hnonneg_Kp
      have hof2 := ofReal_integral_eq_lintegral_ofReal hInt_K_mu hnonneg_Kmu
      rw [hlint_Kp_eq, ← hof2] at hof1
      rw [hdiff_mu]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg_Kp)
        (integral_nonneg_of_ae hnonneg_Kmu)).mp hof1
    -- Step B: Exact evaluation of `∫ u in (0, ∞), K u * u^(-(1 + k * σ)) ∂volume` for every `k ≥ 1`
    let T_pos : ℕ → ℝ := fun k =>
      torusCovolume Λ * ((2 : ℝ) ^ ((k : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
        Real.Gamma (((d : ℝ) + (k : ℝ) * α) / 2) *
        epsteinZeta Λ ((d : ℝ) + (k : ℝ) * α) * t ^ k)
    have hT_pos_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ T_pos k := by
      intro k hk
      have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
      dsimp [T_pos]
      have h1 : 0 ≤ (2 : ℝ) ^ ((k : ℝ) * α) := Real.rpow_nonneg zero_le_two ((k : ℝ) * α)
      have h2 : 0 ≤ Real.pi ^ (-(d : ℝ) / 2) := Real.rpow_nonneg Real.pi_pos.le (-(d : ℝ) / 2)
      have h3 : 0 ≤ Real.Gamma (((d : ℝ) + (k : ℝ) * α) / 2) :=
        (Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + (k : ℝ) * α) / 2)).le
      have h4 : 0 ≤ epsteinZeta Λ ((d : ℝ) + (k : ℝ) * α) :=
        tsum_nonneg fun n => Real.rpow_nonneg (norm_nonneg (n : EuclideanSpace ℝ (Fin d)))
          (-((d : ℝ) + (k : ℝ) * α))
      have h5 : 0 ≤ t ^ k := pow_nonneg ht.le k
      positivity
    have hInt_K_pow : ∀ k : ℕ, 1 ≤ k →
        IntegrableOn (fun u : ℝ => K u * u ^ (-(1 + (k : ℝ) * σ))) (Set.Ioi 0) volume ∧
        ∫ u in Set.Ioi (0 : ℝ), K u * u ^ (-(1 + (k : ℝ) * σ)) = T_pos k := by
      intro k hk
      have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
      have hrew_u : ∀ u ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (K u * u ^ (-(1 + (k : ℝ) * σ))) =
          ∑' n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
            ENNReal.ofReal (torusCovolume Λ) *
              ENNReal.ofReal ((4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
                Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u))) *
                u ^ (-(1 + (k : ℝ) * σ))) := by
        intro u hu
        have hu0 : 0 < u := hu
        have hs : 0 < t ^ ((2 : ℝ) / α) * u := mul_pos htpow hu0
        have hsum_u := (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / α) * u) hs).2.1
        dsimp [K, W, dualSpatialNonzeroSum]
        have hsp0 : 0 ≤ ∑' n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
            Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u))) :=
          tsum_nonneg fun n =>
            (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u)))).le
        rw [ENNReal.ofReal_mul (mul_nonneg (hW_nonneg u hu) hsp0),
          ENNReal.ofReal_mul (hW_nonneg u hu),
          ENNReal.ofReal_tsum_of_nonneg
            (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
              (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
                (4 * (t ^ ((2 : ℝ) / α) * u)))).le) hsum_u,
          ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun n => ?_
        have hbase : 0 ≤ (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) :=
          Real.rpow_nonneg (by positivity) (-(d : ℝ) / 2)
        rw [ENNReal.ofReal_mul hcov_pos.le, mul_assoc, mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (Real.exp_pos (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
              (4 * (t ^ ((2 : ℝ) / α) * u)))).le,
          ← ENNReal.ofReal_mul hbase, ← mul_assoc]
      have hlint_k :
          ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (K u * u ^ (-(1 + (k : ℝ) * σ))) =
          ENNReal.ofReal (T_pos k) := by
        rw [setLIntegral_congr_fun measurableSet_Ioi hrew_u, lintegral_tsum]
        · have hterm_eval : ∀ n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
              ∫⁻ u in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (torusCovolume Λ) *
                  ENNReal.ofReal ((4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
                    Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ ((2 : ℝ) / α) * u))) *
                    u ^ (-(1 + (k : ℝ) * σ))) =
              ENNReal.ofReal (torusCovolume Λ *
                ((2 : ℝ) ^ ((k : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
                  Real.Gamma (((d : ℝ) + (k : ℝ) * α) / 2) *
                  ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + (k : ℝ) * α)) * t ^ k)) := by
            intro n
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_spatial_power_term_8C d hd α t ‖(n : EuclideanSpace ℝ (Fin d))‖
                hα0 ht (norm_pos_iff.mpr n.2) k hk,
              ← ENNReal.ofReal_mul hcov_pos.le]
          simp_rw [hterm_eval]
          have hsum_ζ_k := (epsteinZeta_summable_and_bound d hd Λ
            ((d : ℝ) + (k : ℝ) * α) (by linarith [mul_pos hk_pos hα0])).1
          let fac : ℝ := torusCovolume Λ * ((2 : ℝ) ^ ((k : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
            Real.Gamma (((d : ℝ) + (k : ℝ) * α) / 2) * t ^ k)
          have hsum_n : Summable (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
              torusCovolume Λ * ((2 : ℝ) ^ ((k : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
                Real.Gamma (((d : ℝ) + (k : ℝ) * α) / 2) *
                ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + (k : ℝ) * α)) * t ^ k)) := by
            refine (hsum_ζ_k.mul_left fac).congr fun n => ?_
            dsimp [fac]; ring
          have hterm_nonneg : ∀ n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
              0 ≤ torusCovolume Λ * ((2 : ℝ) ^ ((k : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
                Real.Gamma (((d : ℝ) + (k : ℝ) * α) / 2) *
                ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + (k : ℝ) * α)) * t ^ k) := by
            intro n
            have h1 : 0 ≤ (2 : ℝ) ^ ((k : ℝ) * α) := Real.rpow_nonneg zero_le_two ((k : ℝ) * α)
            have h2 : 0 ≤ Real.pi ^ (-(d : ℝ) / 2) := Real.rpow_nonneg Real.pi_pos.le (-(d : ℝ) / 2)
            have h3 : 0 ≤ Real.Gamma (((d : ℝ) + (k : ℝ) * α) / 2) :=
              (Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + (k : ℝ) * α) / 2)).le
            have h4 : 0 ≤ ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + (k : ℝ) * α)) :=
              Real.rpow_nonneg (norm_nonneg (n : EuclideanSpace ℝ (Fin d))) (-((d : ℝ) + (k : ℝ) * α))
            have h5 : 0 ≤ t ^ k := pow_nonneg ht.le k
            positivity
          rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hsum_n]
          congr 1
          have hrew_n : (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
              torusCovolume Λ * ((2 : ℝ) ^ ((k : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2) *
                Real.Gamma (((d : ℝ) + (k : ℝ) * α) / 2) *
                ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + (k : ℝ) * α)) * t ^ k)) =
              fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
                fac * ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + (k : ℝ) * α)) := by
            funext n; dsimp [fac]; ring
          rw [hrew_n, tsum_mul_left]
          dsimp [T_pos, fac, epsteinZeta]; ring
        · intro n
          refine (measurable_const.mul (ENNReal.measurable_ofReal.comp ?_)).aemeasurable
          exact (((measurable_const.mul measurable_id).pow_const (-(d : ℝ) / 2)).mul
            (Real.continuous_exp.measurable.comp
              (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))))).mul
            (measurable_id.pow_const (-(1 + (k : ℝ) * σ)))
      have hnonneg_k : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          0 ≤ K u * u ^ (-(1 + (k : ℝ) * σ)) :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
          have hu0 : 0 < u := hu
          exact mul_nonneg (hK_nonneg u hu) (Real.rpow_nonneg hu0.le (-(1 + (k : ℝ) * σ)))
      have hInt_k : IntegrableOn (fun u : ℝ => K u * u ^ (-(1 + (k : ℝ) * σ)))
          (Set.Ioi 0) volume := by
        refine ⟨hK_aesm.mul (measurable_id.pow_const (-(1 + (k : ℝ) * σ))).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal hnonneg_k, hlint_k]
        exact ENNReal.ofReal_lt_top
      have hval_k : ∫ u in Set.Ioi (0 : ℝ), K u * u ^ (-(1 + (k : ℝ) * σ)) = T_pos k := by
        have h := ofReal_integral_eq_lintegral_ofReal hInt_k hnonneg_k
        rw [hlint_k] at h
        exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg_k)
          (hT_pos_nonneg k hk)).mp h
      exact ⟨hInt_k, hval_k⟩
    -- Step C: Subtract the finite sum `∑_{m=1}^M` and apply 8B pointwise
    let a : ℕ → ℝ := fun m =>
      (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma (-((m : ℝ) * σ)))
    have hcoeff_eq : ∀ m : ℕ, a m * T_pos m = epsteinExpansionCoeff d Λ α m * t ^ m := by
      intro m
      dsimp [a, T_pos, epsteinExpansionCoeff]
      have harg : -((m : ℝ) * σ) = -((m : ℝ) * α) / 2 := by dsimp [σ]; ring
      rw [harg]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hInt_m : ∀ m ∈ Finset.Icc 1 M,
        IntegrableOn (fun u : ℝ => a m * (K u * u ^ (-(1 + (m : ℝ) * σ)))) (Set.Ioi 0) volume ∧
        ∫ u in Set.Ioi (0 : ℝ), a m * (K u * u ^ (-(1 + (m : ℝ) * σ))) =
          epsteinExpansionCoeff d Λ α m * t ^ m := by
      intro m hm
      have h1 := hInt_K_pow m (Finset.mem_Icc.mp hm).1
      refine ⟨h1.1.const_mul (a m), ?_⟩
      rw [integral_const_mul, h1.2, hcoeff_eq m]
    have hInt_fin : IntegrableOn
        (fun u : ℝ => ∑ m ∈ Finset.Icc 1 M, a m * (K u * u ^ (-(1 + (m : ℝ) * σ))))
        (Set.Ioi 0) volume :=
      integrable_finsetSum (Finset.Icc 1 M) fun m hm => (hInt_m m hm).1
    have hInt_rem : IntegrableOn
        (fun u : ℝ => K u * p u - ∑ m ∈ Finset.Icc 1 M, a m * (K u * u ^ (-(1 + (m : ℝ) * σ))))
        (Set.Ioi 0) volume :=
      hInt_Kp.sub hInt_fin
    have hrem_eq :
        fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
          ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m =
        ∫ u in Set.Ioi (0 : ℝ),
          (K u * p u - ∑ m ∈ Finset.Icc 1 M, a m * (K u * u ^ (-(1 + (m : ℝ) * σ)))) := by
      rw [← hdiff_vol, integral_sub hInt_Kp hInt_fin,
        integral_finsetSum (Finset.Icc 1 M) fun m hm => (hInt_m m hm).1]
      congr 1
      exact Finset.sum_congr rfl fun m hm => (hInt_m m hm).2.symm
    let K_M : ℝ := C₀ * B₀ ^ (M + 1) *
      (Real.Gamma (1 + ((M + 1 : ℕ) : ℝ) * σ) / (((M + 1).factorial : ℝ)))
    have hK_M_nonneg : 0 ≤ K_M := by
      dsimp [K_M]
      have hΓ : 0 < Real.Gamma (1 + ((M + 1 : ℕ) : ℝ) * σ) :=
        Real.Gamma_pos_of_pos (by positivity)
      positivity
    have hInt_M1 := hInt_K_pow (M + 1) (Nat.succ_pos M)
    have hrem_le_T :
        |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
          ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        K_M * T_pos (M + 1) := by
      rw [hrem_eq]
      have h1 : |∫ u in Set.Ioi (0 : ℝ),
            (K u * p u - ∑ m ∈ Finset.Icc 1 M, a m * (K u * u ^ (-(1 + (m : ℝ) * σ))))| ≤
          ∫ u in Set.Ioi (0 : ℝ),
            |K u * p u - ∑ m ∈ Finset.Icc 1 M, a m * (K u * u ^ (-(1 + (m : ℝ) * σ)))| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun u : ℝ =>
            K u * p u - ∑ m ∈ Finset.Icc 1 M, a m * (K u * u ^ (-(1 + (m : ℝ) * σ))))
      have h2 : ∫ u in Set.Ioi (0 : ℝ),
            |K u * p u - ∑ m ∈ Finset.Icc 1 M, a m * (K u * u ^ (-(1 + (m : ℝ) * σ)))| ≤
          ∫ u in Set.Ioi (0 : ℝ),
            K_M * (K u * u ^ (-(1 + ((M + 1 : ℕ) : ℝ) * σ))) := by
        refine integral_mono_ae (by simpa only [Real.norm_eq_abs] using hInt_rem.norm)
          (hInt_M1.1.const_mul K_M)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
        have hu0 : 0 < u := hu
        dsimp only
        have hfac : K u * p u - ∑ m ∈ Finset.Icc 1 M, a m * (K u * u ^ (-(1 + (m : ℝ) * σ))) =
            K u * (p u - ∑ m ∈ Finset.Icc 1 M, a m * u ^ (-(1 + (m : ℝ) * σ))) := by
          rw [mul_sub, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [hfac, abs_mul, abs_of_nonneg (hK_nonneg u hu)]
        have hpt := h8B M u hu0
        have hmul := mul_le_mul_of_nonneg_left hpt (hK_nonneg u hu)
        refine le_trans hmul ?_
        dsimp [K_M, σ]
        ring_nf
        exact le_rfl
      rw [integral_const_mul, hInt_M1.2] at h2
      exact le_trans h1 h2
    -- Step D: Bound `K_M * T_pos (M + 1)` by `C₁ * A^(M + 1) * ((M + 1)!)^(α - 1) * (t / l^α)^(M + 1)`
    refine le_trans hrem_le_T ?_
    set k : ℕ := M + 1
    set kr : ℝ := (k : ℝ)
    have hk1 : (1 : ℝ) ≤ kr := by dsimp [kr]; exact_mod_cast (by omega : 1 ≤ k)
    have hk0 : 0 < kr := lt_of_lt_of_le zero_lt_one hk1
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    let s₁ : ℝ := 1 + kr * σ
    let s₂ : ℝ := (d : ℝ) / 2 + kr * σ
    have hs₁_ge1 : 1 ≤ s₁ := by dsimp [s₁]; linarith [mul_nonneg hk0.le hσ0.le]
    have hs₂_ge1 : 1 ≤ s₂ := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hkr_gt : (1 : ℝ) / 2 < kr * σ := by
        have h1 : (1 : ℝ) * (1 / 2 : ℝ) < kr * σ :=
          mul_lt_mul' hk1 hσ_gt (by positivity) hk0
        linarith
      dsimp [s₂]; linarith
    have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one hs₁_ge1
    have hs₂_pos : 0 < s₂ := lt_of_lt_of_le zero_lt_one hs₂_ge1
    have hΓ₁_le : Real.Gamma s₁ ≤ 4 * (2 * (2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ) := by
      have hbase := gamma_le_two_mul_rpow_self_8C s₁ hs₁_ge1
      have hs₁_le : s₁ ≤ 2 * kr := by
        dsimp [s₁]
        have h1 : kr * σ ≤ kr := mul_le_of_le_one_right hk0.le hσ_lt.le
        linarith
      have h1 : s₁ ^ s₁ = s₁ * s₁ ^ (kr * σ) := by
        dsimp [s₁]; rw [Real.rpow_add hs₁_pos, Real.rpow_one]
      have h2 : s₁ ≤ 2 * (2 : ℝ) ^ k := le_trans hs₁_le
        (mul_le_mul_of_nonneg_left (hk_le_two_pow k) zero_le_two)
      have h3 : s₁ ^ (kr * σ) ≤ ((2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ) := by
        have hstep := Real.rpow_le_rpow hs₁_pos.le hs₁_le (mul_pos hk0 hσ0).le
        rw [Real.mul_rpow zero_le_two hk0.le] at hstep
        have h2pow : (2 : ℝ) ^ (kr * σ) = ((2 : ℝ) ^ σ) ^ k := by
          rw [mul_comm kr σ, Real.rpow_mul zero_le_two, Real.rpow_natCast]
        rwa [h2pow] at hstep
      have hprod : s₁ ^ s₁ ≤ (2 * (2 : ℝ) ^ k) * (((2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ)) := by
        rw [h1]
        exact mul_le_mul h2 h3 (Real.rpow_nonneg hs₁_pos.le (kr * σ)) (by positivity)
      calc
        Real.Gamma s₁ ≤ 2 * s₁ ^ s₁ := hbase
        _ ≤ 2 * ((2 * (2 : ℝ) ^ k) * (((2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ))) :=
              mul_le_mul_of_nonneg_left hprod zero_le_two
        _ = 4 * (2 * (2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ) := by rw [mul_pow]; ring
    have hΓ₂_le : Real.Gamma s₂ ≤
        2 * D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) * D ^ σ) ^ k * kr ^ (kr * σ) := by
      have hbase := gamma_le_two_mul_rpow_self_8C s₂ hs₂_ge1
      have hs₂_le : s₂ ≤ D * kr := by
        dsimp [s₂, D]
        have h1 : kr * σ ≤ kr := mul_le_of_le_one_right hk0.le hσ_lt.le
        have h2 : (d : ℝ) / 2 ≤ ((d : ℝ) / 2) * kr := le_mul_of_one_le_right (by positivity) hk1
        linarith
      have h1 : s₂ ^ s₂ = s₂ ^ ((d : ℝ) / 2) * s₂ ^ (kr * σ) := by
        dsimp [s₂]; rw [Real.rpow_add hs₂_pos]
      have h2 : s₂ ^ ((d : ℝ) / 2) ≤ D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k := by
        have ha := Real.rpow_le_rpow hs₂_pos.le hs₂_le (half_pos hd_pos).le
        rw [Real.mul_rpow hD_pos.le hk0.le] at ha
        have hb : kr ^ ((d : ℝ) / 2) ≤ ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k := by
          have hc := Real.rpow_le_rpow hk0.le (hk_le_two_pow k) (half_pos hd_pos).le
          have hd_eq : ((2 : ℝ) ^ k) ^ ((d : ℝ) / 2) = ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k := by
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
              mul_comm (k : ℝ) ((d : ℝ) / 2), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          rwa [hd_eq] at hc
        exact le_trans ha (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hD_pos.le ((d : ℝ) / 2)))
      have h3 : s₂ ^ (kr * σ) ≤ (D ^ σ) ^ k * kr ^ (kr * σ) := by
        have hstep := Real.rpow_le_rpow hs₂_pos.le hs₂_le (mul_pos hk0 hσ0).le
        rw [Real.mul_rpow hD_pos.le hk0.le] at hstep
        have hDpow : D ^ (kr * σ) = (D ^ σ) ^ k := by
          rw [mul_comm kr σ, Real.rpow_mul hD_pos.le, Real.rpow_natCast]
        rwa [hDpow] at hstep
      have hprod : s₂ ^ s₂ ≤
          (D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k) * ((D ^ σ) ^ k * kr ^ (kr * σ)) := by
        rw [h1]
        exact mul_le_mul h2 h3 (Real.rpow_nonneg hs₂_pos.le (kr * σ))
          (mul_nonneg (Real.rpow_nonneg hD_pos.le ((d : ℝ) / 2))
            (pow_nonneg (Real.rpow_nonneg zero_le_two ((d : ℝ) / 2)) k))
      calc
        Real.Gamma s₂ ≤ 2 * s₂ ^ s₂ := hbase
        _ ≤ 2 * ((D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ k) *
              ((D ^ σ) ^ k * kr ^ (kr * σ))) :=
              mul_le_mul_of_nonneg_left hprod zero_le_two
        _ = 2 * D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) * D ^ σ) ^ k * kr ^ (kr * σ) := by
              rw [mul_pow]; ring
    have hkr_pow : kr ^ (kr * α) ≤ (Real.exp α) ^ k * (k.factorial : ℝ) ^ α := by
      have hfac := pow_le_exp_pow_mul_factorial_8C k
      have hrpow := Real.rpow_le_rpow (pow_nonneg hk0.le k) hfac hα0.le
      have hlhs : (kr ^ k) ^ α = kr ^ (kr * α) := by
        rw [← Real.rpow_natCast kr k, ← Real.rpow_mul hk0.le]
      have hrhs : ((Real.exp 1) ^ k * (k.factorial : ℝ)) ^ α =
          (Real.exp α) ^ k * (k.factorial : ℝ) ^ α := by
        rw [Real.mul_rpow (pow_nonneg (Real.exp_pos 1).le k) (Nat.cast_nonneg k.factorial),
          ← Real.rpow_natCast (Real.exp 1) k, ← Real.rpow_mul (Real.exp_pos 1).le,
          mul_comm (k : ℝ) α, Real.rpow_mul (Real.exp_pos 1).le, Real.rpow_natCast,
          Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      rw [hlhs, hrhs] at hrpow
      exact hrpow
    have hΓ_prod : Real.Gamma s₁ * Real.Gamma s₂ ≤
        (8 * D ^ ((d : ℝ) / 2)) * (R₁ * Real.exp α) ^ k * (k.factorial : ℝ) ^ α := by
      have hm := mul_le_mul hΓ₁_le hΓ₂_le (Real.Gamma_pos_of_pos hs₂_pos).le (by
        have h2s : 0 ≤ (2 : ℝ) ^ σ := Real.rpow_nonneg zero_le_two σ
        have hkr0 : 0 ≤ kr ^ (kr * σ) := Real.rpow_nonneg hk0.le (kr * σ)
        positivity)
      have hkr_comb : kr ^ (kr * σ) * kr ^ (kr * σ) = kr ^ (kr * α) := by
        rw [← Real.rpow_add hk0]; congr 1; dsimp [σ]; ring
      have h1 : Real.Gamma s₁ * Real.Gamma s₂ ≤
          (8 * D ^ ((d : ℝ) / 2)) * R₁ ^ k * kr ^ (kr * α) := by
        calc
          Real.Gamma s₁ * Real.Gamma s₂
              ≤ (4 * (2 * (2 : ℝ) ^ σ) ^ k * kr ^ (kr * σ)) *
                  (2 * D ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) * D ^ σ) ^ k *
                    kr ^ (kr * σ)) := hm
          _ = (8 * D ^ ((d : ℝ) / 2)) *
                (((2 * (2 : ℝ) ^ σ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * D ^ σ)) ^ k) *
                (kr ^ (kr * σ) * kr ^ (kr * σ)) := by rw [mul_pow]; ring
          _ = (8 * D ^ ((d : ℝ) / 2)) * R₁ ^ k * kr ^ (kr * α) := by
                rw [hkr_comb]; dsimp [R₁]; ring
      have h2 : (8 * D ^ ((d : ℝ) / 2)) * R₁ ^ k * kr ^ (kr * α) ≤
          (8 * D ^ ((d : ℝ) / 2)) * R₁ ^ k * ((Real.exp α) ^ k * (k.factorial : ℝ) ^ α) := by
        refine mul_le_mul_of_nonneg_left hkr_pow ?_
        have hD0 : 0 ≤ D ^ ((d : ℝ) / 2) := Real.rpow_nonneg hD_pos.le ((d : ℝ) / 2)
        have hR1_0 : 0 ≤ R₁ := by
          dsimp [R₁]
          have ha : 0 ≤ (2 : ℝ) ^ σ := Real.rpow_nonneg zero_le_two σ
          have hb : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_nonneg zero_le_two ((d : ℝ) / 2)
          have hc : 0 ≤ D ^ σ := Real.rpow_nonneg hD_pos.le σ
          positivity
        positivity
      calc
        Real.Gamma s₁ * Real.Gamma s₂
            ≤ (8 * D ^ ((d : ℝ) / 2)) * R₁ ^ k * ((Real.exp α) ^ k * (k.factorial : ℝ) ^ α) :=
              le_trans h1 h2
        _ = (8 * D ^ ((d : ℝ) / 2)) * (R₁ * Real.exp α) ^ k * (k.factorial : ℝ) ^ α := by
              rw [mul_pow]; ring
    have hζ_le : epsteinZeta Λ ((d : ℝ) + kr * α) ≤
        l ^ α * (l ^ (-α)) ^ k * epsteinZeta Λ ((d : ℝ) + α) := by
      have h1 := hζ_tail ((d : ℝ) + kr * α)
        (add_le_add le_rfl (le_mul_of_one_le_left hα0.le hk1))
      have hexp : ((d : ℝ) + α) - ((d : ℝ) + kr * α) = α + (-α) * kr := by ring
      rw [hexp, Real.rpow_add hlpos, Real.rpow_mul hlpos.le, Real.rpow_natCast] at h1
      simpa [mul_assoc] using h1
    have hζ_nonneg : 0 ≤ epsteinZeta Λ ((d : ℝ) + kr * α) :=
      tsum_nonneg fun n => Real.rpow_nonneg (norm_nonneg (n : EuclideanSpace ℝ (Fin d)))
        (-((d : ℝ) + kr * α))
    have h2pow : (2 : ℝ) ^ (kr * α) = ((2 : ℝ) ^ α) ^ k := by
      rw [mul_comm kr α, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have hs2_eq : ((d : ℝ) + kr * α) / 2 = s₂ := by dsimp [s₂, σ]; ring
    have hfac_div : (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ) ^ α = (k.factorial : ℝ) ^ (α - 1) := by
      rw [mul_comm, ← div_eq_mul_inv]
      conv_lhs => rhs; rw [← Real.rpow_one (k.factorial : ℝ)]
      rw [← Real.rpow_sub hfac_pos]
    have htl_pow : (l ^ (-α)) ^ k * t ^ k = (t / l ^ α) ^ k := by
      rw [← mul_pow, Real.rpow_neg hlpos.le, mul_comm, ← div_eq_mul_inv]
    have hmid_le : (Real.Gamma s₁ * Real.Gamma s₂) * epsteinZeta Λ ((d : ℝ) + kr * α) ≤
        ((8 * D ^ ((d : ℝ) / 2)) * (R₁ * Real.exp α) ^ k * (k.factorial : ℝ) ^ α) *
          (l ^ α * (l ^ (-α)) ^ k * epsteinZeta Λ ((d : ℝ) + α)) :=
      mul_le_mul hΓ_prod hζ_le hζ_nonneg (by
        have hD0 : 0 ≤ D ^ ((d : ℝ) / 2) := Real.rpow_nonneg hD_pos.le ((d : ℝ) / 2)
        have hR1_0 : 0 ≤ R₁ := by
          dsimp [R₁]
          have ha : 0 ≤ (2 : ℝ) ^ σ := Real.rpow_nonneg zero_le_two σ
          have hb : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_nonneg zero_le_two ((d : ℝ) / 2)
          have hc : 0 ≤ D ^ σ := Real.rpow_nonneg hD_pos.le σ
          positivity
        have hkf0 : 0 ≤ (k.factorial : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg k.factorial) α
        positivity)
    have hpre_nonneg : 0 ≤ C₀ * B₀ ^ k * (k.factorial : ℝ)⁻¹ * torusCovolume Λ *
        ((2 : ℝ) ^ α) ^ k * Real.pi ^ (-(d : ℝ) / 2) * t ^ k := by
      have h2a : 0 ≤ ((2 : ℝ) ^ α) ^ k := pow_nonneg (Real.rpow_nonneg zero_le_two α) k
      have hpi0 : 0 ≤ Real.pi ^ (-(d : ℝ) / 2) := Real.rpow_nonneg Real.pi_pos.le (-(d : ℝ) / 2)
      positivity
    have hmul := mul_le_mul_of_nonneg_left hmid_le hpre_nonneg
    dsimp [K_M, T_pos]
    rw [h2pow, hs2_eq]
    calc
      C₀ * B₀ ^ k * (Real.Gamma s₁ / (k.factorial : ℝ)) *
          (torusCovolume Λ * (((2 : ℝ) ^ α) ^ k * Real.pi ^ (-(d : ℝ) / 2) *
            Real.Gamma s₂ * epsteinZeta Λ ((d : ℝ) + kr * α) * t ^ k))
          = (C₀ * B₀ ^ k * (k.factorial : ℝ)⁻¹ * torusCovolume Λ *
              ((2 : ℝ) ^ α) ^ k * Real.pi ^ (-(d : ℝ) / 2) * t ^ k) *
              ((Real.Gamma s₁ * Real.Gamma s₂) * epsteinZeta Λ ((d : ℝ) + kr * α)) := by
            rw [div_eq_mul_inv]; ring
      _ ≤ (C₀ * B₀ ^ k * (k.factorial : ℝ)⁻¹ * torusCovolume Λ *
              ((2 : ℝ) ^ α) ^ k * Real.pi ^ (-(d : ℝ) / 2) * t ^ k) *
              (((8 * D ^ ((d : ℝ) / 2)) * (R₁ * Real.exp α) ^ k * (k.factorial : ℝ) ^ α) *
                (l ^ α * (l ^ (-α)) ^ k * epsteinZeta Λ ((d : ℝ) + α))) := hmul
      _ = (C₀ * torusCovolume Λ * Real.pi ^ (-(d : ℝ) / 2) * l ^ α *
              epsteinZeta Λ ((d : ℝ) + α) * (8 * D ^ ((d : ℝ) / 2))) *
            ((B₀ ^ k * ((2 : ℝ) ^ α) ^ k) * (R₁ * Real.exp α) ^ k) *
            ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ) ^ α) *
            ((l ^ (-α)) ^ k * t ^ k) := by ring
      _ = C₁ * A ^ k * (k.factorial : ℝ) ^ (α - 1) * (t / l ^ α) ^ k := by
            rw [hfac_div, htl_pow]; dsimp [C₁, A]; rw [← mul_pow, ← mul_pow]; ring

private lemma gevrey_optimal_truncation_8C
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α)
    (hfixed : ∃ C₁ A : ℝ, 0 < C₁ ∧ 0 < A ∧ ∀ (M : ℕ) (t : ℝ), 0 < t →
      |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₁ * A ^ (M + 1) * ((M + 1).factorial : ℝ) ^ (α - 1) *
          (t / shortestNonzeroLength Λ ^ α) ^ (M + 1)) :
    ∃ C₂ c_geo t₀ : ℝ, 0 < C₂ ∧ 0 < c_geo ∧ 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀, ∃ M : ℕ,
      |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₂ * Real.exp (-c_geo * (shortestNonzeroLength Λ ^ α / t) ^ (1 / (α - 1))) := by
  obtain ⟨hlpos, _⟩ := shortestNonzeroLength_pos_and_le d hd Λ
  set l : ℝ := shortestNonzeroLength Λ
  ·
    obtain ⟨C₁, A, hC₁_pos, hA_pos, hbound⟩ := hfixed
    let β : ℝ := α - 1
    have hβ : 0 < β := sub_pos.mpr hα1
    have hinvβ : 0 < 1 / β := div_pos one_pos hβ
    have hlα_pos : 0 < l ^ α := Real.rpow_pos_of_pos hlpos α
    have hA_pow_pos : 0 < A ^ (1 / β) := Real.rpow_pos_of_pos hA_pos (1 / β)
    have h2e_pos : 0 < 2 * Real.exp 1 := mul_pos two_pos (Real.exp_pos 1)
    have h2e_pow_pos : 0 < (2 * Real.exp 1) ^ β := Real.rpow_pos_of_pos h2e_pos β
    let C₂ : ℝ := C₁
    let c_geo : ℝ := β / (2 * Real.exp 1 * A ^ (1 / β))
    let t₀ : ℝ := l ^ α / (A * (2 * Real.exp 1) ^ β)
    have hC₂_pos : 0 < C₂ := hC₁_pos
    have hc_geo_pos : 0 < c_geo := by dsimp [c_geo]; positivity
    have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
    refine ⟨C₂, c_geo, t₀, hC₂_pos, hc_geo_pos, ht₀_pos, fun t ht_mem => ?_⟩
    have ht : 0 < t := ht_mem.1
    have ht_lt : t < t₀ := ht_mem.2
    let X : ℝ := (l ^ α / (A * t)) ^ (1 / β)
    have hX_pos : 0 < X := Real.rpow_pos_of_pos (div_pos hlα_pos (mul_pos hA_pos ht)) (1 / β)
    have hX_gt_2e : 2 * Real.exp 1 < X := by
      have h1 : t * (A * (2 * Real.exp 1) ^ β) < l ^ α :=
        (lt_div_iff₀ (mul_pos hA_pos h2e_pow_pos)).mp ht_lt
      have h2 : (2 * Real.exp 1) ^ β < l ^ α / (A * t) :=
        (lt_div_iff₀ (mul_pos hA_pos ht)).mpr (by linarith)
      have h3 : ((2 * Real.exp 1) ^ β) ^ (1 / β) < X :=
        Real.rpow_lt_rpow h2e_pow_pos.le h2 hinvβ
      have h4 : ((2 * Real.exp 1) ^ β) ^ (1 / β) = 2 * Real.exp 1 := by
        rw [← Real.rpow_mul h2e_pos.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
      rwa [h4] at h3
    have hX_div_e : 2 < X / Real.exp 1 := (lt_div_iff₀ (Real.exp_pos 1)).mpr hX_gt_2e
    let k : ℕ := Nat.floor (X / Real.exp 1)
    have hk2 : 2 ≤ k := Nat.le_floor (by push_cast; linarith)
    let M : ℕ := k - 1
    have hM1 : M + 1 = k := Nat.sub_add_cancel (by omega)
    refine ⟨M, ?_⟩
    have hstep := hbound M t ht
    rw [hM1] at hstep
    refine le_trans hstep ?_
    have hk_le : (k : ℝ) ≤ X / Real.exp 1 := Nat.floor_le (by linarith)
    have hk_ge : X / (2 * Real.exp 1) ≤ (k : ℝ) := by
      have hlt : X / Real.exp 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one (X / Real.exp 1)
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hdiv : X / (2 * Real.exp 1) = (X / Real.exp 1) / 2 := by ring
      rw [hdiv]
      linarith
    have hX_pow_β : X ^ β = l ^ α / (A * t) := by
      dsimp [X]
      rw [← Real.rpow_mul (div_pos hlα_pos (mul_pos hA_pos ht)).le,
        one_div_mul_cancel hβ.ne', Real.rpow_one]
    have hfac_pow : (k.factorial : ℝ) ^ β ≤ ((k : ℝ) ^ β) ^ k := by
      have h1 : (k.factorial : ℝ) ^ β ≤ ((k : ℝ) ^ k) ^ β :=
        Real.rpow_le_rpow (Nat.cast_nonneg k.factorial) (factorial_le_pow_8C k) hβ.le
      have h2 : ((k : ℝ) ^ k) ^ β = ((k : ℝ) ^ β) ^ k := by
        rw [← Real.rpow_natCast (k : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg k),
          mul_comm (k : ℝ) β, Real.rpow_mul (Nat.cast_nonneg k), Real.rpow_natCast]
      rwa [h2] at h1
    have hcomb_eq : A * (k : ℝ) ^ β * (t / l ^ α) = ((k : ℝ) / X) ^ β := by
      rw [Real.div_rpow (Nat.cast_nonneg k) hX_pos.le, hX_pow_β]
      have hA_ne : A ≠ 0 := hA_pos.ne'
      have ht_ne : t ≠ 0 := ht.ne'
      have hl_ne : l ^ α ≠ 0 := hlα_pos.ne'
      field_simp
    have hkX_le : (k : ℝ) / X ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ hX_pos (Real.exp_pos 1), one_mul]
      exact (le_div_iff₀ (Real.exp_pos 1)).mp hk_le
    have hbase_le : ((k : ℝ) / X) ^ β ≤ Real.exp (-β) := by
      have h1 : ((k : ℝ) / X) ^ β ≤ (Real.exp (-1)) ^ β :=
        Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg k) hX_pos.le) hkX_le hβ.le
      have h2 : (Real.exp (-1)) ^ β = Real.exp (-β) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
        congr 1; ring
      rwa [h2] at h1
    have hpow_le : (((k : ℝ) / X) ^ β) ^ k ≤ Real.exp (-(β * (k : ℝ))) := by
      have h1 : (((k : ℝ) / X) ^ β) ^ k ≤ (Real.exp (-β)) ^ k :=
        pow_le_pow_left₀ (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) hX_pos.le) β) hbase_le k
      have h2 : (Real.exp (-β)) ^ k = Real.exp (-(β * (k : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rwa [h2] at h1
    have hX_div : X = (l ^ α / t) ^ (1 / β) / A ^ (1 / β) := by
      dsimp [X]
      rw [show l ^ α / (A * t) = (l ^ α / t) / A by rw [div_div, mul_comm t A],
        Real.div_rpow (div_pos hlα_pos ht).le hA_pos.le]
    have hc_geo_eq : c_geo * (l ^ α / t) ^ (1 / β) = β * (X / (2 * Real.exp 1)) := by
      dsimp [c_geo]
      rw [hX_div]
      have hne1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hne2 : A ^ (1 / β) ≠ 0 := hA_pow_pos.ne'
      field_simp
    have hexp_le : Real.exp (-(β * (k : ℝ))) ≤ Real.exp (-c_geo * (l ^ α / t) ^ (1 / β)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : β * (X / (2 * Real.exp 1)) ≤ β * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk_ge hβ.le
      linarith [hc_geo_eq]
    have hcore : A ^ k * (k.factorial : ℝ) ^ β * (t / l ^ α) ^ k ≤
        Real.exp (-c_geo * (l ^ α / t) ^ (1 / β)) := by
      calc
        A ^ k * (k.factorial : ℝ) ^ β * (t / l ^ α) ^ k
            ≤ A ^ k * ((k : ℝ) ^ β) ^ k * (t / l ^ α) ^ k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfac_pow (pow_nonneg hA_pos.le k))
                (pow_nonneg (div_pos ht hlα_pos).le k)
        _ = (A * (k : ℝ) ^ β * (t / l ^ α)) ^ k := by rw [← mul_pow, ← mul_pow]
        _ = (((k : ℝ) / X) ^ β) ^ k := by rw [hcomb_eq]
        _ ≤ Real.exp (-(β * (k : ℝ))) := hpow_le
        _ ≤ Real.exp (-c_geo * (l ^ α / t) ^ (1 / β)) := hexp_le
    dsimp [C₂]
    calc
      C₁ * A ^ k * (k.factorial : ℝ) ^ β * (t / l ^ α) ^ k
          = C₁ * (A ^ k * (k.factorial : ℝ) ^ β * (t / l ^ α) ^ k) := by ring
      _ ≤ C₁ * Real.exp (-c_geo * (l ^ α / t) ^ (1 / β)) :=
            mul_le_mul_of_nonneg_left hcore hC₁_pos.le

theorem gevrey_remainder_and_optimal_truncation_proof
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (∃ C₁ A : ℝ, 0 < C₁ ∧ 0 < A ∧ ∀ (M : ℕ) (t : ℝ), 0 < t →
      |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₁ * A ^ (M + 1) * ((M + 1).factorial : ℝ) ^ (α - 1) *
          (t / shortestNonzeroLength Λ ^ α) ^ (M + 1)) ∧
    (∃ C₂ c_geo t₀ : ℝ, 0 < C₂ ∧ 0 < c_geo ∧ 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀, ∃ M : ℕ,
      |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₂ * Real.exp (-c_geo * (shortestNonzeroLength Λ ^ α / t) ^ (1 / (α - 1)))) := by
  have hfixed := gevrey_fixed_truncation_8C d hd Λ α hα1 hα2
  exact ⟨hfixed, gevrey_optimal_truncation_8C d hd Λ α hα1 hfixed⟩

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (∃ C₁ A : ℝ, 0 < C₁ ∧ 0 < A ∧ ∀ (M : ℕ) (t : ℝ), 0 < t →
      |FractionalTorusHeatTrace.fractionalHeatTrace Λ α t -
        FractionalTorusHeatTrace.weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M,
          FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₁ * A ^ (M + 1) * ((M + 1).factorial : ℝ) ^ (α - 1) *
          (t / FractionalTorusHeatTrace.shortestNonzeroLength Λ ^ α) ^ (M + 1)) ∧
    (∃ C₂ c_geo t₀ : ℝ, 0 < C₂ ∧ 0 < c_geo ∧ 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀, ∃ M : ℕ,
      |FractionalTorusHeatTrace.fractionalHeatTrace Λ α t -
        FractionalTorusHeatTrace.weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M,
          FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₂ * Real.exp
          (-c_geo * (FractionalTorusHeatTrace.shortestNonzeroLength Λ ^ α / t) ^
            (1 / (α - 1)))) := by
  exact FractionalTorusHeatTrace.gevrey_remainder_and_optimal_truncation_proof d hd Λ α hα1 hα2