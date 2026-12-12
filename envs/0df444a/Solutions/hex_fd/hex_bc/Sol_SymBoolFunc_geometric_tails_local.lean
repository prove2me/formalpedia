-- Prove2me | solution 1 for SymBoolFunc.geometric_tails_local
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:56.745282+00:00
-- url     : https://prove2.me/submissions/f050d975-694c-4a7c-957a-48b2b7768525

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails

section

namespace Finset

theorem prod_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod h0 h1

end Finset

end

section

namespace SymBoolFunc

open Metric Finset

noncomputable def analyticTaylorCoeff (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f 0 / (j.factorial : ℂ)

theorem norm_analyticTaylorCoeff_le_radius {f : ℂ → ℂ} {r A : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hbound : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ A)
    (j : ℕ) : ‖analyticTaylorCoeff f j‖ ≤ A / r ^ j := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hf hbound
  rw [analyticTaylorCoeff, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr
  convert he using 1
  all_goals first | rfl | ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix Finset

variable {K : Type*} [Field K]

/-- Taylor coefficients are the usual derivatives divided by the factorial. -/
theorem taylor_coeff_eq_derivative_div {K : Type*} [Field K] [CharZero K]
    (a : K) (m : ℕ) (P : K[X]) :
    (taylor a P).coeff m = ((derivative^[m]) P).eval a / (m.factorial : K) := by
  have h := congrArg (fun Q : K[X] ↦ Q.eval a)
    (congrFun (factorial_smul_hasseDeriv (R := K) (k := m)) P)
  change (m.factorial • hasseDeriv m P).eval a = ((derivative^[m]) P).eval a at h
  rw [eval_smul, nsmul_eq_mul] at h
  rw [taylor_coeff]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).mpr
  simpa only [mul_comm] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric

theorem polynomial_iteratedDeriv_eval (P : ℂ[X]) (j : ℕ) :
    iteratedDeriv j (fun z ↦ P.eval z) = fun z ↦ ((derivative^[j]) P).eval z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Filter
open scoped Topology

theorem analyticTaylorCoeff_polynomial (P : ℂ[X]) (j : ℕ) :
    analyticTaylorCoeff (fun z ↦ P.eval z) j = P.coeff j := by
  rw [analyticTaylorCoeff, polynomial_iteratedDeriv_eval,
    ← taylor_coeff_eq_derivative_div]
  simp

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric
open scoped ComplexConjugate

theorem eval_descPochhammer_comp_sub_one (a : ℕ) (w : ℂ) :
    ((descPochhammer ℂ a).comp (X - 1)).eval w = (descPochhammer ℂ a).eval (w - 1) := by
  rw [eval_comp]; simp

theorem geomTailPoly_eval (m : ℕ) (q : ℝ) (w : ℂ) :
    (geomTailPoly m q).eval w = ∑ a ∈ range (m + 1),
      (-1 : ℂ) ^ a * (m.choose a : ℂ) * (q : ℂ) ^ (m - a) * (1 - (q : ℂ)) ^ a /
        (a.factorial : ℂ) * (descPochhammer ℂ a).eval (w - 1) := by
  simp only [geomTailPoly, eval_finsetSum, eval_mul, eval_C, eval_descPochhammer_comp_sub_one]

theorem norm_descPochhammer_le {a M : ℕ} (ha : a ≤ M) {w : ℂ} {V : ℝ} (hw : ‖w‖ ≤ V) :
    ‖(descPochhammer ℂ a).eval w‖ ≤ (V + M) ^ a := by
  rw [descPochhammer_eval_eq_prod_range, norm_prod]
  have hV : 0 ≤ V := (norm_nonneg w).trans hw
  calc ∏ k ∈ range a, ‖w - k‖ ≤ ∏ _k ∈ range a, (V + M) := by
        refine prod_le_prod₀ (fun k _ ↦ norm_nonneg _) fun k hk ↦ ?_
        have hk' : (k : ℝ) ≤ M := by
          have := mem_range.mp hk; exact_mod_cast (by omega : k ≤ M)
        calc ‖w - k‖ ≤ ‖w‖ + ‖(k : ℂ)‖ := norm_sub_le _ _
          _ ≤ V + M := by rw [Complex.norm_natCast]; linarith
    _ = (V + M) ^ a := by rw [prod_const, card_range]

theorem exp_quarter_le : Real.exp (1 / 4) ≤ 1.3125 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := 1 / 4) (by norm_num [abs_of_pos])
  have h := le_abs_self (Real.exp (1 / 4) - 1 - 1 / 4)
  norm_num at this h ⊢
  linarith

theorem exp_pow_identity (m : ℕ) {x g : ℝ} (hx : x ≠ 0) :
    Real.exp (m / 4) * (x + g) ^ m / x ^ m = (Real.exp (1 / 4) * (1 + g / x)) ^ m := by
  have e1 : (1 : ℝ) + g / x = (x + g) / x := by field_simp
  rw [mul_pow, ← Real.exp_nat_mul, e1, div_pow, show (m : ℝ) * (1 / 4) = m / 4 by ring]
  ring

/-- Lemma `lem:geometric-tails`, local bound: with `g = 1 - q`, for `V₀ ≥ 1` and `m ≥ 1`,
`max_{|j| ≤ V₀} |ψ_{m,q}(j)| ≤ [16 (1 + g V₀/m)]^m`. -/
theorem geometric_tails_local__sol {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {V₀ : ℝ} (hV : 1 ≤ V₀) {j : ℂ} (hj : ‖j‖ ≤ V₀) :
    ‖(geomTailPoly m q).eval j‖ ≤ (16 * (1 + (1 - q) * V₀ / m)) ^ m := by
  set g : ℝ := 1 - q with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  have hg1 : g ≤ 1 := by rw [hg]; linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set x : ℝ := m / (4 * (V₀ + m + 1)) with hx
  have hx0 : 0 < x := by positivity
  set P : ℂ[X] := ∑ a ∈ range (m + 1),
    C ((descPochhammer ℂ a).eval (j - 1) / (a.factorial : ℂ)) * X ^ a with hP
  set Q : ℂ[X] := (C (q : ℂ) * X - C (g : ℂ)) ^ m with hQ
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hQcoeff : ∀ i, i ≤ m → Q.coeff (m - i) =
      (-1 : ℂ) ^ i * (m.choose i : ℂ) * (q : ℂ) ^ (m - i) * (g : ℂ) ^ i := by
    intro i hi
    have e : (C (q : ℂ) * X - C (g : ℂ)) ^ m =
        C ((q : ℂ) ^ m) * (X + C (-((g : ℂ) / q))) ^ m := by
      rw [C_pow, ← mul_pow]
      congr 1
      rw [mul_add, ← C_mul]
      field_simp
      simp [sub_eq_add_neg, C_neg]
    rw [hQ, e, coeff_C_mul, coeff_X_add_C_pow, show m - (m - i) = i by omega,
      Nat.choose_symm hi]
    have hqi : (q : ℂ) ^ m = (q : ℂ) ^ (m - i) * (q : ℂ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [hqi, neg_pow, div_pow]
    field_simp
  have hcoeff : (geomTailPoly m q).eval j = (P * Q).coeff m := by
    rw [geomTailPoly_eval, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun a ha ↦ ?_
    have ha' : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [hQcoeff a ha', hP, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ (h (mem_range.mpr (by omega))).elim), hg]
    push_cast
    ring
  have hP : ∀ z ∈ Metric.sphere (0 : ℂ) x, ‖P.eval z‖ ≤ Real.exp (m / 4) := by
    intro z hz
    have hzx : ‖z‖ = x := by simpa using hz
    rw [hP, eval_finsetSum]
    calc ‖∑ a ∈ range (m + 1), (C ((descPochhammer ℂ a).eval (j - 1) / (a.factorial : ℂ)) *
          X ^ a).eval z‖
        ≤ ∑ a ∈ range (m + 1), ((V₀ + 1 + m) * x) ^ a / a.factorial := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun a ha ↦ ?_)
          have ha' : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
          rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_div, norm_pow, hzx,
            Complex.norm_natCast, mul_pow]
          have hw : ‖j - 1‖ ≤ V₀ + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
          have hd := norm_descPochhammer_le ha' hw
          have hfact : (0 : ℝ) < a.factorial := by exact_mod_cast a.factorial_pos
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hfact]
          exact mul_le_mul_of_nonneg_right hd (pow_nonneg hx0.le a)
      _ ≤ Real.exp ((V₀ + 1 + m) * x) := Real.sum_le_exp_of_nonneg (by positivity) _
      _ = Real.exp (m / 4) := by
          congr 1
          rw [hx, mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]
          ring
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) x,
      ‖(P * Q).eval z‖ ≤ Real.exp (m / 4) * (x + g) ^ m := by
    intro z hz
    have hzx : ‖z‖ = x := by simpa using hz
    rw [eval_mul, norm_mul]
    refine mul_le_mul (hP z hz) ?_ (norm_nonneg _) (Real.exp_pos _).le
    rw [hQ, eval_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    calc ‖(q : ℂ) * z - g‖ ≤ ‖(q : ℂ) * z‖ + ‖(g : ℂ)‖ := norm_sub_le _ _
      _ ≤ x + g := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hq, abs_of_pos hg0, hzx]
          nlinarith
  have hc := norm_analyticTaylorCoeff_le_radius hx0 (P * Q).differentiable.diffContOnCl
    hbound m
  rw [analyticTaylorCoeff_polynomial] at hc
  rw [hcoeff]
  refine hc.trans ?_
  have hnum : Real.exp (1 / 4) * (1 + g / x) ≤ 16 * (1 + g * V₀ / m) := by
    have he := exp_quarter_le
    have hgx : g / x = 4 * g * V₀ / m + 4 * g * (m + 1) / m := by
      rw [hx]; field_simp; ring
    have h2 : 4 * g * (m + 1) / m ≤ 8 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h3 : 0 ≤ g * V₀ / m := by positivity
    have h4 : 4 * g * V₀ / m = 4 * (g * V₀ / m) := by ring
    rw [hgx, h4]
    have hw : 0 ≤ 4 * g * (m + 1) / m := by positivity
    have hY : 0 ≤ 1 + (4 * (g * V₀ / m) + 4 * g * (m + 1) / m) := by positivity
    calc Real.exp (1 / 4) * (1 + (4 * (g * V₀ / m) + 4 * g * (m + 1) / m))
        ≤ 1.3125 * (1 + (4 * (g * V₀ / m) + 4 * g * (m + 1) / m)) :=
          mul_le_mul_of_nonneg_right he hY
      _ ≤ 16 * (1 + g * V₀ / m) := by nlinarith
  calc Real.exp (m / 4) * (x + g) ^ m / x ^ m = (Real.exp (1 / 4) * (1 + g / x)) ^ m :=
        exp_pow_identity m hx0.ne'
    _ ≤ (16 * (1 + g * V₀ / m)) ^ m :=
        pow_le_pow_left₀ (by positivity) hnum m

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.geometric_tails_local__sol := @SymBoolFunc.geometric_tails_local__sol
