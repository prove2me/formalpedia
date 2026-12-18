-- Prove2me | solution 1 for CovariantLearning.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:19:42.003369+00:00
-- url     : https://prove2.me/submissions/94f1557e-0c1c-44b4-a859-18fbcd2aacf9

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

open CovariantLearning
open MeasureTheory Polynomial

noncomputable section

namespace L17

/-- Gaussian kernel `g(y) = exp(-y²/2 - i p y)`. -/
def gk (p : ℝ) (y : ℝ) : ℂ := Complex.exp (-(y : ℂ) ^ 2 / 2 - (p : ℂ) * y * Complex.I)

lemma norm_gk (p y : ℝ) : ‖gk p y‖ = Real.exp (-y ^ 2 / 2) := by
  unfold gk
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re, pow_two]

lemma continuous_gk (p : ℝ) : Continuous (gk p) := by
  unfold gk; fun_prop

lemma integrable_pow_gk (p : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ => (y : ℂ) ^ k * gk p y) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (k : ℝ))
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).norm
  refine h.mono' ?_ ?_
  · exact (by
      have := continuous_gk p
      fun_prop : Continuous fun y : ℝ => (y : ℂ) ^ k * gk p y).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun y => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, norm_gk, norm_mul, Real.rpow_natCast, norm_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply le_of_eq
    congr 2
    ring

lemma integrable_poly_gk (p : ℝ) (Q : ℂ[X]) :
    Integrable (fun y : ℝ => Q.eval (y : ℂ) * gk p y) := by
  induction Q using Polynomial.induction_on' with
  | add P R hP hR =>
    refine (hP.add hR).congr (Filter.Eventually.of_forall fun y => ?_)
    simp [add_mul]
  | monomial k c => simpa [mul_assoc] using (integrable_pow_gk p k).const_mul c

lemma aeval_shift_eq (x : ℝ) (q : ℤ[X]) (y : ℝ) :
    aeval ((x : ℂ) + y) q = ((q.map (Int.castRingHom ℂ)).comp (X + C (x : ℂ))).eval (y : ℂ) := by
  simp [Polynomial.eval_comp, aeval_def, eval₂_eq_eval_map, add_comm]

lemma integrable_aeval_gk (p x : ℝ) (q : ℤ[X]) :
    Integrable (fun y : ℝ => aeval ((x : ℂ) + y) q * gk p y) := by
  refine (integrable_poly_gk p ((q.map (Int.castRingHom ℂ)).comp (X + C (x : ℂ)))).congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [aeval_shift_eq]

lemma integrable_aeval_lin_gk (p x : ℝ) (q : ℤ[X]) (a b : ℂ) :
    Integrable (fun y : ℝ => aeval ((x : ℂ) + y) q * ((a * y + b) * gk p y)) := by
  refine (integrable_poly_gk p (((q.map (Int.castRingHom ℂ)).comp (X + C (x : ℂ))) *
    (C a * X + C b))).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [eval_mul, aeval_shift_eq, eval_add, eval_C, eval_X]
  ring

lemma hasDerivAt_gk (p y : ℝ) :
    HasDerivAt (gk p) ((-(y : ℂ) - p * Complex.I) * gk p y) y := by
  have h1 : HasDerivAt (fun z : ℂ => -z ^ 2 / 2 - (p : ℂ) * z * Complex.I)
      (-(y : ℂ) - p * Complex.I) (y : ℂ) := by
    have h := (((hasDerivAt_pow 2 (y : ℂ)).div_const 2).neg).sub
      (((hasDerivAt_id (y : ℂ)).const_mul (p : ℂ)).mul_const Complex.I)
    have e1 : (fun z : ℂ => -z ^ 2 / 2 - (p : ℂ) * z * Complex.I) =
        ((-fun x : ℂ => x ^ 2 / 2) - fun y : ℂ => (p : ℂ) * id y * Complex.I) := by
      funext z; simp only [Pi.sub_apply, Pi.neg_apply, id]; ring
    rw [e1]
    refine h.congr_deriv ?_
    rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring
  have h2 := (h1.cexp).comp_ofReal
  unfold gk
  convert h2 using 1
  ring

lemma hasDerivAt_aeval_shift (x : ℝ) (q : ℤ[X]) (y : ℝ) :
    HasDerivAt (fun y : ℝ => aeval ((x : ℂ) + y) q) (aeval ((x : ℂ) + y) (derivative q)) y := by
  have h1 : HasDerivAt (fun z : ℂ => aeval ((x : ℂ) + z) q)
      (aeval ((x : ℂ) + y) (derivative q)) (y : ℂ) := by
    have := (Polynomial.hasDerivAt_aeval q ((x : ℂ) + y)).comp (y : ℂ)
      ((hasDerivAt_id (y : ℂ)).const_add (x : ℂ))
    simp only [mul_one] at this
    exact this
  exact h1.comp_ofReal

/-- `I_n = ∫ He_n(x+y) exp(-y²/2 - ipy) dy`. -/
def In (p x : ℝ) (n : ℕ) : ℂ := ∫ y : ℝ, aeval ((x : ℂ) + y) (hermite n) * gk p y

lemma ibp (p x : ℝ) (q : ℤ[X]) :
    ∫ y : ℝ, aeval ((x : ℂ) + y) q * ((-(y : ℂ) - p * Complex.I) * gk p y) =
      -∫ y : ℝ, aeval ((x : ℂ) + y) (derivative q) * gk p y := by
  have h1 : Integrable (fun y : ℝ =>
      aeval ((x : ℂ) + y) q * ((-(y : ℂ) - p * Complex.I) * gk p y)) := by
    have := integrable_aeval_lin_gk p x q (-1) (-(p * Complex.I))
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only; ring
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y : ℝ => aeval ((x : ℂ) + y) q) (v := gk p)
    (u' := fun y : ℝ => aeval ((x : ℂ) + y) (derivative q))
    (v' := fun y : ℝ => (-(y : ℂ) - p * Complex.I) * gk p y)
    (fun y _ => hasDerivAt_aeval_shift x q y) (fun y _ => hasDerivAt_gk p y)
    h1 (integrable_aeval_gk p x (derivative q)) (integrable_aeval_gk p x q)

lemma In_succ (p x : ℝ) (n : ℕ) : In p x (n + 1) = ((x : ℂ) - p * Complex.I) * In p x n := by
  unfold In
  have e : ∀ y : ℝ, aeval ((x : ℂ) + y) (hermite (n + 1)) * gk p y =
      ((x : ℂ) - p * Complex.I) * (aeval ((x : ℂ) + y) (hermite n) * gk p y) -
      aeval ((x : ℂ) + y) (hermite n) * ((-(y : ℂ) - p * Complex.I) * gk p y) -
      aeval ((x : ℂ) + y) (derivative (hermite n)) * gk p y := by
    intro y
    rw [hermite_succ]
    simp only [map_sub, map_mul, aeval_X]
    ring
  simp_rw [e]
  have hA : Integrable (fun y : ℝ =>
      ((x : ℂ) - p * Complex.I) * (aeval ((x : ℂ) + y) (hermite n) * gk p y)) :=
    (integrable_aeval_gk p x _).const_mul _
  have hB : Integrable (fun y : ℝ =>
      aeval ((x : ℂ) + y) (hermite n) * ((-(y : ℂ) - p * Complex.I) * gk p y)) := by
    have := integrable_aeval_lin_gk p x (hermite n) (-1) (-(p * Complex.I))
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only; ring
  have hC := integrable_aeval_gk p x (derivative (hermite n))
  have hAB : Integrable (fun y : ℝ =>
      ((x : ℂ) - p * Complex.I) * (aeval ((x : ℂ) + y) (hermite n) * gk p y) -
      aeval ((x : ℂ) + y) (hermite n) * ((-(y : ℂ) - p * Complex.I) * gk p y)) := hA.sub hB
  rw [integral_sub hAB hC, integral_sub hA hB, integral_const_mul, ibp]
  ring

lemma integral_gk (p : ℝ) :
    ∫ y : ℝ, gk p y = (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(p : ℂ) ^ 2 / 2) := by
  have hb : (-(1 / 2 : ℂ)).re < 0 := by norm_num
  have h := integral_cexp_quadratic hb (-((p : ℂ) * Complex.I)) 0
  have e : ∀ y : ℝ, gk p y =
      Complex.exp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2 + (-((p : ℂ) * Complex.I)) * y + 0) := by
    intro y; unfold gk; congr 1; ring
  simp_rw [e, h]
  congr 1
  · rw [show (Real.pi : ℂ) / -(-(1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  · congr 1
    ring_nf
    rw [Complex.I_sq]
    ring

lemma In_zero (p x : ℝ) :
    In p x 0 = (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(p : ℂ) ^ 2 / 2) := by
  unfold In
  simp [hermite_zero, integral_gk]

lemma In_eq (p x : ℝ) (n : ℕ) :
    In p x n = (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(p : ℂ) ^ 2 / 2) *
      ((x : ℂ) - p * Complex.I) ^ n := by
  induction n with
  | zero => simp [In_zero]
  | succ n ih => rw [In_succ, ih]; ring

lemma cast_eval_map_int (q : ℤ[X]) (t : ℝ) :
    (((q.map (Int.castRingHom ℝ)).eval t : ℝ) : ℂ) = aeval (t : ℂ) q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial k c => simp

lemma pi_quarter_sq : Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4) = Real.sqrt Real.pi := by
  rw [← Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]; norm_num

lemma hermite_prod (n : ℕ) (x y : ℝ) :
    hermiteFn n ((x + y) / Real.sqrt 2) * hermiteFn 0 ((x - y) / Real.sqrt 2) =
      ((hermite n).map (Int.castRingHom ℝ)).eval (x + y) *
        (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) /
        (Real.sqrt Real.pi * Real.sqrt (n.factorial)) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold hermiteFn
  rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2]
  simp only [hermite_zero, Polynomial.map_C, eval_C, Nat.factorial_zero, Nat.cast_one,
    Real.sqrt_one, mul_one, map_one, one_mul, Polynomial.map_one, eval_one]
  have hexp : Real.exp (-((x + y) / Real.sqrt 2) ^ 2 / 2) *
      Real.exp (-((x - y) / Real.sqrt 2) ^ 2 / 2) = Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [div_pow, div_pow, h2sq]
    ring
  rw [← pi_quarter_sq]
  have hpi : 0 < Real.pi ^ ((1 : ℝ) / 4) := by positivity
  have hf : 0 < Real.sqrt (n.factorial) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  rw [← hexp]
  field_simp

lemma integrand_eq {N : ℕ} (χ : Fin (N + 1) → ℂ) (x p y : ℝ) :
    Complex.exp (-(p : ℂ) * y * Complex.I) * bsOutWave χ x y =
      ∑ n : Fin (N + 1), (χ n * (((Real.sqrt Real.pi * Real.sqrt ((n : ℕ).factorial) : ℝ) : ℂ)⁻¹ *
        (Real.exp (-x ^ 2 / 2) : ℂ))) * (aeval ((x : ℂ) + y) (hermite (n : ℕ)) * gk p y) := by
  unfold bsOutWave waveFn
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have h := congrArg (fun r : ℝ => (r : ℂ)) (hermite_prod (n : ℕ) x y)
  simp only [Complex.ofReal_mul, Complex.ofReal_div] at h
  have hg : gk p y = (Real.exp (-y ^ 2 / 2) : ℂ) * Complex.exp (-(p : ℂ) * y * Complex.I) := by
    unfold gk
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hg, show ((x : ℂ) + y) = ((x + y : ℝ) : ℂ) by push_cast; ring, ← cast_eval_map_int]
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    exact_mod_cast this.ne'
  have hf : ((Real.sqrt ((n : ℕ).factorial) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt ((n : ℕ).factorial) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)
    exact_mod_cast this.ne'
  calc Complex.exp (-(p : ℂ) * y * Complex.I) *
        (χ n * (hermiteFn (n : ℕ) ((x + y) / Real.sqrt 2) : ℂ) *
          (hermiteFn 0 ((x - y) / Real.sqrt 2) : ℂ))
      = Complex.exp (-(p : ℂ) * y * Complex.I) * χ n *
        ((hermiteFn (n : ℕ) ((x + y) / Real.sqrt 2) : ℂ) *
          (hermiteFn 0 ((x - y) / Real.sqrt 2) : ℂ)) := by ring
    _ = _ := by
      rw [h]
      push_cast
      field_simp

theorem part1 {N : ℕ} (χ : Fin (N + 1) → ℂ) (x p : ℝ) :
    hetK χ x p = ((Real.sqrt Real.pi : ℂ)⁻¹) * cohBraket ((x : ℂ) + p * Complex.I) χ := by
  unfold hetK
  simp_rw [integrand_eq]
  rw [integral_finsetSum _ (fun n _ => (integrable_aeval_gk p x _).const_mul _)]
  simp_rw [integral_const_mul]
  have hI : ∀ n : ℕ, ∫ y : ℝ, aeval ((x : ℂ) + y) (hermite n) * gk p y = In p x n := fun n => rfl
  simp_rw [hI, In_eq]
  unfold cohBraket cohAmp
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hE : (Real.exp (-x ^ 2 / 2) : ℂ) * Complex.exp (-(p : ℂ) ^ 2 / 2) =
      (Real.exp (-‖(x : ℂ) + p * Complex.I‖ ^ 2 / 2) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    rw [show -(x ^ 2 + p ^ 2) / 2 = -x ^ 2 / 2 + -p ^ 2 / 2 by ring, Real.exp_add]
    push_cast
    ring
  have hconj : star ((x : ℂ) + p * Complex.I) = (x : ℂ) - p * Complex.I := by
    simp [Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hst : star ((Real.exp (-‖(x : ℂ) + p * Complex.I‖ ^ 2 / 2) : ℂ) *
      ((x : ℂ) + p * Complex.I) ^ (n : ℕ) / (Real.sqrt ((n : ℕ).factorial) : ℂ)) =
      (Real.exp (-‖(x : ℂ) + p * Complex.I‖ ^ 2 / 2) : ℂ) *
      ((x : ℂ) - p * Complex.I) ^ (n : ℕ) / (Real.sqrt ((n : ℕ).factorial) : ℂ) := by
    rw [star_div₀, star_mul', star_pow, hconj, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal]
  rw [hst, ← hE]
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    exact_mod_cast this.ne'
  have h2pi : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast this.ne'
  have hf : ((Real.sqrt ((n : ℕ).factorial) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt ((n : ℕ).factorial) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)
    exact_mod_cast this.ne'
  push_cast
  field_simp

lemma mk_eq (z : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm z = (z.1 : ℂ) + z.2 * Complex.I := by
  rw [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]

theorem part2 {N : ℕ} (χ : Fin (N + 1) → ℂ) (A : Set ℂ) :
    ∫⁻ z : ℝ × ℝ in {z | (z.1 : ℂ) + z.2 * Complex.I ∈ A},
        ENNReal.ofReal (Complex.normSq (hetK χ z.1 z.2)) =
      ∫⁻ α : ℂ in A, ENNReal.ofReal (Complex.normSq (cohBraket α χ) / Real.pi) := by
  have hN : ∀ z : ℝ × ℝ, ENNReal.ofReal (Complex.normSq (hetK χ z.1 z.2)) =
      ENNReal.ofReal (Complex.normSq (cohBraket (Complex.measurableEquivRealProd.symm z) χ) /
        Real.pi) := by
    intro z
    rw [mk_eq, part1, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt Real.pi_pos.le]
    congr 1
    field_simp
  have hset : {z : ℝ × ℝ | (z.1 : ℂ) + z.2 * Complex.I ∈ A} =
      Complex.measurableEquivRealProd.symm ⁻¹' A := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_preimage, mk_eq]
  rw [hset]
  have := MeasurePreserving.setLIntegral_comp_preimage_emb
    (MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod)
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun α : ℂ => ENNReal.ofReal (Complex.normSq (cohBraket α χ) / Real.pi)) A
  rw [← this]
  congr 1
  funext z
  exact hN z

/-! ## Part 3: Gaussian moments on `ℂ` -/

lemma integrable_gauss_half : Integrable (fun α : ℂ => Real.exp (-‖α‖ ^ 2 / 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (1 / 2 : ℂ)) (by norm_num)
    0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun α => ?_)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, show (-(1 / 2 : ℂ)) * ((‖α‖ ^ 2 : ℝ) : ℂ) =
    ((-(1 / 2) * ‖α‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  ring

lemma pow_mul_exp_le (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    r ^ k * Real.exp (-r ^ 2) ≤ (1 + 2 ^ k * k.factorial) * Real.exp (-r ^ 2 / 2) := by
  have h1 : r ^ k ≤ 1 + r ^ (2 * k) := by
    rcases le_total r 1 with h | h
    · have : r ^ k ≤ 1 := pow_le_one₀ hr h
      have : 0 ≤ r ^ (2 * k) := by positivity
      linarith
    · have : r ^ k ≤ r ^ (2 * k) := pow_le_pow_right₀ h (by omega)
      linarith
  have h2 : r ^ (2 * k) ≤ 2 ^ k * k.factorial * Real.exp (r ^ 2 / 2) := by
    have := Real.pow_div_factorial_le_exp (x := r ^ 2 / 2) (by positivity) k
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    calc r ^ (2 * k) = (r ^ 2) ^ k := by rw [pow_mul]
      _ ≤ _ := by linarith
  have he : Real.exp (r ^ 2 / 2) * Real.exp (-r ^ 2) = Real.exp (-r ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-r ^ 2) ≤ Real.exp (-r ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg r]
  have hpos : 0 ≤ Real.exp (-r ^ 2) := (Real.exp_pos _).le
  calc r ^ k * Real.exp (-r ^ 2) ≤ (1 + 2 ^ k * k.factorial * Real.exp (r ^ 2 / 2)) *
        Real.exp (-r ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hpos; linarith
    _ = Real.exp (-r ^ 2) + 2 ^ k * k.factorial * Real.exp (-r ^ 2 / 2) := by
        rw [add_mul, one_mul, mul_assoc, he]
    _ ≤ _ := by linarith

def gm (m n : ℕ) (α : ℂ) : ℂ :=
  (Real.exp (-‖α‖ ^ 2) : ℂ) * (starRingEnd ℂ α) ^ m * α ^ n

lemma integrable_gm (m n : ℕ) : Integrable (gm m n) := by
  refine (integrable_gauss_half.const_mul (1 + 2 ^ (m + n) * (m + n).factorial)).mono' ?_ ?_
  · exact (by unfold gm; fun_prop : Continuous (gm m n)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun α => ?_)
    unfold gm
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_conj,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := pow_mul_exp_le (m + n) ‖α‖ (norm_nonneg _)
    calc Real.exp (-‖α‖ ^ 2) * ‖α‖ ^ m * ‖α‖ ^ n = ‖α‖ ^ (m + n) * Real.exp (-‖α‖ ^ 2) := by
          ring
      _ ≤ _ := this

lemma gm_polar (m n : ℕ) (p : ℝ × ℝ) (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :
    p.1 • gm m n (Complex.polarCoord.symm p) =
      ((p.1 ^ (m + n + 1) * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
        Complex.exp (((n : ℂ) - m) * Complex.I * p.2) := by
  obtain ⟨r, θ⟩ := p
  have hr : 0 < r := hp.1
  unfold gm
  rw [Complex.norm_polarCoord_symm, abs_of_pos hr, Complex.polarCoord_symm_apply]
  have hu : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only
  rw [hu, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    Complex.real_smul]
  have : Complex.exp (((n : ℂ) - m) * Complex.I * θ) =
      Complex.exp (m * (θ * -Complex.I)) * Complex.exp (n * (θ * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [this]
  push_cast
  ring

lemma angular_zero (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * Complex.I * θ) = 0 := by
  have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_exp_mul_complex hc]
  have h1 : Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℝ)) = (-1) ^ k := by
    rw [show (k : ℂ) * Complex.I * (Real.pi : ℝ) = k * (Real.pi * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have h2 : Complex.exp ((k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) = (-1) ^ k := by
    rw [show (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) = (-k : ℤ) * (Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow,
      inv_neg, inv_one]
  rw [h1, h2, sub_self, zero_div]

lemma angular_one :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((0 : ℂ) * Complex.I * θ) =
      (2 * Real.pi : ℂ) := by
  simp only [zero_mul, Complex.exp_zero]
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by
    linarith [Real.pi_pos])]
  simp only [Complex.real_smul, mul_one]
  push_cast; ring

lemma radial (n : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (n + n + 1) * Real.exp (-r ^ 2) = (n.factorial : ℝ) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((n + n + 1 : ℕ) : ℝ)) (b := 1)
    (by norm_num) (by have := (Nat.cast_nonneg (α := ℝ) (n + n + 1)); linarith) (by norm_num)
  have e : ∀ r : ℝ, r ^ ((n + n + 1 : ℕ) : ℝ) * Real.exp (-1 * r ^ (2 : ℝ)) =
      r ^ (n + n + 1) * Real.exp (-r ^ 2) := by
    intro r
    rw [Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring_nf
  simp_rw [e] at h
  rw [h, Real.one_rpow, one_mul]
  have : (((n + n + 1 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 := by push_cast; ring
  rw [this, Real.Gamma_nat_eq_factorial]
  ring

lemma integral_gm (m n : ℕ) :
    ∫ α : ℂ, gm m n α = if m = n then ((Real.pi * n.factorial : ℝ) : ℂ) else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (gm_polar m n),
    Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => ((r ^ (m + n + 1) * Real.exp (-r ^ 2) : ℝ) : ℂ))
      (fun θ : ℝ => Complex.exp (((n : ℂ) - m) * Complex.I * θ))]
  split_ifs with hmn
  · subst hmn
    rw [sub_self, angular_one, integral_complex_ofReal, radial]
    push_cast; ring
  · have hk : ((n : ℤ) - m) ≠ 0 := by omega
    have := angular_zero ((n : ℤ) - m) hk
    push_cast at this
    rw [this, mul_zero]

/-- Coefficients of the double sum. -/
def cc {N : ℕ} (χ : Fin (N + 1) → ℂ) (m n : Fin (N + 1)) : ℂ :=
  χ m * (starRingEnd ℂ) (χ n) /
    (((Real.pi * Real.sqrt ((m : ℕ).factorial) * Real.sqrt ((n : ℕ).factorial)) : ℝ) : ℂ)

lemma normSq_coh_eq {N : ℕ} (χ : Fin (N + 1) → ℂ) (α : ℂ) :
    ((Complex.normSq (cohBraket α χ) / Real.pi : ℝ) : ℂ) =
      ∑ m : Fin (N + 1), ∑ n : Fin (N + 1), cc χ m n * gm m n α := by
  rw [Complex.ofReal_div, ← Complex.mul_conj, cohBraket, map_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  unfold cohAmp gm cc
  simp only [map_mul, map_div₀, map_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  have he : (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) =
      (Real.exp (-‖α‖ ^ 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [← he]
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hm : ((Real.sqrt ((m : ℕ).factorial) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt ((m : ℕ).factorial) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)
    exact_mod_cast this.ne'
  have hn : ((Real.sqrt ((n : ℕ).factorial) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt ((n : ℕ).factorial) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)
    exact_mod_cast this.ne'
  push_cast
  field_simp

lemma integrable_dsum {N : ℕ} (χ : Fin (N + 1) → ℂ) :
    Integrable (fun α : ℂ => ∑ m : Fin (N + 1), ∑ n : Fin (N + 1), cc χ m n * gm m n α) :=
  integrable_finsetSum _ (fun m _ => integrable_finsetSum _
    (fun n _ => (integrable_gm m n).const_mul _))

lemma cc_diag {N : ℕ} (χ : Fin (N + 1) → ℂ) (m : Fin (N + 1)) :
    cc χ m m * ((Real.pi * ((m : ℕ).factorial : ℝ) : ℝ) : ℂ) = (Complex.normSq (χ m) : ℂ) := by
  unfold cc
  rw [Complex.mul_conj, mul_assoc Real.pi, Real.mul_self_sqrt (by positivity),
    ← Complex.ofReal_div, ← Complex.ofReal_mul]
  congr 1
  have : (0 : ℝ) < (m : ℕ).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

theorem part3 {N : ℕ} (χ : Fin (N + 1) → ℂ) :
    ∫⁻ α : ℂ, ENNReal.ofReal (Complex.normSq (cohBraket α χ) / Real.pi) =
      ENNReal.ofReal (∑ n, Complex.normSq (χ n)) := by
  have hf_int : Integrable (fun α : ℂ => Complex.normSq (cohBraket α χ) / Real.pi) := by
    have := (integrable_dsum χ).re
    refine this.congr (Filter.Eventually.of_forall fun α => ?_)
    simp only
    rw [← normSq_coh_eq]
    simp
  have hint : ∫ α : ℂ, Complex.normSq (cohBraket α χ) / Real.pi = ∑ n, Complex.normSq (χ n) := by
    have h2 : ∫ α : ℂ, ((Complex.normSq (cohBraket α χ) / Real.pi : ℝ) : ℂ) =
        ((∑ n, Complex.normSq (χ n) : ℝ) : ℂ) := by
      simp_rw [normSq_coh_eq]
      have hsum : ∀ m ∈ (Finset.univ : Finset (Fin (N + 1))),
          Integrable (fun α : ℂ => ∑ n : Fin (N + 1), cc χ m n * gm m n α) :=
        fun m _ => integrable_finsetSum _ (fun n _ => (integrable_gm m n).const_mul _)
      rw [integral_finsetSum _ hsum]
      have hin : ∀ m : Fin (N + 1), ∫ α : ℂ, ∑ n : Fin (N + 1), cc χ m n * gm m n α =
          ∑ n : Fin (N + 1), cc χ m n * ∫ α : ℂ, gm m n α := by
        intro m
        have hs : ∀ n ∈ (Finset.univ : Finset (Fin (N + 1))),
            Integrable (fun α : ℂ => cc χ m n * gm m n α) :=
          fun n _ => (integrable_gm m n).const_mul _
        rw [integral_finsetSum _ hs]
        simp_rw [integral_const_mul]
      simp_rw [hin, integral_gm, Fin.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, cc_diag]
      push_cast
      rfl
    have h1 := integral_complex_ofReal (μ := (volume : Measure ℂ))
      (f := fun α : ℂ => Complex.normSq (cohBraket α χ) / Real.pi)
    rw [h2] at h1
    exact_mod_cast h1.symm
  rw [← hint]
  exact (ofReal_integral_eq_lintegral_ofReal hf_int
    (Filter.Eventually.of_forall fun α =>
      div_nonneg (Complex.normSq_nonneg _) Real.pi_pos.le)).symm

end L17

open L17 in
/-- **Lemma 17** (heterodyne measurement amplitude [LR09]), arXiv:2609.39280v1, p. 43. -/
theorem solution :
    (∀ (N : ℕ) (χ : Fin (N + 1) → ℂ) (x p : ℝ),
      hetK χ x p = ((Real.sqrt Real.pi : ℂ)⁻¹) * cohBraket ((x : ℂ) + p * Complex.I) χ) ∧
    (∀ (N : ℕ) (χ : Fin (N + 1) → ℂ) (A : Set ℂ), MeasurableSet A →
      ∫⁻ z : ℝ × ℝ in {z | (z.1 : ℂ) + z.2 * Complex.I ∈ A},
          ENNReal.ofReal (Complex.normSq (hetK χ z.1 z.2)) =
        ∫⁻ α : ℂ in A, ENNReal.ofReal (Complex.normSq (cohBraket α χ) / Real.pi)) ∧
    (∀ (N : ℕ) (χ : Fin (N + 1) → ℂ),
      ∫⁻ α : ℂ, ENNReal.ofReal (Complex.normSq (cohBraket α χ) / Real.pi) =
        ENNReal.ofReal (∑ n, Complex.normSq (χ n))) :=
  ⟨fun _ χ x p => part1 χ x p, fun _ χ A _ => part2 χ A, fun _ χ => part3 χ⟩
