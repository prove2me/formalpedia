-- Prove2me | solution 1 for SymBoolFunc.integral_defect
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:49.469713+00:00
-- url     : https://prove2.me/submissions/9fe9c784-0e86-4350-a05a-873f9a4eb257

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem map_twoSidedRecurrence_value {S : Type*} [CommRing S] (f : R →+* S)
    (y : ℤ → R) (P : R[X]) (k : ℤ) :
    f (P.sum (fun j a ↦ y (k + j) * a)) =
      (P.map f).sum (fun j a ↦ f (y (k + j)) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Polynomial.sum_fin (fun j a ↦ f (y (k + j)) * a) (fun _ ↦ mul_zero _)
      (degree_map_le.trans_lt hd)]
  simp only [map_sum, map_mul, coeff_map]

/-- Changing coefficient rings preserves a two-sided polynomial recurrence. -/
theorem TwoSidedPolynomialRecurrence.map {S : Type*} [CommRing S] {y : ℤ → R}
    {P : R[X]} (hy : TwoSidedPolynomialRecurrence y P) (f : R →+* S) :
    TwoSidedPolynomialRecurrence (fun k ↦ f (y k)) (P.map f) := by
  intro k
  rw [← map_twoSidedRecurrence_value, hy k, map_zero]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

theorem TwoSidedPolynomialRecurrence.mul_left {P : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (Q : K[X]) :
    TwoSidedPolynomialRecurrence y (Q * P) := by
  rw [twoSidedPolynomialRecurrence_iff_aeval] at hy ⊢
  rw [map_mul, Module.End.mul_apply, hy, map_zero]

theorem TwoSidedPolynomialRecurrence.of_dvd {P Q : K[X]} {y : ℤ → K}
    (hy : TwoSidedPolynomialRecurrence y P) (hPQ : P ∣ Q) :
    TwoSidedPolynomialRecurrence y Q := by
  obtain ⟨A, rfl⟩ := hPQ
  simpa only [mul_comm P A] using hy.mul_left A

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A polynomial of degree below `d` annihilating `y` vanishes if some `d × d` Hankel matrix of
`y` is nonsingular. -/
theorem eq_zero_of_twoSidedHankel_det_ne_zero {y : ℤ → K} {R : K[X]} {k : ℤ} {d : ℕ}
    (hdet : (twoSidedHankel y k d).det ≠ 0) (hR : TwoSidedPolynomialRecurrence y R)
    (hRd : R.degree < d) : R = 0 := by
  classical
  let g : Fin d → K := fun j ↦ R.coeff j.val
  have hg : (twoSidedHankel y k d).mulVec g = 0 := by
    funext i
    have h := hR (k + i)
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + i + j) * a) (fun _ ↦ mul_zero _) hRd] at h
    simp only [Matrix.mulVec, dotProduct, twoSidedHankel, Matrix.of_apply, Pi.zero_apply, g]
    rw [← h]
  have hg0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hg
  ext j
  by_cases hj : j < d
  · have := congrFun hg0 ⟨j, hj⟩
    simpa [g] using this
  · rw [coeff_eq_zero_of_degree_lt (hRd.trans_le (by exact_mod_cast not_lt.mp hj)),
      coeff_zero]

/-- Minimality is preserved by an extension of the coefficient field. -/
theorem IsMinimalPolynomial.map {L : Type*} [Field L] (φ : K →+* L) {y : ℤ → K} {P : K[X]}
    (h : IsMinimalPolynomial y P) : IsMinimalPolynomial (fun k ↦ φ (y k)) (P.map φ) := by
  classical
  have hPm : (P.map φ).Monic := h.1.map φ
  refine ⟨hPm, h.2.1.map φ, ?_⟩
  intro Q hQ
  by_cases hd : P.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero h.1 hd, Polynomial.map_one]; exact one_dvd _
  have hdeg : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective φ.injective P
  have hRrec : TwoSidedPolynomialRecurrence (fun k ↦ φ (y k)) (Q %ₘ P.map φ) := by
    have hsplit := modByMonic_add_div Q (P.map φ)
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ ⊢
    have hP' := twoSidedPolynomialRecurrence_iff_aeval.mp (h.2.1.map φ)
    rw [← hsplit, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply] at hQ
    have hcomm : aeval sequenceShift (P.map φ) (aeval sequenceShift (Q /ₘ P.map φ)
        (fun k ↦ φ (y k))) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hP',
        map_zero]
    rw [hcomm, add_zero] at hQ
    exact hQ
  have hdet : (twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree).det ≠ 0 := by
    have h0 := twoSidedHankel_det_ne_zero h (Nat.one_le_iff_ne_zero.mpr hd) 0
    have hmap : twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree =
        (twoSidedHankel y 0 P.natDegree).map φ := by
      ext i j; simp [twoSidedHankel]
    have := RingHom.map_det φ (twoSidedHankel y 0 P.natDegree)
    rw [hmap, show (twoSidedHankel y 0 P.natDegree).map φ =
      φ.mapMatrix (twoSidedHankel y 0 P.natDegree) from rfl, ← this]
    exact (map_ne_zero φ).mpr h0
  have hR0 := eq_zero_of_twoSidedHankel_det_ne_zero hdet hRrec
    (by rw [← hdeg]; exact (degree_modByMonic_lt Q hPm).trans_le degree_le_natDegree)
  exact (modByMonic_eq_zero_iff_dvd hPm).mp hR0

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.minimal_complex (C : CentralData S) : IsMinimalPolynomial C.yc C.Pc := by
  have := C.minimal.map (algebraMap ℚ ℂ)
  have h1 : C.yc = fun k ↦ algebraMap ℚ ℂ (C.y k) := by
    funext k; simp [CentralData.yc]
  rw [h1]; exact this

theorem ShortAnnihilator.annihilates {C : CentralData S} (A : ShortAnnihilator C) :
    TwoSidedPolynomialRecurrence C.yc A.Ac := by
  apply C.minimal_complex.2.1.of_dvd
  have e : A.Ac = (A.A.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map, ShortAnnihilator.Ac]; congr 1
  rw [e]; exact Polynomial.map_dvd _ A.dvd

/-- The value of `(A(S) w)_k` as a finite sum. -/
theorem aeval_shift_eq_sum (A : ℂ[X]) (w : ℤ → ℂ) (k : ℤ) :
    aeval sequenceShift A w k = ∑ i ∈ range (A.natDegree + 1), A.coeff i * w (k + i) := by
  rw [aeval_sequenceShift_apply, Polynomial.sum_over_range]
  · apply sum_congr rfl; intro i _; ring
  · intro i; simp

/-- Corollary `cor:integral-defect`: under (W) and (D), `A₀ 𝔢 = (A(S) Z)_t` is a nonzero
integer (for large `Λ`, so that `t + i ∈ I` for `1 ≤ i ≤ d_A`). -/
theorem integral_defect__sol :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C) (_ : W.HasDefect) (A : ShortAnnihilator C),
      ∃ m : ℤ, m ≠ 0 ∧ (A.A.coeff 0 : ℂ) * W.e = m ∧
        (m : ℂ) = ∑ i ∈ range (A.A.natDegree + 1), (A.A.coeff i : ℂ) * S.Z (W.t + i) := by
  have hc1 : 0 < cOne := by unfold cOne; positivity
  filter_upwards [eventually_ge_atTop (max 1 (3 * CDeg / cOne))] with Λs hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : 3 * CDeg / cOne ≤ Λs := le_trans (le_max_right _ _) hΛ
  filter_upwards [eventually_scale_comparison hΛ1] with n hsc
  obtain ⟨hM2, _, _, hΛlo, _, _⟩ := hsc
  intro S C W hD A
  have hℓ1 := ellOf_gt_one n
  -- `d_A < 2d < u`
  have hdA : A.A.natDegree + 1 < W.u := by
    have hdeg := C.degree_le
    have hlong := W.long
    have hu : uZero Λs n = cOne * scaleLam Λs n * (scaleM Λs n : ℝ) ^ 2 * ellOf n := by
      unfold uZero
      rw [show scaleR Λs n = scaleLam Λs n * ellOf n by
        rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp]
      ring
    have hΛd : 3 * CDeg ≤ cOne * Λs := by rw [div_le_iff₀ hc1] at hΛ2; linarith
    have hM0 : (0 : ℝ) ≤ (scaleM Λs n : ℝ) ^ 2 * ellOf n := by positivity
    have h1 : (3 * C.P.natDegree : ℝ) ≤ uZero Λs n := by
      rw [hu]
      calc (3 * C.P.natDegree : ℝ) ≤ 3 * (CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n) := by linarith
        _ = 3 * CDeg * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by ring
        _ ≤ cOne * Λs * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ ≤ cOne * scaleLam Λs n * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ = _ := by ring
    have h2 : (3 * C.P.natDegree : ℝ) ≤ (W.u : ℝ) - 1 := h1.trans hlong
    have h3 := A.natDegree_lt
    unfold CentralData.d at h3
    have : 3 * C.P.natDegree + 1 ≤ W.u := by
      exact_mod_cast (by linarith : (3 * C.P.natDegree + 1 : ℝ) ≤ W.u)
    omega
  set m : ℤ := ∑ i ∈ range (A.A.natDegree + 1), A.A.coeff i * signWord S.F (W.t + i) with hm
  have hmC : (m : ℂ) = ∑ i ∈ range (A.A.natDegree + 1), (A.A.coeff i : ℂ) * S.Z (W.t + i) := by
    rw [hm]; push_cast; rfl
  have hrec := A.annihilates
  have hzero : ∑ i ∈ range (A.A.natDegree + 1), (A.A.coeff i : ℂ) * C.yc (W.t + i) = 0 := by
    have := hrec (W.t : ℤ)
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hrec
    have h := congrFun hrec W.t
    rw [aeval_shift_eq_sum] at h
    simp only [ShortAnnihilator.Ac, coeff_map, eq_intCast, natDegree_map_eq_of_injective
      (RingHom.injective_int (Int.castRingHom ℂ))] at h
    exact h
  have he : (A.A.coeff 0 : ℂ) * W.e = m := by
    rw [hmC, WorkingBlock.e, ← sub_zero (∑ i ∈ range (A.A.natDegree + 1), _), ← hzero,
      ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp only [Nat.cast_zero, add_zero, zero_add]; ring
    · intro i hi
      have hi' : i + 1 < W.u := by have := mem_range.mp hi; omega
      rw [W.agree (W.t + (i + 1 : ℕ)) (by push_cast; omega) (by
        have h2t := W.two_t_lt; unfold WorkingBlock.u at hi'; push_cast; omega)]
      ring
  refine ⟨m, ?_, he, hmC⟩
  intro h0
  rw [h0, Int.cast_zero, mul_eq_zero] at he
  rcases he with h | h
  · exact A.coeff_zero_ne (by exact_mod_cast h)
  · exact hD (by rw [WorkingBlock.e, sub_eq_zero] at h; exact h.symm)

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.integral_defect__sol := @SymBoolFunc.integral_defect__sol
