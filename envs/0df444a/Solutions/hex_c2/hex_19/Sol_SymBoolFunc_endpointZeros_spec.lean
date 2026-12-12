-- Prove2me | solution 1 for SymBoolFunc.endpointZeros_spec
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:51:00.641285+00:00
-- url     : https://prove2.me/submissions/b79662ea-30ce-4ca9-895c-4db7b0450b7e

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
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Theorems.hex_7f.hex_e3.Thm_SymBoolFunc_tanh_lipschitz_near_zero
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace SymBoolFunc

open Complex
open scoped Real

theorem neg_exp_rootZeta {lam : ℂ} (h : lam ≠ 0) : -Complex.exp (rootZeta lam) = lam := by
  rw [rootZeta, Complex.exp_log (neg_ne_zero.mpr h), neg_neg]

theorem rootDrift_eq (lam : ℂ) : rootDrift lam = |(rootZeta lam).re| := by
  rw [rootDrift, rootZeta, Complex.log_re, norm_neg]

theorem rootAngle_eq (lam : ℂ) : rootAngle lam = |(rootZeta lam).im| := by
  rw [rootAngle, rootZeta, Complex.log_im]

theorem tanh_half_eq {ζ : ℂ} (h : Complex.exp ζ + 1 ≠ 0) :
    Complex.tanh (ζ / 2) = (Complex.exp ζ - 1) / (Complex.exp ζ + 1) := by
  have he : Complex.exp ζ = Complex.exp (ζ / 2) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hc : Complex.cosh (ζ / 2) ≠ 0 := by
    rw [Complex.cosh]
    intro hc
    apply h
    have h2 : Complex.exp (ζ / 2) + Complex.exp (-(ζ / 2)) = 0 := by
      linear_combination 2 * hc
    rw [he]
    have : Complex.exp (-(ζ / 2)) * Complex.exp (ζ / 2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination Complex.exp (ζ / 2) * h2 - this
  rw [Complex.tanh_eq_sinh_div_cosh, div_eq_div_iff hc h, Complex.sinh, Complex.cosh, he]
  have : Complex.exp (-(ζ / 2)) * Complex.exp (ζ / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (-Complex.exp (ζ / 2)) * this

theorem normSq_exp_add_one (ζ : ℂ) :
    Complex.normSq (Complex.exp ζ + 1) =
      Real.exp ζ.re * (2 * (Real.cosh ζ.re + Real.cos ζ.im)) := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.exp_re, Complex.exp_im, Complex.one_re,
    Complex.one_im, add_zero, Real.cosh_eq]
  have h := Real.sin_sq_add_cos_sq ζ.im
  have he : Real.exp ζ.re * Real.exp (-ζ.re) = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp ζ.re ^ 2 * h - he

theorem normSq_exp_sub_one (ζ : ℂ) :
    Complex.normSq (Complex.exp ζ - 1) =
      Real.exp ζ.re * (2 * (Real.cosh ζ.re - Real.cos ζ.im)) := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im, Complex.one_re,
    Complex.one_im, sub_zero, Real.cosh_eq]
  have h := Real.sin_sq_add_cos_sq ζ.im
  have he : Real.exp ζ.re * Real.exp (-ζ.re) = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp ζ.re ^ 2 * h - he

theorem norm_exp_sub_two_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1 + x)‖ ≤ 3 / 4 * ‖x‖ ^ 2 := by
  have h := Complex.exp_bound hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_one,
    Nat.factorial_one, div_one, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat,
    Nat.factorial_two, mul_inv_rev] at h
  calc _ = ‖Complex.exp x - (1 + x)‖ := rfl
    _ ≤ ‖x‖ ^ 2 * (3 * (2⁻¹ * 2⁻¹)) := by convert h using 2
    _ = 3 / 4 * ‖x‖ ^ 2 := by ring

theorem norm_exp_sub_three_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1 + x + x ^ 2 / 2)‖ ≤ 2 / 9 * ‖x‖ ^ 3 := by
  have h := Complex.exp_bound hx (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_one,
    Nat.succ_eq_add_one, zero_add, mul_one, div_one, Nat.reduceAdd, Nat.cast_ofNat, Nat.reduceMul,
    mul_inv_rev] at h
  calc _ ≤ ‖x‖ ^ 3 * (4 * ((2 : ℝ) * 3)⁻¹ * 3⁻¹) := by convert h using 2; ring
    _ = 2 / 9 * ‖x‖ ^ 3 := by ring

theorem norm_sinh_sub_self_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sinh w - w‖ ≤ 2 / 9 * ‖w‖ ^ 3 := by
  have h1 := norm_exp_sub_three_le hw
  have h2 := norm_exp_sub_three_le (x := -w) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have he : Complex.sinh w - w =
      ((Complex.exp w - (1 + w + w ^ 2 / 2)) -
        (Complex.exp (-w) - (1 + -w + (-w) ^ 2 / 2))) / 2 := by
    rw [Complex.sinh]; ring
  rw [he, norm_div, Complex.norm_two]
  calc _ ≤ (‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ +
        ‖Complex.exp (-w) - (1 + -w + (-w) ^ 2 / 2)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (2 / 9 * ‖w‖ ^ 3 + 2 / 9 * ‖w‖ ^ 3) / 2 := by gcongr
    _ = 2 / 9 * ‖w‖ ^ 3 := by ring

theorem norm_cosh_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.cosh w - 1‖ ≤ 3 / 4 * ‖w‖ ^ 2 := by
  have h1 := norm_exp_sub_two_le hw
  have h2 := norm_exp_sub_two_le (x := -w) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have he : Complex.cosh w - 1 =
      ((Complex.exp w - (1 + w)) + (Complex.exp (-w) - (1 + -w))) / 2 := by
    rw [Complex.cosh]; ring
  rw [he, norm_div, Complex.norm_two]
  calc _ ≤ (‖Complex.exp w - (1 + w)‖ + ‖Complex.exp (-w) - (1 + -w)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (3 / 4 * ‖w‖ ^ 2 + 3 / 4 * ‖w‖ ^ 2) / 2 := by gcongr
    _ = 3 / 4 * ‖w‖ ^ 2 := by ring

/-- Lemma `lem:coordinates-near-minus-one`(b), first claim (in the form used later):
`|tanh w| ≤ |w|(1 + |w|²)` for `|w| ≤ 1/8`. -/
theorem norm_tanh_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 8) : ‖Complex.tanh w‖ ≤ ‖w‖ * (1 + ‖w‖ ^ 2) := by
  set r := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hc := norm_cosh_sub_one_le (hw.trans (by norm_num))
  have hs := norm_sinh_sub_self_le (hw.trans (by norm_num))
  have hC : 1 - 3 / 4 * r ^ 2 ≤ ‖Complex.cosh w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (Complex.cosh w)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hS : ‖Complex.sinh w‖ ≤ r + 2 / 9 * r ^ 3 := by
    have := norm_le_norm_add_norm_sub' (Complex.sinh w) w
    linarith
  have hpos : 0 < 1 - 3 / 4 * r ^ 2 := by nlinarith
  rw [Complex.tanh_eq_sinh_div_cosh, norm_div, div_le_iff₀ (hpos.trans_le hC)]
  calc ‖Complex.sinh w‖ ≤ r + 2 / 9 * r ^ 3 := hS
    _ ≤ r * (1 + r ^ 2) * (1 - 3 / 4 * r ^ 2) := by
        have h1 : 0 ≤ 1 / 36 - 3 / 4 * r ^ 2 := by nlinarith
        have h2 : 0 ≤ r ^ 3 := by positivity
        nlinarith [mul_nonneg h2 h1]
    _ ≤ r * (1 + r ^ 2) * ‖Complex.cosh w‖ := by gcongr

/-- Equation `eq:coordinate-tanh`: `x_λ = -n tanh(ζ/2)` for `λ = -e^ζ ≠ 1`. -/
theorem xCoord_neg_exp (n : ℕ) {ζ : ℂ} (h : -Complex.exp ζ ≠ 1) :
    xCoord n (-Complex.exp ζ) = -(n : ℂ) * Complex.tanh (ζ / 2) := by
  have h1 : Complex.exp ζ + 1 ≠ 0 := by
    intro h'; apply h; linear_combination -h'
  have h2 : (1 : ℂ) - -Complex.exp ζ ≠ 0 := by rw [sub_neg_eq_add, add_comm]; exact h1
  rw [tanh_half_eq h1, xCoord]
  field_simp
  ring

/-- Lemma `lem:coordinates-near-minus-one`(b), second claim. -/
theorem norm_tanh_half_sq {ζ : ℂ} (h : -Complex.exp ζ ≠ 1) :
    ‖Complex.tanh (ζ / 2)‖ ^ 2 =
      (Real.cosh ζ.re - Real.cos ζ.im) / (Real.cosh ζ.re + Real.cos ζ.im) := by
  have h1 : Complex.exp ζ + 1 ≠ 0 := by
    intro h'; apply h; linear_combination -h'
  rw [tanh_half_eq h1, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, normSq_exp_sub_one,
    normSq_exp_add_one]
  have he : 0 < Real.exp ζ.re := Real.exp_pos _
  rw [mul_div_mul_left _ _ he.ne']
  field_simp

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

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A monic complex polynomial is the product of `(X - a)^{m_a}` over its distinct roots. -/
theorem monic_eq_prod_roots_pow {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_congr rfl
  intro a _
  rw [count_roots]

theorem rootPart_eq_filter {P : ℂ[X]} (hP : P ≠ 0) (Z : Finset ℂ) :
    rootPart P Z =
      ∏ a ∈ P.roots.toFinset.filter (· ∈ Z), (X - C a) ^ P.rootMultiplicity a := by
  classical
  rw [rootPart]
  symm
  apply Finset.prod_subset
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a haZ ha
    have hnot : ¬ P.IsRoot a := by
      intro hr; apply ha
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr), haZ⟩
    rw [rootMultiplicity_eq_zero hnot, pow_zero]

theorem monic_eq_rootPart_mul_rootCompl {P : ℂ[X]} (hP : P.Monic) (Z : Finset ℂ) :
    P = rootPart P Z * rootCompl P Z := by
  classical
  rw [rootPart_eq_filter hP.ne_zero, rootCompl, Finset.sdiff_eq_filter,
    Finset.prod_filter_mul_prod_filter_not]
  exact monic_eq_prod_roots_pow hP

theorem monic_rootPart (P : ℂ[X]) (Z : Finset ℂ) : (rootPart P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

theorem shift_eq_zero {w : ℤ → K} (h : sequenceShift w = 0) : w = 0 := by
  funext k
  have := congrFun h (k - 1)
  simpa [sequenceShift] using this

/-- The minimal polynomial of a two-sided sequence does not vanish at zero. -/
theorem IsMinimalPolynomial.coeff_zero_ne_zero {y : ℤ → K} {P : K[X]}
    (hP : IsMinimalPolynomial y P) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ : X ∣ P := X_dvd_iff.mpr h0
  have hQrec : TwoSidedPolynomialRecurrence y Q := by
    have hy := twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1
    rw [hQ, map_mul, Module.End.mul_apply, aeval_X] at hy
    exact twoSidedPolynomialRecurrence_iff_aeval.mpr (shift_eq_zero hy)
  have hdvd := hP.2.2 Q hQrec
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.1.ne_zero hQ
  have hle := natDegree_le_of_dvd hdvd hQ0
  rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hle
  omega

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

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem CentralData.Pc_eval_zero_ne (C : CentralData S) : C.Pc.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact C.minimal_complex.coeff_zero_ne_zero

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mem_retained {a : ℂ} : a ∈ F.retained ↔ a ∈ C.Pc.roots ∧ rootDrift a ≤ η := by
  simp [FilterData.retained]

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped Real Interval ComplexConjugate

theorem mem_roots_rootPart {P : ℂ[X]} (hP : P.Monic) {Z : Finset ℂ} {b : ℂ}
    (hb : b ∈ (rootPart P Z).roots) : b ∈ Z ∧ b ∈ P.roots := by
  have hne := (monic_rootPart P Z).ne_zero
  have hroot := (mem_roots hne).mp hb
  refine ⟨?_, Multiset.mem_of_le (roots.le_of_dvd hP.ne_zero
    (Dvd.intro _ (monic_eq_rootPart_mul_rootCompl hP Z).symm)) hb⟩
  rw [IsRoot, rootPart, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨a, ha, h0⟩ := hroot
  rw [eval_pow, eval_sub, eval_X, eval_C] at h0
  have := eq_zero_of_pow_eq_zero h0
  rwa [sub_eq_zero.mp this]

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

/-- A root of drift at most `η` and angle at most `θ₀` (with `η + θ₀ ≤ 1/5`) has coordinate with
`|Re x_λ| ≤ 0.52 n η`. -/
theorem abs_re_xCoord_le {n : ℕ} {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) {η θ₀ : ℝ}
    (hη : rootDrift lam ≤ η) (hθ : rootAngle lam ≤ θ₀) (hsum : η + θ₀ ≤ 1 / 5) :
    |(xCoord n lam).re| ≤ 0.52 * n * η := by
  set ζ := rootZeta lam with hζ
  have hlam : -Complex.exp ζ = lam := neg_exp_rootZeta h0
  have hρ : |ζ.re| ≤ η := by rw [← rootDrift_eq]; exact hη
  have hθ' : |ζ.im| ≤ θ₀ := by rw [← rootAngle_eq]; exact hθ
  have hnorm : ‖ζ‖ ≤ 1 / 5 := by
    refine (Complex.norm_le_abs_re_add_abs_im ζ).trans ?_; linarith
  set ζ₂ : ℂ := (ζ.im : ℂ) * Complex.I with hζ₂
  have hnorm₂ : ‖ζ₂‖ ≤ 1 / 5 := by
    rw [hζ₂, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have : 0 ≤ |ζ.re| := abs_nonneg _
    linarith
  have hdiff : ζ - ζ₂ = (ζ.re : ℂ) := by
    rw [hζ₂]; apply Complex.ext <;> simp
  obtain ⟨-, hL⟩ := tanh_lipschitz_near_zero n hnorm hnorm₂
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs] at hL
  have htan : (Complex.tan ((ζ.im : ℂ) / 2)).im = 0 := by
    rw [show ((ζ.im : ℂ) / 2) = ((ζ.im / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_tan,
      Complex.ofReal_im]
  have hre₂ : ((n : ℂ) * Complex.tanh (ζ₂ / 2)).re = 0 := by
    rw [hζ₂, mul_div_right_comm, Complex.tanh_mul_I]
    simp [htan]
  rw [← hlam, xCoord_neg_exp n (by rw [hlam]; exact h1)]
  have : ((-(n : ℂ)) * Complex.tanh (ζ / 2)).re =
      -(((n : ℂ) * Complex.tanh (ζ / 2) - n * Complex.tanh (ζ₂ / 2)).re) := by
    rw [Complex.sub_re, hre₂]; simp
  rw [this, abs_neg]
  refine (Complex.abs_re_le_norm _).trans (hL.trans ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- The coordinate of a root of drift at most `η` and angle at most `θ₀`, `η + θ₀ ≤ 1/4`. -/
theorem norm_xCoord_le {n : ℕ} {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) {η θ₀ : ℝ}
    (hη : rootDrift lam ≤ η) (hθ : rootAngle lam ≤ θ₀) (hsum : η + θ₀ ≤ 1 / 4) :
    ‖xCoord n lam‖ ≤ n * ((η + θ₀) / 2) * (1 + ((η + θ₀) / 2) ^ 2) := by
  set ζ := rootZeta lam with hζ
  have hlam : -Complex.exp ζ = lam := neg_exp_rootZeta h0
  have hρ : |ζ.re| ≤ η := by rw [← rootDrift_eq]; exact hη
  have hθ' : |ζ.im| ≤ θ₀ := by rw [← rootAngle_eq]; exact hθ
  have hnorm : ‖ζ‖ ≤ η + θ₀ := (Complex.norm_le_abs_re_add_abs_im ζ).trans (by linarith)
  have hhalf : ‖ζ / 2‖ ≤ (η + θ₀) / 2 := by rw [norm_div, Complex.norm_two]; linarith
  have h8 : ‖ζ / 2‖ ≤ 1 / 8 := by linarith
  have ht := norm_tanh_le h8
  rw [← hlam, xCoord_neg_exp n (by rw [hlam]; exact h1), norm_mul, norm_neg, Complex.norm_natCast]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : ‖ζ / 2‖ ^ 2 ≤ ((η + θ₀) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhalf 2
  have h3 : ‖ζ / 2‖ * (1 + ‖ζ / 2‖ ^ 2) ≤ ((η + θ₀) / 2) * (1 + ((η + θ₀) / 2) ^ 2) :=
    mul_le_mul hhalf (by linarith) (by positivity) (by linarith [norm_nonneg (ζ / 2)])
  calc (n : ℝ) * ‖Complex.tanh (ζ / 2)‖ ≤ n * (((η + θ₀) / 2) * (1 + ((η + θ₀) / 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (ht.trans h3) hn
    _ = _ := by ring

theorem one_add_sq_div_four_le_cosh (x : ℝ) : 1 + x ^ 2 / 4 ≤ Real.cosh x := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith); rwa [Real.cosh_neg, neg_sq] at this
  rw [Real.cosh_eq]
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 := Real.add_one_le_exp (-x)
  nlinarith

/-- Equation `eq:moved-coordinates`: a moved pole `μ = -e^{τ + iθ}` with `τ ≥ σ`, `0 < σ ≤ 1`, has
`|x_μ| ≥ n σ/4`. -/
theorem norm_xCoord_moved_ge {n : ℕ} {τ θ σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hτ : σ ≤ τ) :
    (n : ℝ) * σ / 4 ≤ ‖xCoord n (-Complex.exp (τ + θ * Complex.I))‖ := by
  set ζ : ℂ := τ + θ * Complex.I with hζ
  have hre : ζ.re = τ := by simp [hζ]
  have him : ζ.im = θ := by simp [hζ]
  have hne : -Complex.exp ζ ≠ 1 := by
    intro h
    have := congrArg norm h
    rw [norm_neg, Complex.norm_exp, hre, norm_one] at this
    have : 1 < Real.exp τ := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  rw [xCoord_neg_exp n hne, norm_mul, norm_neg, Complex.norm_natCast]
  have hsq := norm_tanh_half_sq hne
  rw [hre, him] at hsq
  set c := Real.cosh τ with hc
  have hc1 : 1 + σ ^ 2 / 4 ≤ c := by
    refine (by nlinarith : 1 + σ ^ 2 / 4 ≤ 1 + τ ^ 2 / 4).trans (one_add_sq_div_four_le_cosh τ)
  have hcos := Real.cos_le_one θ
  have hcos' := Real.neg_one_le_cos θ
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hσ2' : σ ^ 2 ≤ 1 := by nlinarith
  have hden : 0 < c + Real.cos θ := by linarith
  have h1 : (σ / 4) ^ 2 ≤ (c - Real.cos θ) / (c + Real.cos θ) := by
    rw [le_div_iff₀ hden]
    have e1 : 0 ≤ (c - (1 + σ ^ 2 / 4)) * (1 - σ ^ 2 / 16) :=
      mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ (1 - Real.cos θ) * (1 + σ ^ 2 / 16) := mul_nonneg (by linarith) (by positivity)
    have e3 : 0 ≤ σ ^ 2 * (8 - σ ^ 2) := mul_nonneg hσ2.le (by linarith)
    nlinarith
  have h2 : σ / 4 ≤ ‖Complex.tanh (ζ / 2)‖ := by
    rw [← hsq] at h1
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1 |>.trans' le_rfl
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

/-- The zeros of `Q` are at distance at least `7u/8` from `u`, and the factor bound used on
`|x| ≤ 15.5u`. -/
theorem endpointZeros_spec__sol (F : FilterData C W η) {α : ℝ} (m : ℕ)
    (hu1 : 1 ≤ n - 2 * W.t) (hσ1 : W.sigma ≤ 1)
    (hη : 0.52 * n * η ≤ ((n - 2 * W.t : ℕ) : ℝ) / 8)
    (hcoord : n * ((η + α) / 2) * (1 + ((η + α) / 2) ^ 2) ≤ 5 / 4 * ((n - 2 * W.t : ℕ) : ℝ))
    (hηα : η + α ≤ 1 / 5) (_hα0 : 0 ≤ α) :
    (∀ ζ ∈ endpointZeros F α m,
      7 / 8 * ((n - 2 * W.t : ℕ) : ℝ) ≤ ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖) ∧
    (∀ ζ ∈ endpointZeros F α m, ∀ x : ℂ, ‖x‖ ≤ 31 / 2 * ((n - 2 * W.t : ℕ) : ℝ) →
      ‖x - ζ‖ ≤ 20 * ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖) := by
  have h2t := W.two_t_lt
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := ((n - 2 * W.t : ℕ) : ℝ) with hu
  have hu0 : (1 : ℝ) ≤ u := by rw [hu]; exact_mod_cast hu1
  have hunorm : ‖(u : ℂ)‖ = u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  -- the three kinds of zeros
  have hkind : ∀ ζ ∈ endpointZeros F α m, ζ = -(u : ℂ) ∨
      (|ζ.re| ≤ u / 8 ∧ ‖ζ‖ ≤ 5 / 4 * u) ∨ 32 * u ≤ ‖ζ‖ := by
    intro ζ hζ
    simp only [endpointZeros, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_map] at hζ
    rcases hζ with (⟨-, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨i, -, rfl⟩
    · exact Or.inl rfl
    · right; left
      obtain ⟨ha1, ha2⟩ := Multiset.mem_filter.mp ha
      obtain ⟨har, hap⟩ := mem_roots_rootPart C.Pc_monic ha1
      have hdrift : rootDrift a ≤ η := (F.mem_retained.mp har).2
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp hap)
      have ha1' : a ≠ 1 := by
        rintro rfl
        have h1 : rootAngle 1 = Real.pi := by
          simp [rootAngle, Complex.arg_neg_one, abs_of_pos Real.pi_pos]
        have hd0 : 0 ≤ rootDrift (1 : ℂ) := abs_nonneg _
        rw [h1] at ha2; linarith [Real.pi_gt_three]
      exact ⟨(abs_re_xCoord_le ha0 ha1' hdrift ha2.le hηα).trans hη,
        (norm_xCoord_le ha0 ha1' hdrift ha2.le (by linarith)).trans hcoord⟩
    · right; right
      have hWu : (W.u : ℝ) = u := rfl
      have hσ0 : 0 < W.sigma := by
        rw [WorkingBlock.sigma, WorkingBlock.kappa, hWu]; positivity
      have h := norm_xCoord_moved_ge (n := n) (θ := (rootZeta (F.lam i)).im) hσ0 hσ1
        ((le_max_right _ _).trans (F.tau_lower i))
      have hσ : (n : ℝ) * W.sigma / 4 = 32 * u := by
        rw [WorkingBlock.sigma, WorkingBlock.kappa, hWu]; field_simp; ring
      rw [hσ] at h
      exact h
  refine ⟨fun ζ hζ ↦ ?_, fun ζ hζ x hx ↦ ?_⟩
  · rcases hkind ζ hζ with rfl | ⟨hre, -⟩ | hfar
    · rw [sub_neg_eq_add, show (u : ℂ) + u = ((2 * u : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · have := Complex.abs_re_le_norm ((u : ℂ) - ζ)
      rw [Complex.sub_re, Complex.ofReal_re] at this
      have := abs_le.mp hre
      have h3 : u - ζ.re ≤ |u - ζ.re| := le_abs_self _
      linarith
    · have := norm_sub_norm_le ζ (u : ℂ)
      rw [norm_sub_rev, hunorm] at this
      linarith
  · rcases hkind ζ hζ with rfl | ⟨hre, hnorm⟩ | hfar
    · rw [sub_neg_eq_add, sub_neg_eq_add, show (u : ℂ) + u = ((2 * u : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      calc ‖x + u‖ ≤ ‖x‖ + ‖(u : ℂ)‖ := norm_add_le _ _
        _ ≤ 20 * (2 * u) := by rw [hunorm]; linarith
    · have h7 : 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖ := by
        have := Complex.abs_re_le_norm ((u : ℂ) - ζ)
        rw [Complex.sub_re, Complex.ofReal_re] at this
        have := abs_le.mp hre
        have h3 : u - ζ.re ≤ |u - ζ.re| := le_abs_self _
        linarith
      calc ‖x - ζ‖ ≤ ‖x‖ + ‖ζ‖ := norm_sub_le _ _
        _ ≤ 20 * ‖(u : ℂ) - ζ‖ := by linarith
    · have h1 : ‖ζ‖ - u ≤ ‖(u : ℂ) - ζ‖ := by
        have := norm_sub_norm_le ζ (u : ℂ)
        rw [norm_sub_rev, hunorm] at this
        linarith
      calc ‖x - ζ‖ ≤ ‖x‖ + ‖ζ‖ := norm_sub_le _ _
        _ ≤ 20 * ‖(u : ℂ) - ζ‖ := by linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.endpointZeros_spec__sol := @SymBoolFunc.endpointZeros_spec__sol
