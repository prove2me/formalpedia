-- Prove2me | solution 1 for SymBoolFunc.endpoint_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:05:13.39851+00:00
-- url     : https://prove2.me/submissions/d50e31dc-aa3a-4533-88cc-582a36ab9e8a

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
import Theorems.hex_1a.hex_aa.Thm_SymBoolFunc_FilterData_exists_omega
import Theorems.hex_3a.hex_6c.Thm_SymBoolFunc_FilterData_tests_vanish
import Theorems.hex_69.hex_4a.Thm_SymBoolFunc_defect_angle_range
import Theorems.hex_8b.hex_f8.Thm_SymBoolFunc_endpoint_contradiction
import Theorems.hex_5b.hex_9d.Thm_SymBoolFunc_endpoint_params_all
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_99.hex_50.Thm_SymBoolFunc_far_sector
import Theorems.hex_02.hex_e3.Thm_SymBoolFunc_filtered_defect_heights_prime
import Theorems.hex_f4.hex_4e.Thm_SymBoolFunc_integral_defect
import Theorems.hex_21.hex_c3.Thm_SymBoolFunc_short_annihilator
import Theorems.hex_a8.hex_a2.Thm_SymBoolFunc_standing_bounds
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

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

/-- The defining property of components: the component on `Z` satisfies `rootPart P Z`,
the remainder satisfies `rootCompl P Z`, and these two properties determine it. -/
theorem seqComponent_spec {P : ℂ[X]} (hP : P.Monic) {y : ℤ → ℂ}
    (hy : TwoSidedPolynomialRecurrence y P) (Z : Finset ℂ) :
    TwoSidedPolynomialRecurrence (seqComponent P Z y) (rootPart P Z) ∧
      TwoSidedPolynomialRecurrence (y - seqComponent P Z y) (rootCompl P Z) ∧
      ∀ u : ℤ → ℂ, TwoSidedPolynomialRecurrence u (rootPart P Z) →
        TwoSidedPolynomialRecurrence (y - u) (rootCompl P Z) → u = seqComponent P Z y := by
  have hPZ := monic_eq_rootPart_mul_rootCompl hP Z
  set h := isCoprime_rootPart_rootCompl P Z
  set a := Classical.choose h
  set b := Classical.choose (Classical.choose_spec h)
  have hab : a * rootPart P Z + b * rootCompl P Z = 1 :=
    Classical.choose_spec (Classical.choose_spec h)
  have hy' : aeval sequenceShift P y = 0 := twoSidedPolynomialRecurrence_iff_aeval.mp hy
  have hcomp : seqComponent P Z y = aeval sequenceShift (b * rootCompl P Z) y := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [twoSidedPolynomialRecurrence_iff_aeval, hcomp, ← Module.End.mul_apply, ← map_mul,
      show rootPart P Z * (b * rootCompl P Z) = b * P by rw [mul_left_comm, ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · have hsub : y - seqComponent P Z y = aeval sequenceShift (a * rootPart P Z) y := by
      have : aeval sequenceShift (a * rootPart P Z) y +
          aeval sequenceShift (b * rootCompl P Z) y = y := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [hcomp]; exact (eq_sub_of_add_eq this).symm
    rw [twoSidedPolynomialRecurrence_iff_aeval, hsub, ← Module.End.mul_apply, ← map_mul,
      show rootCompl P Z * (a * rootPart P Z) = a * P by
        rw [mul_left_comm, mul_comm (rootCompl P Z), ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · intro u hu hyu
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hu hyu
    have h1 : u = aeval sequenceShift (b * rootCompl P Z) u := by
      have : aeval sequenceShift (a * rootPart P Z) u +
          aeval sequenceShift (b * rootCompl P Z) u = u := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [map_mul, Module.End.mul_apply, hu, map_zero, zero_add] at this
      exact this.symm
    have h2 : aeval sequenceShift (b * rootCompl P Z) (y - u) = 0 := by
      rw [map_mul, Module.End.mul_apply, hyu, map_zero]
    rw [map_sub, sub_eq_zero] at h2
    rw [hcomp, h1, h2]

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

open MeasureTheory Polynomial
open scoped ComplexConjugate

theorem unitCircleParam_pow (k : ℕ) (t : AddCircle (1 : ℝ)) :
    unitCircleParam t ^ k = fourier (k : ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, fourier_add]
    rfl

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem WorkingBlock.ranges_of_scale {S : Standing Λs n} {C : CentralData S} (W : WorkingBlock C)
    (hM : 2 ≤ scaleM Λs n) (hR : 0 < scaleR Λs n)
    (h1 : (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n)
    (h2 : (n : ℝ) ≤ 4 * (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n)
    (hr : (deficitScale Λs n : ℝ) = scaleM Λs n * scaleR Λs n) :
    1 ≤ W.w ∧
      cOne ^ 2 / 4 * W.w ^ 2 * deficitScale Λs n ≤ W.bigS ∧
      W.bigS ≤ cOne ^ 2 * W.w ^ 2 * deficitScale Λs n ∧
      cOne * W.w / (4 * scaleM Λs n) ≤ W.kappa ∧ W.kappa ≤ cOne * W.w / scaleM Λs n := by
  set M := (scaleM Λs n : ℝ) with hMdef
  set R := scaleR Λs n
  have hMR : (2 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hM
  have hc1 : 0 < cOne := by unfold cOne; positivity
  have hu0 : 0 < uZero Λs n := by unfold uZero; positivity
  have hn : (0 : ℝ) < n := by
    have : (0 : ℝ) < M ^ 3 * R := by positivity
    linarith
  have hlong := W.long
  have hw : (W.u : ℝ) = W.w * uZero Λs n := by
    rw [WorkingBlock.w]; field_simp
  have hw1 : 1 ≤ W.w := by
    rw [WorkingBlock.w, le_div_iff₀ hu0]
    have : ((n - 2 * W.t : ℕ) : ℝ) = W.u := rfl
    linarith
  have hwpos : 0 < W.w := by linarith
  have hu0e : uZero Λs n = cOne * M ^ 2 * R := rfl
  refine ⟨hw1, ?_, ?_, ?_, ?_⟩
  · rw [WorkingBlock.bigS, hw, hu0e, hr, le_div_iff₀ hn]
    have : 0 ≤ cOne ^ 2 * W.w ^ 2 * M ^ 4 * R ^ 2 / 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ cOne ^ 2 * W.w ^ 2 * M * R / 4)]
  · rw [WorkingBlock.bigS, hw, hu0e, hr, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cOne ^ 2 * W.w ^ 2 * M * R)]
  · rw [WorkingBlock.kappa, hw, hu0e, div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ cOne * W.w)]
  · rw [WorkingBlock.kappa, hw, hu0e, div_le_div_iff₀ hn (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cOne * W.w)]

/-- Equation `eq:agreement-parameter-ranges`, with `w ≥ 1`. -/
theorem agreement_parameter_ranges :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C),
      1 ≤ W.w ∧
      cOne ^ 2 / 4 * W.w ^ 2 * deficitScale Λs n ≤ W.bigS ∧
      W.bigS ≤ cOne ^ 2 * W.w ^ 2 * deficitScale Λs n ∧
      cOne * W.w / (4 * scaleM Λs n) ≤ W.kappa ∧ W.kappa ≤ cOne * W.w / scaleM Λs n := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λs hΛ
  filter_upwards [eventually_scale_comparison hΛ] with n hsc
  obtain ⟨hM2, h1, h2, hΛlo, _, hreq⟩ := hsc
  intro S C W
  have hℓ1 := ellOf_gt_one n
  have hRe : scaleR Λs n = scaleLam Λs n * ellOf n := by
    rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp
  have hR : 0 < scaleR Λs n := by rw [hRe]; nlinarith
  apply W.ranges_of_scale hM2 hR h1 h2
  rw [hreq, hRe]; ring

end SymBoolFunc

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

open Metric MeasureTheory

theorem exists_larger_analytic_disk {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    ∃ r : ℝ, 1 < r ∧ AnalyticOnNhd ℂ f (closedBall 0 r) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) hf
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  exact ⟨δ + 1, by linarith, hsub⟩

theorem summable_norm_analyticTaylorCoeff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Summable (fun n ↦ ‖analyticTaylorCoeff f n‖) := by
  obtain ⟨r, hr, hfr⟩ := exists_larger_analytic_disk hf
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hfr.continuousOn.mono sphere_subset_closedBall)
  have hs : Summable (fun n : ℕ ↦ A * (r⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)).mul_left A
  apply hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  simpa only [div_eq_mul_inv, inv_pow] using norm_analyticTaylorCoeff_le_radius
    (zero_lt_one.trans hr)
    ((hfr.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl) hA n

theorem hasSum_analytic_circle_series {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun n : ℕ ↦ analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) (analyticCircleMap f hf) := by
  have hs : Summable (fun n : ℕ ↦ analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) := by
    apply Summable.of_norm
    simpa only [norm_smul, fourier_norm, mul_one] using summable_norm_analyticTaylorCoeff hf
  have he : (∑' n : ℕ, analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) = analyticCircleMap f hf := by
    ext t
    apply ((ContinuousMap.evalCLM ℂ t).hasSum hs.hasSum).unique
    obtain ⟨r, hr, hfr⟩ := exists_larger_analytic_disk hf
    have ht : unitCircleParam t ∈ ball (0 : ℂ) r := by
      simpa only [mem_ball, dist_zero_right, norm_unitCircleParam] using hr
    convert Complex.hasSum_taylorSeries_on_ball
      (hfr.differentiableOn.mono ball_subset_closedBall) ht using 1 <;> try with_reducible_and_instances rfl
    · ext n
      simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        ← unitCircleParam_pow, analyticTaylorCoeff, sub_zero, smul_eq_mul]
      ring
    · rfl
  exact he ▸ hs.hasSum

noncomputable def circleFourierCoeffCLM (k : ℤ) : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).comp
    (fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ))

theorem circleFourierCoeffCLM_apply (k : ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    circleFourierCoeffCLM k f = fourierCoeff f k := by
  change fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f) k = _
  rw [fourierBasis_repr, fourierCoeff_toLp]

theorem fourierCoeff_analyticCircleMap_nat {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (k : ℕ) :
    fourierCoeff (analyticCircleMap f hf) (k : ℤ) = analyticTaylorCoeff f k := by
  have hs := (circleFourierCoeffCLM k).hasSum (hasSum_analytic_circle_series hf)
  simp only [map_smul, circleFourierCoeffCLM_apply,
    fourierCoeff_fourier] at hs
  have he : (fun n : ℕ ↦ analyticTaylorCoeff f n •
      (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) (k : ℤ)) =
      (Pi.single k (analyticTaylorCoeff f k) : ℕ → ℂ) := by
    funext n
    by_cases hn : n = k
    · subst n
      simp
    · simp [hn, Ne.symm hn]
  rw [he] at hs
  apply hs.unique
  simpa only [Pi.single_eq_same] using
    (hasSum_single (f := (Pi.single k (analyticTaylorCoeff f k) : ℕ → ℂ)) k
      (fun n hn ↦ by simp [hn]))

theorem fourierCoeff_analyticCircleMap_neg {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {k : ℤ} (hk : k < 0) :
    fourierCoeff (analyticCircleMap f hf) k = 0 := by
  have hs := (circleFourierCoeffCLM k).hasSum (hasSum_analytic_circle_series hf)
  simp only [map_smul, circleFourierCoeffCLM_apply,
    fourierCoeff_fourier] at hs
  have he : (fun n : ℕ ↦ analyticTaylorCoeff f n •
      (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k) = 0 := by
    funext n
    have hnk : k ≠ (n : ℤ) := ne_of_lt (hk.trans_le (Int.natCast_nonneg n))
    simp [hnk]
  rw [he] at hs
  exact hs.unique hasSum_zero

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

theorem analyticTaylorCoeff_congr {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 0] g) (j : ℕ) :
    analyticTaylorCoeff f j = analyticTaylorCoeff g j := by
  rw [analyticTaylorCoeff, analyticTaylorCoeff, hfg.iteratedDeriv_eq]

theorem analyticTaylorCoeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    analyticTaylorCoeff (fun z ↦ f z * g z) j =
      ∑ i ∈ range (j + 1), analyticTaylorCoeff f i * analyticTaylorCoeff g (j - i) := by
  rw [analyticTaylorCoeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, sum_div]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.cast_choose ℂ hij, analyticTaylorCoeff, analyticTaylorCoeff]
  have hfac (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric MeasureTheory Polynomial Finset
open scoped ComplexConjugate

theorem hasSum_circle_inner (f g : C(AddCircle (1 : ℝ), ℂ)) :
    HasSum (fun k : ℤ ↦ fourierCoeff g k * conj (fourierCoeff f k))
      (∫ t, g t * conj (f t) ∂AddCircle.haarAddCircle) := by
  have hs := lp.hasSum_inner (𝕜 := ℂ)
    (fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f))
    (fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g))
  simpa only [fourierBasis.repr.inner_map_map, fourierBasis_repr, fourierCoeff_toLp,
    RCLike.inner_apply, ContinuousMap.inner_toLp] using hs

theorem hasSum_analytic_circle_inner {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ analyticTaylorCoeff g k * conj (analyticTaylorCoeff f k))
      (∫ t, g (unitCircleParam t) * conj (f (unitCircleParam t))
        ∂AddCircle.haarAddCircle) := by
  have hs := hasSum_circle_inner (analyticCircleMap f hf) (analyticCircleMap g hg)
  have hzero (k : ℤ) (hk : k ∉ Set.range (Nat.cast : ℕ → ℤ)) :
      fourierCoeff (analyticCircleMap g hg) k *
        conj (fourierCoeff (analyticCircleMap f hf) k) = 0 := by
    have hk0 : k < 0 := by
      by_contra h
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
      exact hk ⟨n, rfl⟩
    rw [fourierCoeff_analyticCircleMap_neg hg hk0, zero_mul]
  have hn := ((Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)).hasSum_iff
    hzero).mpr hs
  simp only [Function.comp_def, fourierCoeff_analyticCircleMap_nat] at hn
  simpa only [analyticCircleMap_apply] using hn

theorem hasSum_analytic_circle_inner_re {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ (analyticTaylorCoeff g k * conj (analyticTaylorCoeff f k)).re)
      (∫ t, (g (unitCircleParam t) * conj (f (unitCircleParam t))).re
        ∂AddCircle.haarAddCircle) := by
  have hc := (analyticCircleMap g hg).continuous.mul
    (Complex.continuous_conj.comp (analyticCircleMap f hf).continuous)
  have hi : Integrable (fun t ↦ g (unitCircleParam t) * conj (f (unitCircleParam t)))
      AddCircle.haarAddCircle :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := Complex.hasSum_re (hasSum_analytic_circle_inner hf hg)
  convert hs using 1
  exact (show (∫ t, (g (unitCircleParam t) * conj (f (unitCircleParam t))).re
    ∂AddCircle.haarAddCircle) =
      (∫ t, g (unitCircleParam t) * conj (f (unitCircleParam t))
        ∂AddCircle.haarAddCircle).re from integral_re hi)

theorem hasSum_sq_analyticTaylorCoeff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ ‖analyticTaylorCoeff f k‖ ^ 2)
      (∫ t, ‖f (unitCircleParam t)‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] using
    hasSum_analytic_circle_inner_re hf hf

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem signWord_eq_one_or {n : ℕ} (F : Profile n) {k : ℤ} (h0 : 0 ≤ k) (hn : k ≤ n) :
    signWord F k = 1 ∨ signWord F k = -1 := by
  have hk : 0 ≤ k ∧ k.toNat ≤ n := ⟨h0, by omega⟩
  simp only [signWord, hk, and_self, dite_true]
  cases F ⟨k.toNat, by omega⟩ <;> simp [boolValue]

theorem CentralData.minimal_complex (C : CentralData S) : IsMinimalPolynomial C.yc C.Pc := by
  have := C.minimal.map (algebraMap ℚ ℂ)
  have h1 : C.yc = fun k ↦ algebraMap ℚ ℂ (C.y k) := by
    funext k; simp [CentralData.yc]
  rw [h1]; exact this

/-- For large `Λ`, the central block has length at least `3d - 1`, so a short annihilator
exists (Section 5.1). -/
theorem exists_shortAnnihilator :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S),
      Nonempty (ShortAnnihilator C) := by
  have hc1 : 0 < cOne := by unfold cOne; positivity
  filter_upwards [eventually_ge_atTop (max 1 (3 * CDeg / cOne))] with Λs hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : 3 * CDeg / cOne ≤ Λs := le_trans (le_max_right _ _) hΛ
  filter_upwards [eventually_scale_comparison hΛ1] with n hsc
  obtain ⟨hM2, _, _, hΛlo, _, _⟩ := hsc
  intro S C
  have hℓ1 := ellOf_gt_one n
  -- the block is long enough
  have h3d : 3 * C.P.natDegree ≤ C.len := by
    have hdeg := C.degree_le
    have hlen := C.len_ge
    have hu : uZero Λs n = cOne * scaleLam Λs n * (scaleM Λs n : ℝ) ^ 2 * ellOf n := by
      unfold uZero
      rw [show scaleR Λs n = scaleLam Λs n * ellOf n by
        rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp]
      ring
    have hΛd : 3 * CDeg ≤ cOne * Λs := by rw [div_le_iff₀ hc1] at hΛ2; linarith
    have hM0 : (0 : ℝ) ≤ (scaleM Λs n : ℝ) ^ 2 * ellOf n := by positivity
    have h1 : (3 * C.P.natDegree : ℝ) ≤ uZero Λs n := by
      rw [hu]
      calc (3 * C.P.natDegree : ℝ) ≤ 3 * (CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n) := by
            linarith
        _ = 3 * CDeg * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by ring
        _ ≤ cOne * Λs * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ ≤ cOne * scaleLam Λs n * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ = _ := by ring
    exact_mod_cast h1.trans hlen
  have hcent := C.centered
  obtain ⟨A, h1, h2, h3, h4⟩ := short_annihilator C.minimal C.degree_pos C.start (by
    intro i hi
    have hag := C.agree (C.start + i) (by omega) (by omega)
    have hs := signWord_eq_one_or S.F (k := ((C.start + i : ℕ) : ℤ)) (by positivity) (by omega)
    simp only [Standing.Z] at hag
    push_cast at hag hs
    rcases hs with h | h
    · left; rw [h] at hag; exact_mod_cast hag
    · right; rw [h] at hag; exact_mod_cast hag)
  exact ⟨⟨A, h1, h2, h3, h4⟩⟩

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem ShortAnnihilator.dvd_complex {C : CentralData S} (A : ShortAnnihilator C) :
    C.Pc ∣ A.Ac := by
  have := Polynomial.map_dvd (algebraMap ℚ ℂ) A.dvd
  rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
    from RingHom.ext_int _ _] at this

theorem ShortAnnihilator.natDegree_Ac {C : CentralData S} (A : ShortAnnihilator C) :
    A.Ac.natDegree = A.A.natDegree :=
  natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) _

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem CentralData.Pc_eval_zero_ne (C : CentralData S) : C.Pc.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact C.minimal_complex.coeff_zero_ne_zero

theorem standingBoundsHold : StandingBoundsHold standingConsts :=
  Classical.epsilon_spec standing_bounds

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem rationalCoeff_convolution (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), D.coeff i * rationalCoeff N D (m - i) = N.coeff m := by
  have hD' : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have h : (D : PowerSeries ℂ) * ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹) = N := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hD', mul_one]
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at this
  simpa [rationalCoeff, Polynomial.coeff_coe] using this

/-- Two sequences with the same convolution against `D`, `D(0) ≠ 0`, are equal. -/
theorem eq_of_convolution_eq (D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (a b : ℕ → ℂ)
    (h : ∀ m, ∑ i ∈ range (m + 1), D.coeff i * a (m - i) =
      ∑ i ∈ range (m + 1), D.coeff i * b (m - i)) : a = b := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h m
    rw [sum_range_succ', sum_range_succ'] at hm
    have hrest : ∑ i ∈ range m, D.coeff (i + 1) * a (m - (i + 1)) =
        ∑ i ∈ range m, D.coeff (i + 1) * b (m - (i + 1)) := by
      apply sum_congr rfl; intro i hi
      rw [ih (m - (i + 1)) (by have := mem_range.mp hi; omega)]
    rw [hrest, Nat.sub_zero] at hm
    have := add_left_cancel hm
    exact mul_left_cancel₀ hD this

theorem rationalCoeff_eq_analyticTaylorCoeff (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (j : ℕ) :
    rationalCoeff N D j = analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z) j := by
  have hD0 : D.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
  have hfan : AnalyticAt ℂ (fun z ↦ N.eval z / D.eval z) 0 :=
    (N.differentiable.analyticAt 0).div (D.differentiable.analyticAt 0) hD0
  have hconv : ∀ m, ∑ i ∈ range (m + 1), D.coeff i *
      analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z) (m - i) = N.coeff m := by
    intro m
    have hev : (fun z ↦ D.eval z * (N.eval z / D.eval z)) =ᶠ[nhds 0] fun z ↦ N.eval z := by
      have hc : ContinuousAt (fun z ↦ D.eval z) 0 := D.continuous.continuousAt
      filter_upwards [hc.eventually_ne hD0] with z hz
      field_simp
    have := analyticTaylorCoeff_mul (D.differentiable.analyticAt 0) hfan m
    rw [analyticTaylorCoeff_congr hev, analyticTaylorCoeff_polynomial] at this
    rw [this]
    apply sum_congr rfl; intro i _
    rw [analyticTaylorCoeff_polynomial]
  have := eq_of_convolution_eq D hD (rationalCoeff N D)
    (analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z))
    (fun m ↦ by rw [rationalCoeff_convolution N D hD m, hconv m])
  exact congrFun this j

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric Finset
open scoped ComplexConjugate

/-- `∏_{c ∈ s} (1 - c z)`. -/
noncomputable def oneSubProd (s : Multiset ℂ) : ℂ[X] := (s.map fun c ↦ 1 - C c * X).prod

theorem eval_oneSubProd (s : Multiset ℂ) (z : ℂ) :
    (oneSubProd s).eval z = (s.map fun c ↦ 1 - c * z).prod := by
  rw [oneSubProd, eval_multiset_prod, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro c _; simp

theorem roots_oneSubProd_inv (s : Multiset ℂ) (hs : ∀ α ∈ s, α ≠ 0) :
    (oneSubProd (s.map (·⁻¹))).roots = s := by
  rw [oneSubProd, Multiset.map_map, roots_multiset_prod]
  · rw [Multiset.bind_map]
    conv_rhs => rw [← Multiset.map_id' s, ← Multiset.bind_singleton]
    apply Multiset.bind_congr
    intro α hα
    simp only [Function.comp]
    have h : 1 - C α⁻¹ * X = C (-α⁻¹) * (X - C α) := by
      rw [mul_sub, ← C_mul]; field_simp [hs α hα]; simp [C_neg]; ring
    rw [h, roots_C_mul _ (neg_ne_zero.mpr (inv_ne_zero (hs α hα))), roots_X_sub_C]
  · rw [Multiset.mem_map]; rintro ⟨α, _, h⟩
    have := congrArg (eval 0) h; simp at this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 := Real.add_one_le_exp x
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp x - 1), abs_of_nonneg hx]
    have h2 := Real.add_one_le_exp (-x)
    have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    rw [abs_of_nonpos (by linarith : Real.exp x - 1 ≤ 0), abs_of_nonpos hx]
    have h2 := Real.add_one_le_exp x
    have h3 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

theorem norm_one_sub_mul_sq {ς : ℂ} (hς : ‖ς‖ = 1) (a : ℝ) :
    ‖1 - (a : ℂ) * ς‖ ^ 2 = 1 - 2 * a * ς.re + a ^ 2 := by
  have h := Complex.sq_norm ς
  rw [hς, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
    add_zero, zero_sub]
  nlinarith

/-- The factor ratio of Lemma `lem:filter-properties`(a):
`|1 - ς e^{-ρ}| ≤ e^{|ρ| + τ} |1 - ς e^{-τ}|` on `|ς| = 1`, when `τ ≥ 2|ρ|`, `τ > 0`. -/
theorem filter_factor_ratio {ρ τ : ℝ} (hτ : 2 * |ρ| ≤ τ) (hτ0 : 0 < τ) {ς : ℂ}
    (hς : ‖ς‖ = 1) :
    ‖1 - (Real.exp (-ρ) : ℂ) * ς‖ ≤ Real.exp (|ρ| + τ) * ‖1 - (Real.exp (-τ) : ℂ) * ς‖ := by
  set A := Real.exp (-ρ)
  set B := Real.exp (-τ)
  set K := Real.exp (|ρ| + τ)
  have hc := Complex.abs_re_le_norm ς
  rw [hς] at hc
  have hc1 := (abs_le.mp hc).1
  have hc2 := (abs_le.mp hc).2
  have hKB : K * B = Real.exp |ρ| := by
    rw [← Real.exp_add]; congr 1; ring
  have hA : A ≤ Real.exp |ρ| := Real.exp_le_exp.mpr (by linarith [neg_abs_le ρ])
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  have hB0 : 0 < B := Real.exp_pos _
  -- the endpoint `ς = -1`
  have E2 : 1 + A ≤ K * (1 + B) := by nlinarith
  -- the endpoint `ς = 1`
  have E1 : |1 - A| ≤ K * (1 - B) := by
    have h1 : |1 - A| ≤ |ρ| * Real.exp |ρ| := by
      rw [abs_sub_comm]; have := abs_exp_sub_one_le (-ρ); rwa [abs_neg] at this
    have h2 : τ * B ≤ 1 - B := by
      have := Real.add_one_le_exp τ
      have h3 : Real.exp τ * B = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have h4 : |ρ| * Real.exp |ρ| ≤ τ * Real.exp |ρ| := by
      have : |ρ| ≤ τ := by linarith [abs_nonneg ρ]
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    calc |1 - A| ≤ τ * Real.exp |ρ| := h1.trans h4
      _ = K * (τ * B) := by rw [← hKB]; ring
      _ ≤ K * (1 - B) := by gcongr
  have E1' : (1 - A) ^ 2 ≤ (K * (1 - B)) ^ 2 := by
    rw [← sq_abs (1 - A)]; exact pow_le_pow_left₀ (abs_nonneg _) E1 2
  have E2' : (1 + A) ^ 2 ≤ (K * (1 + B)) ^ 2 := pow_le_pow_left₀ (by positivity) E2 2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    norm_one_sub_mul_sq hς, norm_one_sub_mul_sq hς]
  have := mul_nonneg (by linarith : 0 ≤ 1 + ς.re)
    (by linarith : 0 ≤ (K * (1 - B)) ^ 2 - (1 - A) ^ 2)
  have := mul_nonneg (by linarith : 0 ≤ 1 - ς.re)
    (by linarith : 0 ≤ (K * (1 + B)) ^ 2 - (1 + A) ^ 2)
  nlinarith

theorem monic_rootCompl (P : ℂ[X]) (Z : Finset ℂ) : (rootCompl P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

/-- The component of a sequence on a set of roots has the corresponding factor of the minimal
polynomial as its minimal polynomial. -/
theorem IsMinimalPolynomial.component {P : ℂ[X]} {y : ℤ → ℂ} (hP : IsMinimalPolynomial y P)
    (Z : Finset ℂ) : IsMinimalPolynomial (seqComponent P Z y) (rootPart P Z) := by
  obtain ⟨h1, h2, _⟩ := seqComponent_spec hP.1 hP.2.1 Z
  refine ⟨monic_rootPart P Z, h1, fun Q hQ ↦ ?_⟩
  have hdiv : P ∣ Q * rootCompl P Z := by
    apply hP.2.2
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ h2 ⊢
    have e : (aeval sequenceShift (Q * rootCompl P Z)) y =
        (aeval sequenceShift (Q * rootCompl P Z)) (seqComponent P Z y) +
          (aeval sequenceShift (Q * rootCompl P Z)) (y - seqComponent P Z y) := by
      rw [← map_add]; congr 1; abel
    have e1 : (aeval sequenceShift (Q * rootCompl P Z)) (seqComponent P Z y) = 0 := by
      rw [mul_comm, map_mul, Module.End.mul_apply, hQ, map_zero]
    have e2 : (aeval sequenceShift (Q * rootCompl P Z)) (y - seqComponent P Z y) = 0 := by
      rw [map_mul, Module.End.mul_apply, h2, map_zero]
    rw [e, e1, e2, add_zero]
  have hPZ := monic_eq_rootPart_mul_rootCompl hP.1 Z
  have h' : rootPart P Z * rootCompl P Z ∣ Q * rootCompl P Z := by rw [← hPZ]; exact hdiv
  exact (mul_dvd_mul_iff_right (monic_rootCompl P Z).ne_zero).mp h'

theorem isCoprime_X_sub_C_pow_of_eval_ne {a : ℂ} {Q : ℂ[X]} (h : Q.eval a ≠ 0) (m : ℕ) :
    IsCoprime ((X - C a) ^ m) Q :=
  IsCoprime.pow_left ((Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C a)).mpr
    (fun hd ↦ h (dvd_iff_isRoot.mp hd)))

theorem isCoprime_rootPart_of_eval_ne {P Q : ℂ[X]} {Z : Finset ℂ}
    (h : ∀ a ∈ Z, Q.eval a ≠ 0) : IsCoprime (rootPart P Z) Q :=
  IsCoprime.prod_left fun a ha ↦ isCoprime_X_sub_C_pow_of_eval_ne (h a ha) _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem lam_mem (i : Fin F.K) : F.lam i ∈ C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
  rw [← F.lam_spec]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)

theorem lam_ne_zero (i : Fin F.K) : F.lam i ≠ 0 := by
  intro h
  have := (Multiset.mem_filter.mp (F.lam_mem i)).1
  rw [h] at this
  exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp this)

theorem drift_lam (i : Fin F.K) : η < rootDrift (F.lam i) :=
  (Multiset.mem_filter.mp (F.lam_mem i)).2

include F in
theorem sigma_pos : 0 < W.sigma := by linarith [F.eta_pos, F.eta_le]

theorem tau_pos (i : Fin F.K) : 0 < F.tau i :=
  lt_of_lt_of_le F.sigma_pos ((le_max_right _ _).trans (F.tau_lower i))

theorem sum_drift_le : ∑ i, rootDrift (F.lam i) ≤ totalDrift C.Pc := by
  have h1 : ∑ i, rootDrift (F.lam i) =
      ((C.Pc.roots.filter (fun a ↦ η < rootDrift a)).map rootDrift).sum := by
    rw [← F.lam_spec, Multiset.map_map]; rfl
  rw [h1, totalDrift]
  conv_rhs => rw [← Multiset.filter_add_not (fun a ↦ η < rootDrift a) C.Pc.roots]
  rw [Multiset.map_add, Multiset.sum_add]
  have : 0 ≤ ((C.Pc.roots.filter (fun a ↦ ¬ η < rootDrift a)).map rootDrift).sum :=
    Multiset.sum_nonneg (fun x hx ↦ by
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _)
  linarith

theorem K_le : (F.K : ℝ) ≤ totalDrift C.Pc / η := by
  rw [le_div_iff₀ F.eta_pos]
  calc (F.K : ℝ) * η = ∑ _i : Fin F.K, η := by simp
    _ ≤ ∑ i, rootDrift (F.lam i) := sum_le_sum (fun i _ ↦ (F.drift_lam i).le)
    _ ≤ _ := F.sum_drift_le

theorem lam_eq (i : Fin F.K) : F.lam i = -Complex.exp (rootZeta (F.lam i)) := by
  rw [rootZeta, Complex.exp_log (neg_ne_zero.mpr (F.lam_ne_zero i)), neg_neg]

theorem rootDrift_lam_eq (i : Fin F.K) : rootDrift (F.lam i) = |(rootZeta (F.lam i)).re| := by
  rw [rootDrift, rootZeta, Complex.log_re, norm_neg]

theorem factor_ratio (i : Fin F.K) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - (F.lam i)⁻¹ * z‖ ≤ Real.exp (rootDrift (F.lam i) + F.tau i) * ‖1 - (F.mu i)⁻¹ * z‖ := by
  have hl := F.lam_eq i
  have hd := F.rootDrift_lam_eq i
  set ζ := rootZeta (F.lam i) with hζ
  set ς : ℂ := -(Complex.exp (-((ζ.im : ℂ) * Complex.I)) * z) with hςdef
  have hς : ‖ς‖ = 1 := by
    rw [hςdef, norm_neg, norm_mul, hz, mul_one, show -((ζ.im : ℂ) * Complex.I) =
      ((-ζ.im : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hsplit : ∀ t : ℝ, Complex.exp (-((t : ℂ) + (ζ.im : ℂ) * Complex.I)) =
      (Real.exp (-t) : ℂ) * Complex.exp (-((ζ.im : ℂ) * Complex.I)) := by
    intro t; rw [neg_add, Complex.exp_add, Complex.ofReal_exp]; push_cast; ring
  have e1 : (F.lam i)⁻¹ * z = (Real.exp (-ζ.re) : ℂ) * ς := by
    have hζ' : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
    rw [hl, inv_neg, ← Complex.exp_neg]
    conv_lhs => rw [hζ', hsplit]
    rw [hςdef]; ring
  have e2 : (F.mu i)⁻¹ * z = (Real.exp (-F.tau i) : ℂ) * ς := by
    rw [FilterData.mu, inv_neg, ← Complex.exp_neg, hsplit, hςdef]; ring
  rw [e1, e2, hd]
  exact filter_factor_ratio (by rw [← hd]; exact (le_max_left _ _).trans (F.tau_lower i))
    (F.tau_pos i) hς

theorem norm_mu_inv_lt (i : Fin F.K) : ‖(F.mu i)⁻¹‖ < 1 := by
  rw [FilterData.mu, norm_inv, norm_neg, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (F.tau_pos i))

theorem Df_eval_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : F.Df.eval z ≠ 0 := by
  rw [FilterData.Df, filterPoly, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h
  have h1 : (F.mu i)⁻¹ * z = 1 := by linear_combination -h
  have h2 : ‖(F.mu i)⁻¹ * z‖ < 1 := by
    rw [norm_mul]
    calc ‖(F.mu i)⁻¹‖ * ‖z‖ ≤ ‖(F.mu i)⁻¹‖ := mul_le_of_le_one_right (norm_nonneg _) hz
      _ < 1 := F.norm_mu_inv_lt i
  rw [h1, norm_one] at h2; exact lt_irrefl _ h2

theorem ratio_bound {z : ℂ} (hz : ‖z‖ = 1) :
    ‖F.Cf.eval z / F.Df.eval z‖ ≤ Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K) := by
  have hD := F.Df_eval_ne_zero hz.le
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hD)]
  have hprod : ‖F.Cf.eval z‖ ≤ Real.exp (∑ i, (rootDrift (F.lam i) + F.tau i)) *
      ‖F.Df.eval z‖ := by
    simp only [FilterData.Cf, FilterData.Df, filterPoly, eval_prod, eval_sub, eval_one, eval_mul,
      eval_C, eval_X, norm_prod, Real.exp_sum, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ F.factor_ratio i hz)
  refine hprod.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hτ : ∀ i, F.tau i ≤ 4 * rootDrift (F.lam i) + 2 * W.sigma := by
    intro i
    have := F.tau_upper i
    have hd0 : 0 ≤ rootDrift (F.lam i) := abs_nonneg _
    have hσ := F.sigma_pos
    have h1 : max (2 * rootDrift (F.lam i)) W.sigma ≤ 2 * rootDrift (F.lam i) + W.sigma :=
      max_le (by linarith) (by linarith)
    linarith
  calc ∑ i, (rootDrift (F.lam i) + F.tau i) ≤
        ∑ i, (5 * rootDrift (F.lam i) + 2 * W.sigma) :=
        sum_le_sum (fun i _ ↦ by linarith [hτ i])
    _ = 5 * ∑ i, rootDrift (F.lam i) + 2 * W.sigma * F.K := by
        rw [sum_add_distrib, ← mul_sum]; simp; ring
    _ ≤ _ := by linarith [F.sum_drift_le]

theorem Df_coeff_zero : F.Df.coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]; exact F.Df_eval_ne_zero (by simp)

theorem phi_eq (j : ℕ) :
    F.phi j = analyticTaylorCoeff (fun z ↦ F.Cf.eval z / F.Df.eval z) j :=
  rationalCoeff_eq_analyticTaylorCoeff _ _ F.Df_coeff_zero j

theorem analyticOnNhd_ratio :
    AnalyticOnNhd ℂ (fun z ↦ F.Cf.eval z / F.Df.eval z) (Metric.closedBall 0 1) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  exact (F.Cf.differentiable.analyticAt z).div (F.Df.differentiable.analyticAt z)
    (F.Df_eval_ne_zero hz)

theorem hasSum_phi_sq : HasSum (fun j ↦ ‖F.phi j‖ ^ 2)
    (∫ t, ‖F.Cf.eval (unitCircleParam t) / F.Df.eval (unitCircleParam t)‖ ^ 2
      ∂AddCircle.haarAddCircle) := by
  simpa only [F.phi_eq] using hasSum_sq_analyticTaylorCoeff F.analyticOnNhd_ratio

theorem tsum_phi_sq_le :
    ∑' j, ‖F.phi j‖ ^ 2 ≤ Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K) ^ 2 := by
  rw [F.hasSum_phi_sq.tsum_eq]
  calc _ ≤ ∫ _t : AddCircle (1 : ℝ),
        Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K) ^ 2 ∂AddCircle.haarAddCircle :=
        MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun t ↦
            pow_le_pow_left₀ (norm_nonneg _) (F.ratio_bound (norm_unitCircleParam t)) 2)
    _ = _ := by simp

theorem norm_Z_le (k : ℤ) : ‖S.Z k‖ ≤ 1 := by
  unfold Standing.Z signWord
  split_ifs with h
  · cases S.F ⟨k.toNat, by omega⟩ <;> simp [boolValue]
  · simp

theorem norm_X_le (k : ℤ) :
    ‖F.X k‖ ≤ Real.sqrt (n + 1) * Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K) := by
  set E := Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K)
  have h1 : ‖F.X k‖ ≤ ∑ j ∈ range (n + 1), ‖F.phi j‖ := by
    rw [FilterData.X]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_Z_le _)
  have h2 : (∑ j ∈ range (n + 1), ‖F.phi j‖) ^ 2 ≤ (n + 1) * E ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := range (n + 1)) (f := fun j ↦ ‖F.phi j‖)
    rw [card_range] at hcs
    have hpart : ∑ j ∈ range (n + 1), ‖F.phi j‖ ^ 2 ≤ ∑' j, ‖F.phi j‖ ^ 2 :=
      sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (F.hasSum_phi_sq.summable.hasSum)
    have := F.tsum_phi_sq_le
    push_cast at hcs
    nlinarith
  have h3 : ∑ j ∈ range (n + 1), ‖F.phi j‖ ≤ Real.sqrt (n + 1) * E := by
    have hE : 0 ≤ E := (Real.exp_pos _).le
    rw [← Real.sqrt_sq hE, ← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le h2
  exact h1.trans h3

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mem_retained {a : ℂ} : a ∈ F.retained ↔ a ∈ C.Pc.roots ∧ rootDrift a ≤ η := by
  simp [FilterData.retained]

theorem Cf_eq_oneSubProd : F.Cf = oneSubProd ((Finset.univ.val.map F.lam).map (·⁻¹)) := by
  rw [FilterData.Cf, filterPoly, oneSubProd, Multiset.map_map, Multiset.map_map]; rfl

theorem roots_Cf : F.Cf.roots = C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
  rw [F.Cf_eq_oneSubProd, roots_oneSubProd_inv]
  · exact F.lam_spec
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    exact F.lam_ne_zero i

theorem Cf_ne_zero : F.Cf ≠ 0 := by
  intro h
  have : F.Cf.eval 0 = 1 := by
    rw [F.Cf_eq_oneSubProd, eval_oneSubProd]
    simp only [mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow]
  rw [h, eval_zero] at this; exact zero_ne_one this

theorem retained_eval_Cf_ne {a : ℂ} (ha : a ∈ F.retained) : F.Cf.eval a ≠ 0 := by
  intro h
  have hr : a ∈ F.Cf.roots := (mem_roots F.Cf_ne_zero).mpr h
  rw [F.roots_Cf, Multiset.mem_filter] at hr
  have := (F.mem_retained.mp ha).2
  linarith [hr.2]

theorem retained_eval_Df_ne {a : ℂ} (ha : a ∈ F.retained) : F.Df.eval a ≠ 0 := by
  obtain ⟨ha1, ha2⟩ := F.mem_retained.mp ha
  have ha0 : a ≠ 0 := by
    intro h; rw [h] at ha1
    exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp ha1)
  have hna : ‖a‖ ≤ Real.exp η := by
    have h1 : Real.log ‖a‖ ≤ η := (le_abs_self _).trans ha2
    calc ‖a‖ = Real.exp (Real.log ‖a‖) := (Real.exp_log (norm_pos_iff.mpr ha0)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h1
  rw [FilterData.Df, filterPoly, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  intro h
  have h1 : (F.mu i)⁻¹ * a = 1 := by linear_combination -h
  have hτ : η < F.tau i := by
    have := F.eta_le; have := F.sigma_pos
    have h2 := (le_max_right _ _).trans (F.tau_lower i)
    linarith
  have h2 : ‖(F.mu i)⁻¹ * a‖ < 1 := by
    rw [norm_mul, FilterData.mu, norm_inv, norm_neg, Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
    exact lt_of_le_of_lt hna (Real.exp_lt_exp.mpr hτ)
  rw [h1, norm_one] at h2; exact lt_irrefl _ h2

theorem isCoprime_Pret_Cf : IsCoprime F.Pret F.Cf :=
  isCoprime_rootPart_of_eval_ne fun _ ha ↦ F.retained_eval_Cf_ne ha

theorem isCoprime_Pret_Df : IsCoprime F.Pret F.Df :=
  isCoprime_rootPart_of_eval_ne fun _ ha ↦ F.retained_eval_Df_ne ha

theorem yret_minimal : IsMinimalPolynomial F.yret F.Pret :=
  C.minimal_complex.component F.retained

theorem hermite_spec : F.Pret ∣ F.Df * F.hermite - F.Cf := by
  apply Classical.epsilon_spec (p := fun R : ℂ[X] ↦ F.Pret ∣ F.Df * R - F.Cf)
  obtain ⟨u, w, h⟩ := F.isCoprime_Pret_Df
  exact ⟨w * F.Cf, ⟨-u * F.Cf, by linear_combination F.Cf * h⟩⟩

theorem aeval_Pret_yret : aeval sequenceShift F.Pret F.yret = 0 :=
  twoSidedPolynomialRecurrence_iff_aeval.mp F.yret_minimal.2.1

theorem Df_v : aeval sequenceShift F.Df F.v = aeval sequenceShift F.Cf F.yret := by
  obtain ⟨q, hq⟩ := F.hermite_spec
  rw [FilterData.v, ← Module.End.mul_apply, ← map_mul,
    show F.Df * F.hermite = F.Cf + F.Pret * q by linear_combination hq, map_add,
    LinearMap.add_apply, mul_comm, map_mul, Module.End.mul_apply, F.aeval_Pret_yret, map_zero,
    add_zero]

theorem rootCompl_dvd_Cf : rootCompl C.Pc F.retained ∣ F.Cf := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr hab)))
  · intro a ha
    rw [Finset.mem_sdiff, Multiset.mem_toFinset] at ha
    rw [le_rootMultiplicity_iff F.Cf_ne_zero |>.symm, ← count_roots, ← count_roots, F.roots_Cf,
      Multiset.count_filter_of_pos]
    have : ¬ rootDrift a ≤ η := fun h ↦ ha.2 (F.mem_retained.mpr ⟨ha.1, h⟩)
    linarith [not_le.mp this]

theorem Cf_y_eq : aeval sequenceShift F.Cf C.yc = aeval sequenceShift F.Cf F.yret := by
  obtain ⟨-, h2, -⟩ := seqComponent_spec C.Pc_monic C.minimal_complex.2.1 F.retained
  rw [twoSidedPolynomialRecurrence_iff_aeval] at h2
  obtain ⟨q, hq⟩ := F.rootCompl_dvd_Cf
  have : aeval sequenceShift F.Cf (C.yc - F.yret) = 0 := by
    rw [hq, mul_comm, map_mul, Module.End.mul_apply]
    change aeval sequenceShift q (aeval sequenceShift (rootCompl C.Pc F.retained)
      (C.yc - seqComponent C.Pc F.retained C.yc)) = 0
    rw [h2, map_zero]
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem v_minimal : IsMinimalPolynomial F.v F.Pret := by
  refine ⟨monic_rootPart _ _, ?_, fun Q hQ ↦ ?_⟩
  · rw [twoSidedPolynomialRecurrence_iff_aeval, FilterData.v, ← Module.End.mul_apply,
      ← map_mul, mul_comm, map_mul, Module.End.mul_apply, F.aeval_Pret_yret, map_zero]
  · rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ
    have h1 : TwoSidedPolynomialRecurrence F.yret (Q * F.Cf) := by
      rw [twoSidedPolynomialRecurrence_iff_aeval, map_mul, Module.End.mul_apply, ← F.Df_v,
        ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hQ, map_zero]
    exact F.isCoprime_Pret_Cf.dvd_of_dvd_mul_right (F.yret_minimal.2.2 _ h1)

theorem v_annihilated (A : ShortAnnihilator C) :
    TwoSidedPolynomialRecurrence F.v A.Ac := by
  have h1 : F.Pret ∣ C.Pc := ⟨rootCompl C.Pc F.retained,
    monic_eq_rootPart_mul_rootCompl C.Pc_monic F.retained⟩
  exact F.v_minimal.2.1.of_dvd (h1.trans A.dvd_complex)

end FilterData

/-- Lemma `lem:filter-properties`. -/
theorem filter_properties {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)
    (A : ShortAnnihilator C) :
    -- (a)
    ((F.K : ℝ) ≤ totalDrift C.Pc / η ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖F.Cf.eval z / F.Df.eval z‖ ≤
        Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K)) ∧
      (∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤
        Real.sqrt (n + 1) * Real.exp (5 * totalDrift C.Pc + 2 * W.sigma * F.K))) ∧
    -- (b)
    (∀ f : ℂ[X], f.degree < deficitScale Λs n → F.Dsharp ∣ binTransform n f →
      testPairing n f F.X = 0) ∧
    -- (c)
    (IsMinimalPolynomial F.v F.Pret ∧ TwoSidedPolynomialRecurrence F.v A.Ac ∧
      aeval sequenceShift F.Df F.v = aeval sequenceShift F.Cf C.yc) ∧
    -- (d) and (e)
    (F.K + 1 < W.u → ∃ ω : ℤ → ℂ, TwoSidedPolynomialRecurrence ω F.Df ∧
      (∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → F.X k = F.v k + ω k) ∧
      (W.HasDefect → F.X W.t - F.v W.t = W.e + ω W.t)) := by
  refine ⟨⟨F.K_le, fun z hz ↦ F.ratio_bound hz, fun k _ ↦ F.norm_X_le k⟩,
    fun f hf hdvd ↦ F.tests_vanish f hf hdvd,
    ⟨F.v_minimal, F.v_annihilated A, F.Df_v.trans F.Cf_y_eq.symm⟩, fun hK ↦ ?_⟩
  obtain ⟨ω, h1, h2, h3⟩ := F.exists_omega hK
  exact ⟨ω, h1, h2, fun _ ↦ h3⟩

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

theorem cEta_pos : 0 < cEta := by
  unfold cEta; have := cOne_pos; positivity

theorem hgtCK_pos : 0 < hgtCK := by
  unfold hgtCK; have := standingConsts.CT_pos; have := cOne_pos; have := cEta_pos; positivity

theorem hgtC1_ge : 40 / cOne ≤ hgtC1 := by
  have hc1 := cOne_pos
  have h1 : 0 ≤ Real.log (4 * CDeg) := Real.log_nonneg (by have := one_le_CDeg; linarith)
  have h2 := standingConsts.Ch_pos
  have h3 := hgtCK_pos
  unfold hgtC1
  have : (Real.log (4 * CDeg) + 10 + standingConsts.Ch) * (4 / cOne) ≥ 10 * (4 / cOne) := by
    gcongr; linarith
  have h4 : 0 ≤ 2 * standingConsts.Ch / cOne := by positivity
  linarith [show 10 * (4 / cOne) = 40 / cOne by ring]

theorem cEta_le : cEta ≤ 1 / 400 := by
  unfold cEta; have := min_le_left 1 cOne; linarith

theorem heights_constants :
    0 ≤ hgtC1 ∧ hgtC1 ≤ hgtC2 ∧ hgtC2 ≤ hgtCE ∧ hgtC3 + 4 / cOne ≤ hgtCE ∧ hgtCf ≤ hgtCE := by
  have hc1 := cOne_pos
  have hcη := cEta_pos
  have hCK := hgtCK_pos
  have hCD := one_le_CDeg
  have hCh := standingConsts.Ch_pos
  -- comparison of the constants
  have hC1n : 0 ≤ hgtC1 := le_trans (by positivity) hgtC1_ge
  have hC12 : hgtC1 ≤ hgtC2 := by
    unfold hgtC2; have : 0 ≤ 16 / cOne := by positivity
    linarith
  have hlog16 : 0 ≤ Real.log (16 * CDeg / cOne + 1) := Real.log_nonneg (by
    have : 0 ≤ 16 * CDeg / cOne := by positivity
    linarith)
  have hC3n : 0 ≤ hgtC3 := by
    unfold hgtC3
    have : 0 ≤ (Real.log (16 * CDeg / cOne + 1) + 5 + standingConsts.Ch) * (4 / cOne) := by
      positivity
    have : 0 ≤ 64 * standingConsts.Ch / cOne := by positivity
    linarith
  have hlogf1 : 0 ≤ Real.log (2 * CDeg) := Real.log_nonneg (by linarith)
  have hlogf2 : 0 ≤ Real.log (1 / (4 * cEta ^ 2)) := Real.log_nonneg (by
    have := cEta_le
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hCfn : 0 ≤ hgtCf := by
    unfold hgtCf
    have : 0 ≤ standingConsts.Ch / cEta := by positivity
    linarith
  have hC2n : 0 ≤ hgtC2 := hC1n.trans hC12
  have hCE2 : hgtC2 ≤ hgtCE := by
    unfold hgtCE; have : 0 ≤ 4 / cOne := by positivity
    linarith
  have hCE3 : hgtC3 + 4 / cOne ≤ hgtCE := by unfold hgtCE; linarith
  have hCEf : hgtCf ≤ hgtCE := by
    unfold hgtCE; have : 0 ≤ 4 / cOne := by positivity
    linarith
  exact ⟨hC1n, hC12, hCE2, hCE3, hCEf⟩

theorem hgtCE_pos : 0 < hgtCE := by
  obtain ⟨hC1n, hC12, hCE2, -, -⟩ := heights_constants
  have h1 := hgtC1_ge
  have : 0 < 40 / cOne := by have := cOne_pos; positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem sa_adm {αt κ w M c₁ cη : ℝ} (hM : 0 < M) (hw : 1 ≤ w)
    (hcη : cη ≤ c₁ / 400) (hκlo : c₁ * w / (4 * M) ≤ κ) (hαlo : 1.99 * κ ≤ αt)
    (hαhi : αt ≤ 2.02 * κ) : cη / M ≤ αt / (160 * w) ∧ αt / (160 * w) ≤ κ / 8 := by
  have hw0 : 0 < w := by linarith
  have hκ : c₁ * w ≤ κ * (4 * M) := (div_le_iff₀ (by positivity)).mp hκlo
  constructor
  · rw [div_le_div_iff₀ hM (by positivity)]
    have h1 : cη * (160 * w) ≤ c₁ / 400 * (160 * w) :=
      mul_le_mul_of_nonneg_right hcη (by positivity)
    have h2 : 1.99 * κ * M ≤ αt * M := mul_le_mul_of_nonneg_right hαlo hM.le
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have hκ0 : 0 ≤ κ := by nlinarith
    nlinarith

variable {W : WorkingBlock C} {η : ℝ}

theorem exists_log_le_sqrt {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → Real.log x ≤ δ * Real.sqrt x := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).def hδ
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (h.and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨X₀, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hX₀ x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h2),
    abs_of_nonneg (by positivity)] at h1
  rwa [Real.sqrt_eq_rpow]

set_option maxHeartbeats 800000 in
-- the filters collect many facts from earlier sections
/-- Theorem `thm:endpoint-comparison`. -/
theorem endpoint_comparison__sol :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C), W.HasDefect → (W.u : ℝ) ≤ n / 128 →
      ∀ (F : FilterData C W W.etaS) (α : ℝ), IsFarAngle farConst F W.tauS W.alphaOne α →
      (F.Pret.roots.filter (fun a ↦ rootAngle a < α)).card ≤ mEnd Λs n → False := by
  have hc1 := cOne_pos
  have hc1' : cOne ≤ 1 / 2 := by
    unfold cOne
    have : Real.exp (-(3 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hcηle : cEta ≤ cOne / 400 := by
    unfold cEta; have := min_le_right 1 cOne; linarith
  have hCE := hgtCE_pos
  have hCK := hgtCK_pos
  have hCh := standingConsts.Ch_pos
  have hCF : 0 ≤ farConst := (Classical.epsilon_spec far_sector).1.le
  set cS : ℝ := cOne ^ 2 / 4 with hcS
  have hcS0 : 0 < cS := by positivity
  obtain ⟨X₀, hX₀⟩ := exists_log_le_sqrt (δ := 0.05 * cS) (by positivity)
  set s₀ : ℝ := max (max (2 * (standingConsts.Ch + hgtCE + hgtCK + 11))
    (8 * (standingConsts.Ch + 6) / cOne)) (max (Real.exp 200 / cS) (107 / (0.03635 * cS)))
    with hs₀
  set Λd : ℝ := (standingConsts.Ch + 4 + 0.0505 * farConst * cOne) / (0.03635 * cS) with hΛd
  filter_upwards [filtered_defect_heights_prime, standingBoundsHold, exists_shortAnnihilator,
    integral_defect, agreement_parameter_ranges, defect_angle_range,
    eventually_ge_atTop (max (max 1 X₀) (max (s₀ ^ 2) Λd))] with Λs hH hstb hsa hid hapr hdar hΛ
  have hΛ1 : 1 ≤ Λs := (le_max_left _ _).trans ((le_max_left _ _).trans hΛ)
  have hΛX : X₀ ≤ Λs := (le_max_right _ _).trans ((le_max_left _ _).trans hΛ)
  have hΛs₀ : s₀ ^ 2 ≤ Λs := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have hΛd' : Λd ≤ Λs := (le_max_right _ _).trans ((le_max_right _ _).trans hΛ)
  filter_upwards [hH, hstb, hsa, hid, hapr, hdar, eventually_scale_comparison hΛ1]
    with n hH hstb hsa hid hapr hdar hsc
  intro S C W hD hu F α hαF hNs
  obtain ⟨A⟩ := hsa S C
  obtain ⟨hw1, hSlo, hShi, hκlo, hκhi⟩ := hapr S C W
  obtain ⟨hαlo, hαhi⟩ := hdar S C W hu
  obtain ⟨hM2n, hM3R, hn4, hΛlo, hΛhi, hr⟩ := hsc
  have hM2 : (2 : ℝ) ≤ (scaleM Λs n : ℝ) := by exact_mod_cast hM2n
  have hM0 : (0 : ℝ) < (scaleM Λs n : ℝ) := by linarith
  have h2t := W.two_t_lt
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hκ0 : 0 < W.kappa := by
    have h2 : 0 < cOne * W.w / (4 * scaleM Λs n) :=
      div_pos (mul_pos hc1 (by linarith)) (by positivity)
    linarith
  have hκ128 : W.kappa ≤ 1 / 128 := by
    rw [WorkingBlock.kappa, div_le_iff₀ hn0]; linarith
  have hηs_eq : W.etaS = defectAngle n W.t / (160 * W.w) := by
    change W.epsW * defectAngle n W.t / 4 / 4 = _
    rw [show W.epsW = 1 / (10 * W.w) from rfl]; field_simp; ring
  have hadm : W.Admissible W.etaS := by
    obtain ⟨h1, h2⟩ := sa_adm hM0 hw1 hcηle hκlo hαlo hαhi
    exact ⟨hηs_eq ▸ h1, hηs_eq ▸ h2⟩
  obtain ⟨⟨hK1, hK2, hKu, hXb⟩, -, ⟨hEc1, -⟩, ⟨hd1, hd2, hd3, hqle, hqinv⟩, he, -⟩ :=
    hH S C W W.etaS hadm F
  obtain ⟨⟨hdle, hdAlt, hdJ, hJu, hu4, hhA⟩, -, -, -⟩ := hstb S C W A
  obtain ⟨mi, hmi0, hA0e, -⟩ := hid S C W hD A
  obtain ⟨ω, -, -, hEt, hωt⟩ := he hD
  -- the natural-number facts
  have hdpos : (1 : ℝ) ≤ C.d := by exact_mod_cast C.degree_pos
  have hdA : (A.Ac.natDegree : ℝ) < 2 * C.d := by
    rw [ShortAnnihilator.natDegree_Ac]; exact_mod_cast hdAlt
  have hdAu : 4 * (A.Ac.natDegree : ℝ) < W.u := by linarith
  have hu8 : (8 : ℝ) < W.u := by linarith
  have hdAu' : 4 * A.Ac.natDegree < n - 2 * W.t := by exact_mod_cast hdAu
  have hu8' : 8 < n - 2 * W.t := by exact_mod_cast hu8
  have hnb : W.t + A.Ac.natDegree < n / 2 := by omega
  have ht1 : 1 ≤ W.t := by
    have : ((n - 2 * W.t : ℕ) : ℝ) < n := by
      have : ((n - 2 * W.t : ℕ) : ℝ) ≤ n / 128 := hu
      linarith
    have : n - 2 * W.t < n := by exact_mod_cast this
    omega
  -- the parameters
  have hℓ1 : 1 < ellOf n := ellOf_gt_one n
  have hKle : (F.K : ℝ) ≤ hgtCK * scaleM Λs n * ellOf n / (scaleLam Λs n * W.w) :=
    hK1.trans hK2
  obtain ⟨hm1R, hmH, hκm, hSgm, hKm, hX3, hrnR⟩ := endpoint_params_all (m := mEnd Λs n)
    (H₀ := hgtCE * scaleM Λs n * ellOf n / W.w) hc1 hc1' hCE.le hCK.le hCh.le hCF hX₀
    (hΛX.trans hΛlo) (hΛs₀.trans hΛlo) (hΛd'.trans hΛlo) hM2 hℓ1 hr rfl hw1 hSlo hShi hκlo rfl
    hKle
  have hm1 : 1 ≤ mEnd Λs n := by exact_mod_cast hm1R
  have hKm' : F.K ≤ mEnd Λs n := by exact_mod_cast hKm
  have hrn : 23 * mEnd Λs n < deficitScale Λs n := by exact_mod_cast hrnR
  have hrnn : deficitScale Λs n ≤ n := S.deficit_ge.trans (Nat.sub_le _ _)
  have hhA' : Real.log (coeffL1Norm A.Ac) ≤ standingConsts.Ch * ellOf n :=
    (le_max_right _ _).trans hhA
  exact endpoint_contradiction F hαF A hNs ht1 hu hu8' hnb hκ0 hκ128 hw1 hκhi hM0 hαlo hαhi
    hXb hEc1 hd1 hd2 hd3 hqle hqinv hEt hωt hCh.le hhA' hmi0 hA0e hm1 hmH hκm hSgm hKm' hX3 hCF
    hc1 (filter_properties F A).2.1 hrn hrnn

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.endpoint_comparison__sol := @SymBoolFunc.endpoint_comparison__sol
