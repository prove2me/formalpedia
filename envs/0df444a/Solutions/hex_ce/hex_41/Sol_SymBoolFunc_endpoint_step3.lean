-- Prove2me | solution 1 for SymBoolFunc.endpoint_step3
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:58.267951+00:00
-- url     : https://prove2.me/submissions/7a4d6046-8f4e-485b-b9a2-9a182b7392ac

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
import Theorems.hex_5d.hex_a9.Thm_SymBoolFunc_norm_annCoeff_le
import Theorems.hex_b6.hex_21.Thm_SymBoolFunc_norm_binTransform_endpointTest_le
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace SymBoolFunc

open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

theorem polynomial_eq_of_eval_eq_off_one (P Q : K[X])
    (h : ∀ ν : K, ν ≠ 1 → P.eval ν = Q.eval ν) : P = Q := by
  apply P.eq_of_infinite_eval_eq Q
  apply (Set.finite_singleton (1 : K)).infinite_compl.mono
  intro ν hν
  exact h ν (by simpa using hν)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem natDegree_binTransform_le (n : ℕ) (f : ℂ[X]) : (binTransform n f).natDegree ≤ n := by
  unfold binTransform
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hl1 : (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)).natDegree ≤ 1 := by compute_degree
  have hl2 : (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)).natDegree ≤ 1 := by compute_degree
  calc _ ≤ (0 + k * 1) + (n - k) * 1 := by
        refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) ?_)
        · exact add_le_add (natDegree_C (R := ℂ) _).le
            ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ hl1))
        · exact (natDegree_pow_le).trans (Nat.mul_le_mul_left _ hl2)
    _ = n := by omega

/-- Lemma `lem:binomial-transform`(b): `S_f(z) = (1-z)^n (B f)(x(z))` for `z ≠ 1`. -/
theorem testGF_eval {n : ℕ} (hn : 0 < n) (f : ℂ[X]) {z : ℂ} (hz : z ≠ 1) :
    (testGF n f).eval z = (1 - z) ^ n * (binTransform n f).eval (xCoord n z) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h1 : 1 / (2 * n : ℂ) * (n - xCoord n z) = -z / (1 - z) := by
    unfold xCoord; field_simp; ring
  have h2 : 1 / (2 * n : ℂ) * (n + xCoord n z) = 1 / (1 - z) := by
    unfold xCoord; field_simp; ring
  simp only [testGF, binTransform, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    eval_add, h1, h2, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit : (1 - z) ^ n = (1 - z) ^ k * (1 - z) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hsplit, div_pow, div_pow, one_pow]
  field_simp
  rw [neg_pow]
  ring

/-- `M_{n,k}(G)(z) = ∑_{i ≤ k} G_i (n(1+z))^i (1-z)^{k-i}`, the polynomial `(1-z)^k G(x(z))`. -/
noncomputable def mobiusPoly (n k : ℕ) (G : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (k + 1), C (G.coeff i) * (C (n : ℂ) * (1 + X)) ^ i * (1 - X) ^ (k - i)

theorem mobiusPoly_eval (n : ℕ) {k : ℕ} {G : ℂ[X]} (hG : G.natDegree ≤ k) {z : ℂ}
    (hz : z ≠ 1) : (mobiusPoly n k G).eval z = (1 - z) ^ k * G.eval (xCoord n z) := by
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  rw [mobiusPoly, eval_finsetSum, G.eval_eq_sum_range' (Nat.lt_succ_of_le hG), mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, eval_sub, xCoord]
  rw [div_pow, show (1 - z) ^ k = (1 - z) ^ (k - i) * (1 - z) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hi']]
  field_simp

theorem testGF_eq_mobiusPoly {n : ℕ} (hn : 0 < n) (f : ℂ[X]) :
    testGF n f = mobiusPoly n n (binTransform n f) := by
  apply polynomial_eq_of_eval_eq_off_one
  intro z hz
  rw [testGF_eval hn f hz, mobiusPoly_eval n (natDegree_binTransform_le n f) hz]

theorem xCoord_sub_mul {n : ℕ} {lam z : ℂ} (hl : lam ≠ 1) (hz : z ≠ 1) :
    (1 - z) * (xCoord n z - xCoord n lam) = (n + xCoord n lam) * (z - lam) := by
  have h1 : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold xCoord
  field_simp
  ring

theorem mobiusPoly_dvd {n : ℕ} {G : ℂ[X]} (hG : G.natDegree ≤ n) {lam : ℂ}
    (hl : lam ≠ 1) {m : ℕ} (hdvd : (X - C (xCoord n lam)) ^ m ∣ G) :
    (X - C lam) ^ m ∣ mobiusPoly n n G := by
  obtain ⟨Q, rfl⟩ := hdvd
  by_cases hQ : Q = 0
  · subst hQ
    simp [mobiusPoly]
  have hdeg : ((X - C (xCoord n lam)) ^ m * Q).natDegree = m + Q.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hQ, natDegree_pow, natDegree_X_sub_C,
      mul_one]
  have hQd : Q.natDegree ≤ n - m := by omega
  refine ⟨C ((n : ℂ) + xCoord n lam) ^ m * mobiusPoly n (n - m) Q, ?_⟩
  apply polynomial_eq_of_eval_eq_off_one
  intro z hz
  rw [mobiusPoly_eval n hG hz]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  rw [mobiusPoly_eval n hQd hz]
  have hsplit : (1 - z) ^ n = (1 - z) ^ m * (1 - z) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have key := xCoord_sub_mul (n := n) hl hz
  calc (1 - z) ^ n * ((xCoord n z - xCoord n lam) ^ m * Q.eval (xCoord n z))
      = ((1 - z) * (xCoord n z - xCoord n lam)) ^ m *
          ((1 - z) ^ (n - m) * Q.eval (xCoord n z)) := by
        rw [hsplit, mul_pow]; ring
    _ = _ := by rw [key, mul_pow]; ring

theorem coeff_testGF (n : ℕ) (f : ℂ[X]) (k : ℕ) :
    (testGF n f).coeff k =
      if k ≤ n then (-1 : ℂ) ^ k * (n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k) else 0 := by
  rw [testGF, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Complex
open scoped Real

/-- `(b² - a²)/2 ≤ log cos a - log cos b` for `0 ≤ a ≤ b < π/2`. -/
theorem log_cos_gain {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < π / 2) :
    (b ^ 2 - a ^ 2) / 2 ≤ Real.log (Real.cos a) - Real.log (Real.cos b) := by
  let h : ℝ → ℝ := fun x ↦ -Real.log (Real.cos x) - x ^ 2 / 2
  have hcos : ∀ x ∈ Set.Ico 0 (π / 2), 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hderiv : ∀ x ∈ Set.Ico 0 (π / 2), HasDerivAt h (Real.tan x - x) x := by
    intro x hx
    have hc := hcos x hx
    have h1 : HasDerivAt (fun x ↦ Real.log (Real.cos x)) (-Real.sin x / Real.cos x) x := by
      have := (Real.hasDerivAt_cos x).log hc.ne'
      simpa [neg_div] using this
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    convert h1.neg.sub h2 using 1 <;> try with_reducible_and_instances rfl
    rw [Real.tan_eq_sin_div_cos]; ring
  have hmono : MonotoneOn h (Set.Ico 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (π / 2))
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hderiv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2⟩).deriv]
      linarith [Real.le_tan hx.1.le hx.2]
  have := hmono ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab
  simp only [h] at this
  linarith

/-- Lemma `lem:angles-and-weights`(a). -/
theorem angles_weights_gain (n : ℕ) {θ' α : ℝ} (h0 : 0 ≤ θ') (h1 : θ' < α) (h2 : α < π) :
    (n : ℝ) / 8 * (α ^ 2 - θ' ^ 2) ≤
      n * Real.log (Real.cos (θ' / 2) / Real.cos (α / 2)) := by
  have hg := log_cos_gain (a := θ' / 2) (b := α / 2) (by linarith) (by linarith) (by linarith)
  have hc1 : 0 < Real.cos (θ' / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.log_div hc1.ne' hc2.ne']
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem choose_add_one_le_two_pow {n t : ℕ} (ht : t < n) : n.choose t + 1 ≤ 2 ^ n := by
  rw [← Nat.sum_range_choose]
  have hsub : ({t, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  have := Finset.sum_le_sum_of_subset (f := fun k ↦ n.choose k) hsub
  rw [Finset.sum_pair (by omega), Nat.choose_self] at this
  exact this

/-- The characterizing properties of the defect angle in Definition `def:defect-angle`. -/
theorem defectAngle_spec {n t : ℕ} (ht : 2 * t < n) :
    0 < defectAngle n t ∧ defectAngle n t < π ∧
      (2 * Real.cos (defectAngle n t / 2)) ^ n = n.choose t := by
  have hn : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hC1 : (1 : ℝ) ≤ n.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have hC2 : (n.choose t : ℝ) < 2 ^ n := by
    have := choose_add_one_le_two_pow (n := n) (t := t) (by omega)
    have h : ((n.choose t + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h; linarith
  set r := (n.choose t : ℝ) ^ (1 / (n : ℝ)) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hC1 (by positivity)
  have hr2 : r < 2 := by
    have h2 : ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 2 := by
      rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) hn.ne']
    rw [← h2]
    exact Real.rpow_lt_rpow (by positivity) hC2 (by positivity)
  have hv0 : 0 < r / 2 := by linarith
  have hv1 : r / 2 < 1 := by linarith
  have hhalf : defectAngle n t / 2 = Real.arccos (r / 2) := by
    rw [defectAngle, ← hr]; ring
  refine ⟨?_, ?_, ?_⟩
  · have := Real.arccos_pos.mpr hv1
    rw [defectAngle, ← hr]; linarith
  · have := Real.arccos_lt_pi_div_two.mpr hv0
    rw [defectAngle, ← hr]; linarith
  · rw [hhalf, Real.cos_arccos (by linarith) hv1.le, show 2 * (r / 2) = r by ring, hr, one_div,
      Real.rpow_inv_natCast_pow (by positivity) hn.ne']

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

open Polynomial Finset

theorem coeffL1Norm_nonneg (P : ℂ[X]) : 0 ≤ coeffL1Norm P :=
  sum_nonneg (fun _ _ ↦ norm_nonneg _)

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

theorem aeval_sequenceShift_eq_range (P : ℂ[X]) {K : ℕ} (hP : P.natDegree ≤ K) (y : ℤ → ℂ)
    (k : ℤ) : aeval sequenceShift P y k = ∑ i ∈ range (K + 1), P.coeff i * y (k + i) := by
  rw [aeval_sequenceShift_apply, sum_over_range' P (fun _ ↦ mul_zero _) (K + 1) (by omega)]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

theorem natDegree_testGF_le (n : ℕ) (f : ℂ[X]) : (testGF n f).natDegree ≤ n := by
  rw [testGF]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

theorem testPairing_eq_aeval (n : ℕ) (f : ℂ[X]) (a : ℤ → ℂ) :
    testPairing n f a = aeval sequenceShift (testGF n f) a 0 := by
  rw [aeval_sequenceShift_eq_range _ (natDegree_testGF_le n f), testPairing]
  apply sum_congr rfl; intro k hk
  have : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [coeff_testGF, this, ↓reduceIte, zero_add]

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

include F in
theorem sigma_pos : 0 < W.sigma := by linarith [F.eta_pos, F.eta_le]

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

theorem v_minimal : IsMinimalPolynomial F.v F.Pret := by
  refine ⟨monic_rootPart _ _, ?_, fun Q hQ ↦ ?_⟩
  · rw [twoSidedPolynomialRecurrence_iff_aeval, FilterData.v, ← Module.End.mul_apply,
      ← map_mul, mul_comm, map_mul, Module.End.mul_apply, F.aeval_Pret_yret, map_zero]
  · rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ
    have h1 : TwoSidedPolynomialRecurrence F.yret (Q * F.Cf) := by
      rw [twoSidedPolynomialRecurrence_iff_aeval, map_mul, Module.End.mul_apply, ← F.Df_v,
        ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hQ, map_zero]
    exact F.isCoprime_Pret_Cf.dvd_of_dvd_mul_right (F.yret_minimal.2.2 _ h1)

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem eval_normRootPoly (u : ℂ) (Z : Multiset ℂ) (x : ℂ) :
    (normRootPoly u Z).eval x = (Z.map fun ζ ↦ (x - ζ) / (u - ζ)).prod := by
  rw [normRootPoly, eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun ζ _ ↦ ?_
  simp [div_eq_inv_mul]

theorem norm_eval_normRootPoly (u : ℂ) (Z : Multiset ℂ) (x : ℂ) :
    ‖(normRootPoly u Z).eval x‖ = (Z.map fun ζ ↦ ‖x - ζ‖ / ‖u - ζ‖).prod := by
  rw [eval_normRootPoly]
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih,
      norm_div]

/-- Upper bound from factor bounds. -/
theorem norm_eval_normRootPoly_le {u : ℂ} {Z : Multiset ℂ} {x : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ζ ∈ Z, ‖x - ζ‖ / ‖u - ζ‖ ≤ c) :
    ‖(normRootPoly u Z).eval x‖ ≤ c ^ Multiset.card Z := by
  rw [norm_eval_normRootPoly]
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (c ^ _) c]
    exact mul_le_mul (h a (Multiset.mem_cons_self a Z))
      (ih fun ζ hζ ↦ h ζ (Multiset.mem_cons_of_mem hζ))
      (Multiset.prod_nonneg fun y hy ↦ by obtain ⟨ζ, -, rfl⟩ := Multiset.mem_map.mp hy; positivity)
      hc

/-- A sub-multiset of zeros divides `Q`. -/
theorem prod_X_sub_C_dvd_normRootPoly {u : ℂ} {Z Z' : Multiset ℂ} (hZ' : Z' ≤ Z) :
    (Z'.map fun ζ ↦ X - C ζ).prod ∣ normRootPoly u Z := by
  obtain ⟨Z'', rfl⟩ := Multiset.le_iff_exists_add.mp hZ'
  rw [normRootPoly, Multiset.map_add, Multiset.prod_add]
  refine dvd_mul_of_dvd_left ?_ _
  have key : ∀ W : Multiset ℂ, (W.map fun ζ ↦ C (u - ζ)⁻¹ * (X - C ζ)).prod =
      C (W.map fun ζ ↦ (u - ζ)⁻¹).prod * (W.map fun ζ ↦ X - C ζ).prod := by
    intro W
    induction W using Multiset.induction with
    | empty => simp
    | cons a W ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, C_mul]; ring
  rw [key]
  exact dvd_mul_left _ _

section Bounds

variable {A : ℂ[X]} {n : ℕ} {u : ℝ} {Z : Multiset ℂ}

theorem eval_annApprox (A : ℂ[X]) (n : ℕ) (u : ℂ) (Z : Multiset ℂ) (NT : ℕ) (x : ℂ) :
    (annApprox A n u Z NT).eval x = (normRootPoly u Z).eval x * ∑ j ∈ range (NT + 1),
      rationalCoeff (annNum A n u) (annDen A n u Z) j * (x - u) ^ j := by
  simp [annApprox, eval_finsetSum]

/-- The bounds on the disk `|x| ≤ 15.5u`: `|Q| ≤ 20^{B_Q}` and
`|G_A| ≤ H_A 60^{B_Q} 34^{N_T+1}`. -/
theorem norm_annApprox_le (hu : 0 < u) (hZ : ∀ ζ ∈ Z, 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖)
    (NT : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 31 / 2 * u)
    (hZ20 : ∀ ζ ∈ Z, ‖x - ζ‖ ≤ 20 * ‖(u : ℂ) - ζ‖) :
    ‖(normRootPoly u Z).eval x‖ ≤ 20 ^ Multiset.card Z ∧
      ‖(annApprox A n u Z NT).eval x‖ ≤
        coeffL1Norm A * 60 ^ Multiset.card Z * 34 ^ (NT + 1) := by
  have hQ : ‖(normRootPoly u Z).eval x‖ ≤ 20 ^ Multiset.card Z := by
    refine norm_eval_normRootPoly_le (by norm_num) fun ζ hζ ↦ ?_
    have hpos : 0 < ‖(u : ℂ) - ζ‖ := lt_of_lt_of_le (by positivity) (hZ ζ hζ)
    rw [div_le_iff₀ hpos]; exact hZ20 ζ hζ
  refine ⟨hQ, ?_⟩
  have hxu : ‖x - u‖ ≤ 33 / 2 * u := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]; linarith)
  set B : ℝ := coeffL1Norm A * 3 ^ Multiset.card Z with hB
  have hB0 : 0 ≤ B := by positivity [coeffL1Norm_nonneg A]
  have hS : ‖∑ j ∈ range (NT + 1), rationalCoeff (annNum A n u) (annDen A n u Z) j *
      (x - u) ^ j‖ ≤ B * ∑ j ∈ range (NT + 1), (33 : ℝ) ^ j := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_pow]
    have h1 := norm_annCoeff_le (A := A) (n := n) hu hZ j
    have h2 : ‖x - u‖ ^ j ≤ (33 / 2 * u) ^ j := pow_le_pow_left₀ (norm_nonneg _) hxu j
    calc _ ≤ B * (2 / u) ^ j * (33 / 2 * u) ^ j := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = B * 33 ^ j := by rw [mul_assoc, ← mul_pow]; congr 2; field_simp
  have hgeom : ∑ j ∈ range (NT + 1), (33 : ℝ) ^ j ≤ 34 ^ (NT + 1) := by
    rw [geom_sum_eq (by norm_num)]
    have : (33 : ℝ) ^ (NT + 1) ≤ 34 ^ (NT + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h0 : (0 : ℝ) ≤ 33 ^ (NT + 1) := by positivity
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  rw [eval_annApprox, norm_mul]
  calc ‖(normRootPoly u Z).eval x‖ * ‖∑ j ∈ range (NT + 1),
        rationalCoeff (annNum A n u) (annDen A n u Z) j * (x - u) ^ j‖
      ≤ 20 ^ Multiset.card Z * (B * 34 ^ (NT + 1)) :=
        mul_le_mul hQ (hS.trans (mul_le_mul_of_nonneg_left hgeom hB0)) (norm_nonneg _)
          (by positivity)
    _ = coeffL1Norm A * 60 ^ Multiset.card Z * 34 ^ (NT + 1) := by
        rw [hB, show (60 : ℝ) = 20 * 3 by norm_num, mul_pow]; ring

theorem prod_X_sub_C_dvd_annApprox {A : ℂ[X]} {n : ℕ} {u : ℂ} {Z Z' : Multiset ℂ} (NT : ℕ)
    (hZ' : Z' ≤ Z) : (Z'.map fun ζ ↦ X - C ζ).prod ∣ annApprox A n u Z NT :=
  (prod_X_sub_C_dvd_normRootPoly hZ').trans (dvd_mul_right _ _)

end Bounds

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

/-- A test whose generating polynomial is divisible by `R` pairs to zero with every sequence
annihilated by `R`. -/
theorem testPairing_eq_zero_of_dvd {n : ℕ} {f R : ℂ[X]} {w : ℤ → ℂ}
    (hw : TwoSidedPolynomialRecurrence w R) (hR : R ∣ testGF n f) : testPairing n f w = 0 := by
  obtain ⟨T, hT⟩ := hR
  rw [testPairing_eq_aeval, hT, mul_comm, map_mul, Module.End.mul_apply,
    twoSidedPolynomialRecurrence_iff_aeval.mp hw, map_zero]
  rfl

/-- If the transform of `f` vanishes at the coordinates of the roots in `s` to their full
multiplicity in `P`, then `rootPart P s ∣ S_f`. -/
theorem rootPart_dvd_testGF {n : ℕ} (hn : 0 < n) {f P : ℂ[X]} {s : Finset ℂ}
    (h1 : ∀ a ∈ s, a ≠ 1)
    (hdvd : ∀ a ∈ s, (X - C (xCoord n a)) ^ P.rootMultiplicity a ∣ binTransform n f) :
    rootPart P s ∣ testGF n f := by
  rw [rootPart]
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hab
    exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
  · intro a ha
    rw [testGF_eq_mobiusPoly hn]
    exact mobiusPoly_dvd (natDegree_binTransform_le n f) (h1 a ha) (hdvd a ha)

theorem polyDiskNorm_le {G : ℂ[X]} {r M : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : ℂ, ‖x‖ ≤ r → ‖G.eval x‖ ≤ M) : polyDiskNorm G r ≤ M := by
  unfold polyDiskNorm
  refine csSup_le ⟨_, ⟨0, by simpa using hr, rfl⟩⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  exact h x (by simpa using hx)

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

/-- Step 3: the retained term, by Lemma `lem:far-sector` and the vanishing of the near-sector
part. -/
theorem retained_term_bound (F : FilterData C W η) {CF τ α₁ α : ℝ}
    (hαF : IsFarAngle CF F τ α₁ α) (hn : 0 < n) {fA : ℂ[X]}
    (hdeg : (fA.natDegree : ℝ) ≤ n * α₁ ^ 2 / 2)
    (h1 : ∀ a ∈ F.Pret.roots.toFinset.filter (fun a ↦ rootAngle a < α), a ≠ 1)
    (hvan : ∀ a ∈ F.Pret.roots.toFinset.filter (fun a ↦ rootAngle a < α),
      (X - Polynomial.C (xCoord n a)) ^ F.Pret.rootMultiplicity a ∣ binTransform n fA)
    {M0 : ℝ} (hα0 : 0 ≤ α) (hcos : 0 ≤ Real.cos (α / 2))
    (hM0 : ∀ x : ℂ, ‖x‖ ≤ 4 / 3 * n * α → ‖(binTransform n fA).eval x‖ ≤ M0) :
    ‖testPairing n fA F.v‖ ≤ (2 * Real.cos (α / 2)) ^ n * M0 *
      Real.exp (n * τ ^ 2 / 2 + CF * (scaleM Λs n : ℝ) ^ 2 * ellOf n * τ) := by
  obtain ⟨-, -, hfar⟩ := hαF
  have h := hfar fA hdeg
  have hPm : F.Pret.Monic := monic_rootPart _ _
  set s := F.Pret.roots.toFinset.filter (fun a ↦ rootAngle a < α) with hs
  have hnear : testPairing n fA (F.vNear α) = 0 := by
    have hrec := (seqComponent_spec hPm F.v_minimal.2.1 s).1
    exact testPairing_eq_zero_of_dvd hrec (rootPart_dvd_testGF hn h1 hvan)
  rw [hnear, sub_zero] at h
  refine h.trans ?_
  have hpd := polyDiskNorm_le (by positivity) hM0
  gcongr

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

/-- `(2 cos(α/2))^n ≤ C(n,t) e^{-n(α² - α_t²)/8}` for `α_t < α < π`. -/
theorem cos_pow_le_choose {n t : ℕ} (h2t : 2 * t < n) {α : ℝ} (hα1 : defectAngle n t < α)
    (hα2 : α < Real.pi) :
    (2 * Real.cos (α / 2)) ^ n ≤
      n.choose t * Real.exp (-(n / 8 * (α ^ 2 - defectAngle n t ^ 2))) := by
  obtain ⟨h0, -, hspec⟩ := defectAngle_spec h2t
  set αt := defectAngle n t with hαt
  have hg := angles_weights_gain n h0.le hα1 hα2
  have hc1 : 0 < Real.cos (αt / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hratio : (Real.cos (α / 2) / Real.cos (αt / 2)) ^ n ≤
      Real.exp (-(n / 8 * (α ^ 2 - αt ^ 2))) := by
    rw [← Real.exp_log (pow_pos (div_pos hc2 hc1) n), Real.exp_le_exp, Real.log_pow,
      Real.log_div hc2.ne' hc1.ne']
    rw [Real.log_div hc1.ne' hc2.ne'] at hg
    linarith
  calc (2 * Real.cos (α / 2)) ^ n = (2 * Real.cos (αt / 2)) ^ n *
        (Real.cos (α / 2) / Real.cos (αt / 2)) ^ n := by
        rw [← mul_pow]; congr 1; field_simp
    _ ≤ n.choose t * Real.exp (-(n / 8 * (α ^ 2 - αt ^ 2))) := by
        rw [hspec]; exact mul_le_mul_of_nonneg_left hratio (by positivity)

/-- Step 3 of Theorem `thm:endpoint-comparison`: the retained term. -/
theorem endpoint_step3__sol (F : FilterData C W η) {CF τ α₁ α : ℝ} (hαF : IsFarAngle CF F τ α₁ α)
    (A : ShortAnnihilator C) {m : ℕ} (hm1 : 1 ≤ m) (ht1 : 1 ≤ W.t)
    (hu128 : ((n - 2 * W.t : ℕ) : ℝ) ≤ n / 128) (hu1 : 1 ≤ n - 2 * W.t)
    (hmn : (m : ℝ) * (n + 1) ≤ 2 * ((n - 2 * W.t : ℕ) : ℝ) ^ 2) {Z : Multiset ℂ}
    (hZ1 : ∀ ζ ∈ Z, 7 / 8 * ((n - 2 * W.t : ℕ) : ℝ) ≤ ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖)
    (hZ20 : ∀ ζ ∈ Z, ∀ x : ℂ, ‖x‖ ≤ 31 / 2 * ((n - 2 * W.t : ℕ) : ℝ) →
      ‖x - ζ‖ ≤ 20 * ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖)
    (hnear : (F.Pret.roots.filter (fun a ↦ rootAngle a < α)).map (xCoord n) ≤ Z)
    {fA : ℂ[X]} (hfA : binTransform n fA =
      annApprox A.Ac n ((n - 2 * W.t : ℕ) : ℝ) Z (16 * m) *
        binTransform n (endpointTest m W.qt ((n - 2 * W.t : ℕ) : ℝ)))
    (hdegA : (fA.natDegree : ℝ) ≤ n * α₁ ^ 2 / 2) (hαt : defectAngle n W.t < α)
    (hαπ : α < 1) (hα15 : 4 / 3 * n * α ≤ 15 * ((n - 2 * W.t : ℕ) : ℝ)) :
    ‖testPairing n fA F.v‖ ≤ n.choose W.t *
      Real.exp (-(n / 8 * (α ^ 2 - defectAngle n W.t ^ 2))) *
      (coeffL1Norm A.Ac * 60 ^ Multiset.card Z * 34 ^ (16 * m + 1) *
        endVH m W.qt ((n - 2 * W.t : ℕ) : ℝ)) *
      Real.exp (n * τ ^ 2 / 2 + CF * (scaleM Λs n : ℝ) ^ 2 * ellOf n * τ) := by
  have h2t := W.two_t_lt
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := ((n - 2 * W.t : ℕ) : ℝ) with hu
  have hu0 : (1 : ℝ) ≤ u := by rw [hu]; exact_mod_cast hu1
  have htn : (W.t : ℝ) < n - W.t := by
    have : (2 * W.t : ℝ) < n := by exact_mod_cast h2t
    linarith
  have hq0 : 0 < W.qt := div_pos (by exact_mod_cast ht1) (by linarith)
  have hq1 : W.qt < 1 := (div_lt_one (by linarith)).mpr htn
  set f := endpointTest m W.qt u with hf
  set H := binTransform n f with hH
  set G := annApprox A.Ac n u Z (16 * m) with hG
  set HA := coeffL1Norm A.Ac with hHA
  have hHA0 : 0 ≤ HA := coeffL1Norm_nonneg _
  set VH := endVH m W.qt u with hVH
  have hHb : ∀ x : ℂ, ‖x‖ ≤ 16 * u → ‖H.eval x‖ ≤ VH := fun x hx ↦
    norm_binTransform_endpointTest_le hm1 hq0 hq1 h2t hu0 hmn (by linarith) hx
  set M0 := HA * 60 ^ Multiset.card Z * 34 ^ (16 * m + 1) * VH with hM0
  have hupos : 0 < u := by linarith
  have hGH : ∀ x : ℂ, ‖x‖ ≤ 4 / 3 * n * α → ‖(binTransform n fA).eval x‖ ≤ M0 := by
    intro x hx
    rw [hfA, eval_mul, norm_mul, hM0]
    exact mul_le_mul (norm_annApprox_le hupos hZ1 (16 * m) (by linarith)
      (fun ζ hζ ↦ hZ20 ζ hζ x (by linarith))).2 (hHb x (by linarith)) (norm_nonneg _)
      (by positivity)
  have hα0 : 0 < α := lt_of_le_of_lt (defectAngle_spec h2t).1.le hαt
  have hαpi : α < Real.pi := hαπ.trans (by linarith [Real.pi_gt_three])
  have hcos : 0 ≤ Real.cos (α / 2) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).le
  have hPm : F.Pret ≠ 0 := (monic_rootPart _ _).ne_zero
  have h1 : ∀ a ∈ F.Pret.roots.toFinset.filter (fun a ↦ rootAngle a < α), a ≠ 1 := by
    intro a ha h
    have h1 : rootAngle 1 = Real.pi := by
      simp [rootAngle, Complex.arg_neg_one, abs_of_pos Real.pi_pos]
    rw [Finset.mem_filter, h, h1] at ha
    linarith [ha.2]
  have hvan : ∀ a ∈ F.Pret.roots.toFinset.filter (fun a ↦ rootAngle a < α),
      (X - Polynomial.C (xCoord n a)) ^ F.Pret.rootMultiplicity a ∣ binTransform n fA := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    have hrep : Multiset.replicate (F.Pret.rootMultiplicity a) a ≤
        F.Pret.roots.filter (fun a ↦ rootAngle a < α) := by
      rw [Multiset.le_iff_count]
      intro b
      rw [Multiset.count_replicate]
      split_ifs with hb
      · subst hb
        simp [ha2, count_roots]
      · exact Nat.zero_le _
    have hrep' : Multiset.replicate (F.Pret.rootMultiplicity a) (xCoord n a) ≤ Z := by
      refine le_trans ?_ hnear
      rw [← Multiset.map_replicate]
      exact Multiset.map_le_map hrep
    have h := prod_X_sub_C_dvd_annApprox (A := A.Ac) (n := n) (u := (u : ℂ)) (16 * m) hrep'
    rw [Multiset.map_replicate, Multiset.prod_replicate] at h
    rw [hfA]
    exact h.trans (dvd_mul_right _ _)
  have hR := retained_term_bound F hαF hn hdegA h1 hvan hα0.le hcos hGH
  refine hR.trans ?_
  have hcp := cos_pow_le_choose h2t hαt hαpi
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hGH 0 (by rw [norm_zero]; positivity))
  calc (2 * Real.cos (α / 2)) ^ n * M0 *
        Real.exp (n * τ ^ 2 / 2 + CF * (scaleM Λs n : ℝ) ^ 2 * ellOf n * τ)
      ≤ (n.choose W.t * Real.exp (-(n / 8 * (α ^ 2 - defectAngle n W.t ^ 2)))) * M0 *
        Real.exp (n * τ ^ 2 / 2 + CF * (scaleM Λs n : ℝ) ^ 2 * ellOf n * τ) := by gcongr
    _ = _ := by rw [hM0]

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.endpoint_step3__sol := @SymBoolFunc.endpoint_step3__sol
