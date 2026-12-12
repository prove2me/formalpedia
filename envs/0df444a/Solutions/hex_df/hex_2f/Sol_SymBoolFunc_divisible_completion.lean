-- Prove2me | solution 1 for SymBoolFunc.divisible_completion
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:56:05.844174+00:00
-- url     : https://prove2.me/submissions/a10f9bc1-3b98-4ff5-ab8f-4aca3bf9938f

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
import Theorems.hex_5b.hex_3d.Thm_SymBoolFunc_orth_coeff_zero_le
import Theorems.hex_1e.hex_ef.Thm_SymBoolFunc_reciprocal_weighted_le

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem vectorPolynomial_degree_lt (L : ℕ) (v : EuclideanSpace ℂ (Fin L)) :
    (vectorPolynomial L v).degree < L := ofFn_degree_lt _

theorem vectorPolynomial_coeff (L : ℕ) (v : EuclideanSpace ℂ (Fin L)) (i : Fin L) :
    (vectorPolynomial L v).coeff i.val = v i := ofFn_coeff_eq_val_of_lt _ i.isLt

theorem vectorPolynomial_coefficientVector (L : ℕ) (P : ℂ[X]) (hP : P.degree < L) :
    vectorPolynomial L (coefficientVector L P) = P := by
  ext k
  by_cases hk : k < L
  · exact ofFn_coeff_eq_val_of_lt _ hk
  · rw [show (vectorPolynomial L (coefficientVector L P)).coeff k = 0 from
      ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hk),
      coeff_eq_zero_of_degree_lt (hP.trans_le (by exact_mod_cast le_of_not_gt hk))]

theorem coefficientVector_vectorPolynomial (L : ℕ) (v : EuclideanSpace ℂ (Fin L)) :
    coefficientVector L (vectorPolynomial L v) = v := by
  ext i
  exact vectorPolynomial_coeff L v i

theorem norm_sq_coefficientVector (L : ℕ) (P : ℂ[X]) :
    ‖coefficientVector L P‖ ^ 2 = ∑ k ∈ range L, ‖P.coeff k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ‖P.coeff k‖ ^ 2) L

theorem norm_sq_vectorPolynomial (L : ℕ) (v : EuclideanSpace ℂ (Fin L)) :
    ‖v‖ ^ 2 = ∑ k ∈ range L, ‖(vectorPolynomial L v).coeff k‖ ^ 2 := by
  rw [← norm_sq_coefficientVector, coefficientVector_vectorPolynomial]

theorem inner_coefficientVector (L : ℕ) (P Q : ℂ[X]) :
    inner ℂ (coefficientVector L P) (coefficientVector L Q) =
      ∑ k ∈ range L, Q.coeff k * conj (P.coeff k) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Q.coeff k * conj (P.coeff k)) L

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

/-- Lemma `lem:divisible-completion`. With `𝒟₁` as above, all `a_j ≠ 0`, and `N ≥ K` such
that `ε_N = √(2N) 4^K q^{N/4} ≤ 1/8`, there is `Θ` with `𝒟₁ ∣ Θ`, `deg Θ ≤ N`, `Θ(0) = 1`,
`∑_{j=1}^N |[z^j]Θ| q^{-j/4} ≤ ε_N`, and `∑_j |[z^j]Θ^{-1}| q^{-j/4} ≤ 8/7`. (The manuscript
assumes distinct `a_j`; this is not needed.) The orthogonal complement of the multiples of
`𝒟₁` is described by a direct coefficient computation (`orth_coeff_zero_le`) instead of a
dimension count. -/
theorem divisible_completion__sol {K : ℕ} {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1)
    (a : Fin K → ℂ) (haq : ∀ j, ‖a j‖ ≤ q) (ha0 : ∀ j, a j ≠ 0)
    {N : ℕ} (hN : K ≤ N)
    (hε : Real.sqrt (2 * N) * 4 ^ K * q ^ ((N : ℝ) / 4) ≤ 1 / 8) :
    ∃ Θ : ℂ[X], modelDen a ∣ Θ ∧ Θ.natDegree ≤ N ∧ Θ.coeff 0 = 1 ∧
      ∑ j ∈ Finset.Icc 1 N, ‖Θ.coeff j‖ * q ^ (-(j : ℝ) / 4) ≤
        Real.sqrt (2 * N) * 4 ^ K * q ^ ((N : ℝ) / 4) ∧
      Summable (fun j ↦ ‖rationalCoeff 1 Θ j‖ * q ^ (-(j : ℝ) / 4)) ∧
      ∑' j, ‖rationalCoeff 1 Θ j‖ * q ^ (-(j : ℝ) / 4) ≤ 8 / 7 := by
  have hq0 : 0 < q := by linarith
  rcases Nat.eq_zero_or_pos K with hK0 | hK
  · -- no factors: `Θ = 1`
    subst hK0
    have hr1 : rationalCoeff 1 1 = fun j ↦ if j = 0 then (1 : ℂ) else 0 := by
      funext j
      rw [rationalCoeff, Polynomial.coe_one, inv_one, mul_one, PowerSeries.coeff_one]
    have hs : HasSum (fun j ↦ ‖rationalCoeff 1 1 j‖ * q ^ (-(j : ℝ) / 4)) 1 := by
      rw [hr1]
      convert hasSum_ite_eq 0 (1 : ℝ) using 1
      funext j
      split_ifs with h
      · subst h; simp
      · simp [h]
    refine ⟨1, ?_, by simp, by simp, ?_, hs.summable, by rw [hs.tsum_eq]; norm_num⟩
    · simp [modelDen]
    · rw [sum_eq_zero fun j hj ↦ by
        have : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
        simp [coeff_one, this]]
      positivity
  have hN1 : 1 ≤ N := hK.trans_le hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set r := q ^ ((N : ℝ) / 4) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one hq0.le hq1.le (by positivity)
  have hqN : q ^ N = r ^ 4 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; ring
  set aN : ℝ := 16 ^ K * q ^ N with haNdef
  have h16 : (16 : ℝ) ^ K = (4 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have haN_sq : aN = (4 ^ K * r ^ 2) ^ 2 := by rw [haNdef, hqN, h16]; ring
  have h4K : (1 : ℝ) ≤ 4 ^ K := one_le_pow₀ (by norm_num)
  -- `a_N ≤ ε_N² / (2N) ≤ 1/4`
  have hεsq : 2 * N * (4 ^ K * r) ^ 2 ≤ 1 / 64 := by
    have h1 : Real.sqrt (2 * N) * 4 ^ K * r = Real.sqrt (2 * N) * (4 ^ K * r) := by ring
    have h2 := pow_le_pow_left₀ (by positivity) hε 2
    rw [h1, mul_pow, Real.sq_sqrt (by positivity)] at h2
    linarith
  have haN : aN ≤ 1 / 4 := by
    rw [haN_sq]
    have h1 : (4 ^ K * r ^ 2) ^ 2 ≤ (4 ^ K * r) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      have : r ^ 2 ≤ r := by nlinarith
      nlinarith
    nlinarith
  -- the projection of `1` onto the orthogonal complement of the multiples of `𝒟₁`
  set L := N + 1 with hL
  set V := polynomialMultipleSpace L (modelDen a) with hV
  set e0 : EuclideanSpace ℂ (Fin L) := coefficientVector L 1 with he0
  set gs := Vᗮ.starProjection e0 with hgsdef
  have hgs : gs ∈ Vᗮ := Vᗮ.starProjection_apply_mem e0
  have hres : e0 - gs ∈ V := by
    have := Vᗮ.sub_starProjection_mem_orthogonal e0
    rwa [Submodule.orthogonal_orthogonal] at this
  have hkey := orth_coeff_zero_le hq hq1 a haq ha0 hN haN gs hgs
  set t := ‖gs‖ ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hgs0 : gs 0 = (t : ℂ) := by
    have h1 : inner ℂ gs e0 = (starRingEnd ℂ) (gs 0) := by
      rw [← coefficientVector_vectorPolynomial L gs, he0, inner_coefficientVector,
        sum_range_succ']
      simp [coeff_one]
    have h2 : inner ℂ gs e0 = (t : ℂ) := by
      have : e0 = gs + (e0 - gs) := by abel
      rw [this, inner_add_right, Submodule.inner_left_of_mem_orthogonal hres hgs, add_zero,
        inner_self_eq_norm_sq_to_K]
      simp [ht]
    have := h1.symm.trans h2
    have h3 := congrArg (starRingEnd ℂ) this
    rwa [Complex.conj_conj, Complex.conj_ofReal] at h3
  have htt : t ≤ 4 / 3 * aN := by
    have h1 : ‖gs 0‖ ^ 2 = t ^ 2 := by rw [hgs0, Complex.norm_real, Real.norm_of_nonneg ht0]
    rw [h1] at hkey
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h]; positivity
    · nlinarith
  have ht13 : t ≤ 1 / 3 := by linarith
  -- the polynomial `Θ`
  set Θv : EuclideanSpace ℂ (Fin L) := ((1 - t : ℝ) : ℂ)⁻¹ • (e0 - gs) with hΘv
  set Θ := vectorPolynomial L Θv with hΘ
  have h1t : (1 - t : ℝ) ≠ 0 := by linarith
  have hΘcoeff : ∀ j : Fin L, Θ.coeff j.val = ((1 - t : ℝ) : ℂ)⁻¹ * (e0 j - gs j) := by
    intro j; rw [hΘ, vectorPolynomial_coeff]; rfl
  have he0j : ∀ j : Fin L, e0 j = if j.val = 0 then 1 else 0 := by
    intro j; rw [he0, coefficientVector_apply, coeff_one]
  set c : ℂ := ((1 - t : ℝ) : ℂ)⁻¹ with hc
  set Pg := vectorPolynomial L gs with hPg
  have hvp1 : vectorPolynomial L e0 = 1 := by
    rw [he0, vectorPolynomial_coefficientVector]
    rw [degree_one]; exact_mod_cast Nat.succ_pos N
  have hΘeq : Θ = Polynomial.C c * (1 - Pg) := by
    rw [hΘ, hΘv, map_smul, map_sub, hvp1, smul_eq_C_mul]
  have hPg0 : Pg.coeff 0 = (t : ℂ) := by
    rw [hPg, show (0 : ℕ) = (0 : Fin L).val from rfl, vectorPolynomial_coeff, hgs0]
  have hΘ0 : Θ.coeff 0 = 1 := by
    have h1t' : (1 - (t : ℂ)) ≠ 0 := by exact_mod_cast h1t
    rw [hΘeq, coeff_C_mul, coeff_sub, coeff_one_zero, hPg0, hc]
    push_cast
    exact inv_mul_cancel₀ h1t'
  have hΘj : ∀ j, 1 ≤ j → Θ.coeff j = -(c * Pg.coeff j) := by
    intro j hj
    rw [hΘeq, coeff_C_mul, coeff_sub]
    simp only [coeff_one, show j ≠ 0 by omega, ↓reduceIte]; ring
  have hΘdeg : Θ.natDegree ≤ N := by
    by_cases hΘ0 : Θ = 0
    · rw [hΘ0, natDegree_zero]; exact Nat.zero_le _
    · have := (natDegree_lt_iff_degree_lt hΘ0).mpr (vectorPolynomial_degree_lt L Θv); omega
  -- the `ℓ²` bound on `Θ - 1`
  have hgsn : t = t ^ 2 + ∑ j ∈ Icc 1 N, ‖Pg.coeff j‖ ^ 2 := by
    have h1 := norm_sq_vectorPolynomial L gs
    rw [← hPg, sum_range_succ', hPg0, Complex.norm_real, Real.norm_of_nonneg ht0] at h1
    have e : ∑ j ∈ Icc 1 N, ‖Pg.coeff j‖ ^ 2 = ∑ k ∈ range N, ‖Pg.coeff (k + 1)‖ ^ 2 := by
      rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      apply sum_congr rfl; intro k _; rw [add_comm]
    calc t = ‖gs‖ ^ 2 := ht
      _ = t ^ 2 + ∑ j ∈ Icc 1 N, ‖Pg.coeff j‖ ^ 2 := by rw [h1, e]; ring
  have hsq : ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ ^ 2 ≤ 2 * aN := by
    have h1 : ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ ^ 2 = ‖c‖ ^ 2 * (t - t ^ 2) := by
      rw [show t - t ^ 2 = ∑ j ∈ Icc 1 N, ‖Pg.coeff j‖ ^ 2 by linarith, mul_sum]
      apply sum_congr rfl; intro j hj
      rw [hΘj j (mem_Icc.mp hj).1, norm_neg, norm_mul, mul_pow]
    have hcn : ‖c‖ ^ 2 = 1 / (1 - t) ^ 2 := by
      rw [hc, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith), inv_pow, one_div]
    rw [h1, hcn]
    have h2 : 1 / (1 - t) ^ 2 * (t - t ^ 2) = t / (1 - t) := by
      field_simp
    rw [h2, div_le_iff₀ (by linarith)]
    nlinarith
  -- the weighted `ℓ¹` bound
  have hweight : ∀ j ∈ Icc 1 N, q ^ (-(j : ℝ) / 4) ≤ r⁻¹ := by
    intro j hj
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hj).2
    rw [hr, ← Real.rpow_neg hq0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
  have hl1 : ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ * q ^ (-(j : ℝ) / 4) ≤
      Real.sqrt (2 * N) * 4 ^ K * q ^ ((N : ℝ) / 4) := by
    have h1 : ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ * q ^ (-(j : ℝ) / 4) ≤
        r⁻¹ * ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ := by
      rw [mul_sum]
      exact sum_le_sum fun j hj ↦ by
        rw [mul_comm (r⁻¹)]; exact mul_le_mul_of_nonneg_left (hweight j hj) (norm_nonneg _)
    have h2 : (∑ j ∈ Icc 1 N, ‖Θ.coeff j‖) ^ 2 ≤ N * (2 * aN) := by
      have := sq_sum_le_card_mul_sum_sq (s := Icc 1 N) (f := fun j ↦ ‖Θ.coeff j‖)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact this.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    have h3 : ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ ≤ Real.sqrt (2 * N) * (4 ^ K * r ^ 2) := by
      have e : (Real.sqrt (2 * N) * (4 ^ K * r ^ 2)) ^ 2 = N * (2 * aN) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), haN_sq]; ring
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [e]; exact h2
    calc _ ≤ r⁻¹ * ∑ j ∈ Icc 1 N, ‖Θ.coeff j‖ := h1
      _ ≤ r⁻¹ * (Real.sqrt (2 * N) * (4 ^ K * r ^ 2)) := by gcongr
      _ = _ := by rw [← hr]; field_simp
  -- the reciprocal
  set W := q ^ (-(1 : ℝ) / 4) with hW
  have hWj : ∀ j : ℕ, W ^ j = q ^ (-(j : ℝ) / 4) := by
    intro j; rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; ring
  have hrec := reciprocal_weighted_le Θ hΘ0 (W := W) (ε := Real.sqrt (2 * N) * 4 ^ K * r)
    (by positivity) (by linarith) (by
      refine le_trans ?_ hl1
      simp only [hWj]
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hΘdeg)
        (fun _ _ _ ↦ by positivity))
  simp only [hWj] at hrec
  refine ⟨Θ, Submodule.smul_mem _ _ hres, hΘdeg, hΘ0, hl1, hrec.1, hrec.2.trans ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.divisible_completion__sol := @SymBoolFunc.divisible_completion__sol
