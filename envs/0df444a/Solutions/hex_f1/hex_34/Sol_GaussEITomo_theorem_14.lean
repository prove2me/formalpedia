-- Prove2me | solution 1 for GaussEITomo.theorem_14
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T10:21:30.668863+00:00
-- url     : https://prove2.me/submissions/2a649f0f-089f-48de-9cc5-9ea6cb97813a

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling
import Definitions.hex_54.hex_a2.Def_GaussEITomo_Algorithm2

open MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

open GaussEITomo

namespace W70D

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

/-- `s • 1` is a valid one-mode covariance matrix for `s ≥ 1` (a thermal state). -/
lemma valid_scalar (s : ℝ) (hs : 1 ≤ s) : IsValidCov (s • (1 : OscillatorCovariance (Fin 1))) := by
  refine ⟨by rw [Matrix.transpose_smul, Matrix.transpose_one], ?_⟩
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i
    fin_cases j
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.conjTranspose_apply, Matrix.one_apply, Omega, Complex.ext_iff]
  · intro z
    have hexp : star z ⬝ᵥ ((s • (1 : OscillatorCovariance (Fin 1))).map (fun x : ℝ => (x : ℂ)) +
        Complex.I • (Omega (Fin 1)).map (fun x : ℝ => (x : ℂ))) *ᵥ z =
        ((s * ((z (0, 0)).re * (z (0, 0)).re + (z (0, 0)).im * (z (0, 0)).im +
          (z (0, 1)).re * (z (0, 1)).re + (z (0, 1)).im * (z (0, 1)).im) -
          2 * ((z (0, 0)).re * (z (0, 1)).im - (z (0, 0)).im * (z (0, 1)).re) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_one,
        Fin.sum_univ_two]
      apply Complex.ext <;>
        simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Omega,
          Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring
    rw [hexp]
    have h : 0 ≤ s * ((z (0, 0)).re * (z (0, 0)).re + (z (0, 0)).im * (z (0, 0)).im +
          (z (0, 1)).re * (z (0, 1)).re + (z (0, 1)).im * (z (0, 1)).im) -
          2 * ((z (0, 0)).re * (z (0, 1)).im - (z (0, 0)).im * (z (0, 1)).re) := by
      nlinarith [sq_nonneg ((z (0, 0)).re - (z (0, 1)).im), sq_nonneg ((z (0, 0)).im + (z (0, 1)).re),
        sq_nonneg ((z (0, 0)).re), sq_nonneg ((z (0, 0)).im), sq_nonneg ((z (0, 1)).re),
        sq_nonneg ((z (0, 1)).im)]
    exact_mod_cast h

lemma inv_scalar (s : ℝ) (hs : 0 < s) :
    (s • (1 : OscillatorCovariance (Fin 1)))⁻¹ = s⁻¹ • (1 : OscillatorCovariance (Fin 1)) := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hs.ne', one_smul]

lemma opNorm_scalar (c : ℝ) (hc : 0 ≤ c) :
    AgnGaussTomo.opNorm (c • (1 : OscillatorCovariance (Fin 1))) = c := by
  change ‖c • (1 : OscillatorCovariance (Fin 1))‖ = c
  rw [show c • (1 : OscillatorCovariance (Fin 1)) =
      Matrix.diagonal (fun _ : InterleavedQuadrature (Fin 1) => c) by
    ext a b
    by_cases h : a = b <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]]
  rw [Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs, abs_of_nonneg hc]

lemma kRounds_scalar (j : ℕ) :
    kRounds ((2 : ℝ) ^ (2 ^ j) • (1 : OscillatorCovariance (Fin 1))) = j := by
  have hs : (0 : ℝ) < (2 : ℝ) ^ (2 ^ j) := by positivity
  unfold kRounds
  rw [inv_scalar _ hs, opNorm_scalar _ (inv_nonneg.mpr hs.le), Real.logb_inv, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_neg_eq_logb]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Int.ceil_natCast,
    Int.toNat_natCast]

lemma nh_ge (δ : ℝ) : (160 : ℝ) ≤ NhBound 1 δ := by
  unfold NhBound
  have h1 : Real.sqrt (2 * ((1 : ℕ) : ℝ)) ^ 2 = 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h2 : 0 ≤ Real.sqrt (2 * Real.log (2 / δ)) := Real.sqrt_nonneg _
  have h3 : 0 ≤ Real.sqrt (2 * ((1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have h4 : (Real.sqrt (2 * ((1 : ℕ) : ℝ)) + Real.sqrt (2 * Real.log (2 / δ))) ^ 2 =
      Real.sqrt (2 * ((1 : ℕ) : ℝ)) ^ 2 +
        2 * (Real.sqrt (2 * ((1 : ℕ) : ℝ)) * Real.sqrt (2 * Real.log (2 / δ))) +
        Real.sqrt (2 * Real.log (2 / δ)) ^ 2 := by ring
  rw [h4, h1]
  nlinarith [mul_nonneg h3 h2, sq_nonneg (Real.sqrt (2 * Real.log (2 / δ)))]

end W70D

theorem solution : ¬ (
    (∀ (n : ℕ), 1 ≤ n → ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ (ρ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)), GaussianAt ρ.coefficients m V →
      ∀ (W : OscillatorCovariance (Fin n) → OscillatorCovariance (Fin n)),
      (∀ M : OscillatorCovariance (Fin n), M.PosDef → ∃ d : Fin n → ℝ, IsWilliamsonDecomp M (W M) d) →
      ∀ (Nh Nt : ℕ), NhBound n (δ / (2 * (kRounds V + 1))) ≤ Nh → NtBound n ε (δ / 2) ≤ Nt →
      WithProbAtLeast (alg2NoiseLaw n (kRounds V) Nh Nt) (1 - δ) (fun ω =>
        IsValidCov (alg2Output n δ (kRounds V) W V m ω).2 ∧
        ∀ σ : State (Occupation (Fin n)),
          GaussianAt σ.coefficients (alg2Output n δ (kRounds V) W V m ω).1
            (alg2Output n δ (kRounds V) W V m ω).2 →
          BosonicLearn.traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε)) ∧
    (∀ (δ : ℝ), 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (V : OscillatorCovariance (Fin n)),
      IsValidCov V →
      (kRounds V : ℝ) * NhBound n (δ / (2 * (kRounds V + 1))) + NtBound n ε (δ / 2) ≤
        C * ((n + Real.log (Real.log (Real.log (max (AgnGaussTomo.opNorm V⁻¹) 16)))) *
            Real.log (Real.log (max (AgnGaussTomo.opNorm V⁻¹) 16)) + n ^ 3 / ε ^ 2)) ∧
    (∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (c : ℝ), 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (V : OscillatorCovariance (Fin n)),
      IsValidCov V → Real.log (Real.log (max (AgnGaussTomo.opNorm V⁻¹) 16)) ≤ c * n →
      (kRounds V : ℝ) * NhBound n (δ / (2 * (kRounds V + 1))) + NtBound n ε (δ / 2) ≤
        C * n ^ 3 / ε ^ 2)) := by
  rintro ⟨_, h2, _⟩
  obtain ⟨C, _, hCb⟩ := h2 (1 / 2) (by norm_num) (by norm_num)
  set K : ℝ := (1 + Real.log (Real.log (Real.log 16))) * Real.log (Real.log 16) +
    1 / (1 / 2 : ℝ) ^ 2 with hK
  obtain ⟨j, hj⟩ := exists_nat_gt (C * K / 160)
  have hs1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ j) := one_le_pow₀ (by norm_num)
  have hs0 : (0 : ℝ) < (2 : ℝ) ^ (2 ^ j) := by positivity
  set V : OscillatorCovariance (Fin 1) := (2 : ℝ) ^ (2 ^ j) • 1 with hVdef
  have hV : IsValidCov V := W70D.valid_scalar _ hs1
  have hk : kRounds V = j := W70D.kRounds_scalar j
  have hop : AgnGaussTomo.opNorm V⁻¹ = ((2 : ℝ) ^ (2 ^ j))⁻¹ := by
    rw [hVdef, W70D.inv_scalar _ hs0, W70D.opNorm_scalar _ (inv_nonneg.mpr hs0.le)]
  have hmax : max (AgnGaussTomo.opNorm V⁻¹) 16 = 16 := by
    rw [hop]
    apply max_eq_right
    have : ((2 : ℝ) ^ (2 ^ j))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    linarith
  have hb := hCb 1 le_rfl (1 / 2) (by norm_num) (by norm_num) V hV
  rw [hk, hmax] at hb
  have hNh := W70D.nh_ge ((1 / 2 : ℝ) / (2 * ((j : ℝ) + 1)))
  have hNt : 0 ≤ NtBound 1 (1 / 2) ((1 / 2 : ℝ) / 2) := by
    unfold NtBound
    positivity
  have hcast : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  simp only [hcast, one_pow] at hb
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hlow : (j : ℝ) * 160 ≤ (j : ℝ) * NhBound 1 ((1 / 2 : ℝ) / (2 * ((j : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hNh hj0
  have hK' : C * K < 160 * j := by
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 160)).mp hj
    linarith
  have hbK : (j : ℝ) * NhBound 1 ((1 / 2 : ℝ) / (2 * ((j : ℝ) + 1))) +
      NtBound 1 (1 / 2) ((1 / 2 : ℝ) / 2) ≤ C * K := by
    rw [hK]
    convert hb using 2
  linarith
