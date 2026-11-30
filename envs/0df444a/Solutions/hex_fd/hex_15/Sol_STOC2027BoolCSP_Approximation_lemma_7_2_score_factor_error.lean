-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_7_2_score_factor_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:14:51.670062+00:00
-- url     : https://prove2.me/submissions/8d7a89c8-3d38-4846-9ef7-43d5eec221d9

import Mathlib
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor


open Matrix STOC2027BoolCSP.Approximation
open scoped MatrixOrder

namespace Lem72

variable {N : ℕ}

/-- eigenvalues of a PSD matrix with unit diagonal lie in [0, N]. -/
theorem eig_mem {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.PosSemidef) (hd : ∀ i, B i i = 1)
    (i : Fin N) : 0 ≤ hB.isHermitian.eigenvalues i ∧ hB.isHermitian.eigenvalues i ≤ N := by
  refine ⟨hB.eigenvalues_nonneg i, ?_⟩
  have htr := hB.isHermitian.trace_eq_sum_eigenvalues
  have htrN : B.trace = N := by simp [Matrix.trace, hd]
  rw [htrN] at htr
  have : hB.isHermitian.eigenvalues i ≤ ∑ j, hB.isHermitian.eigenvalues j :=
    Finset.single_le_sum (fun j _ => hB.eigenvalues_nonneg j) (Finset.mem_univ i)
  simp only [RCLike.ofReal_real_eq_id, id] at htr
  linarith

theorem psdSqrt_eq_cfc (B : Matrix (Fin N) (Fin N) ℝ) (hB : B.PosSemidef) :
    psdSqrt B = cfc Real.sqrt B := by
  have h0 : (0 : Matrix (Fin N) (Fin N) ℝ) ≤ B := by
    rwa [Matrix.nonneg_iff_posSemidef]
  unfold psdSqrt
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ B h0]
  congr 1
  funext x
  rw [Real.sqrt]

theorem scoreCov_eq_cfc (k : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (hB : B.IsHermitian) :
    scoreCov k B = cfc (fun β => ConjInstance.roundDelta k * β + (1 - ConjInstance.roundDelta k)) B := by
  have hsa : IsSelfAdjoint B := hB
  rw [cfc_add .., cfc_const_mul .., cfc_id' .., cfc_const ..]
  unfold scoreCov
  rw [Algebra.algebraMap_eq_smul_one]

theorem sqrt_scoreCov_eq_cfc (k : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) (hB : B.IsHermitian)
    (hH : (scoreCov k B).PosSemidef) :
    psdSqrt (scoreCov k B) =
      cfc (fun β => Real.sqrt (ConjInstance.roundDelta k * β + (1 - ConjInstance.roundDelta k))) B := by
  have hsa : IsSelfAdjoint B := hB
  rw [psdSqrt_eq_cfc _ hH, scoreCov_eq_cfc k B hB, ← cfc_comp' ..]

end Lem72

open Matrix STOC2027BoolCSP.Approximation
open scoped MatrixOrder
namespace Lem72
variable {N : ℕ}
open scoped Matrix.Norms.L2Operator in
theorem opNorm_cfc_le {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsHermitian) (F : ℝ → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hF : ∀ i, |F (hB.eigenvalues i)| ≤ c) : opNorm (cfc F B) ≤ c := by
  have h1 : opNorm (cfc F B) = ‖cfc F B‖ := rfl
  rw [h1, hB.cfc_eq F, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hB.eigenvectorUnitary.2),
    CStarRing.norm_mem_unitary_mul _ hB.eigenvectorUnitary.2, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_
  simpa [Real.norm_eq_abs] using hF i
end Lem72

open Matrix STOC2027BoolCSP.Approximation
open scoped MatrixOrder
namespace Lem72
variable {N : ℕ}
theorem poly_cfc {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsHermitian) (g : ℝ → ℝ)
    (hg : Continuous g) (S : Finset ℕ) (c : ℕ → ℝ) (s : ℝ) :
    s • (1 - ∑ j ∈ S, c j • (cfc g B) ^ j) =
      cfc (fun β => s * (1 - ∑ j ∈ S, c j * g β ^ j)) B := by
  have hsa : IsSelfAdjoint B := hB
  rw [cfc_const_mul .., cfc_sub .., cfc_const_one ℝ B]
  congr 2
  have : (fun β => ∑ j ∈ S, c j * g β ^ j) = ∑ j ∈ S, (fun β => c j * g β ^ j) := by
    ext β; simp
  rw [this, cfc_sum ..]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cfc_const_mul .., cfc_pow ..]
theorem affine_cfc {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsHermitian) (a t : ℝ) :
    (1 : Matrix (Fin N) (Fin N) ℝ) - t • (a • B + (1 - a) • 1) =
      cfc (fun β => 1 - t * (a * β + (1 - a))) B := by
  have hsa : IsSelfAdjoint B := hB
  rw [cfc_sub .., cfc_const_one ℝ B, cfc_const_mul .., cfc_add .., cfc_const_mul .., cfc_id' ..,
    cfc_const ..]
  rw [Algebra.algebraMap_eq_smul_one]
end Lem72

open Matrix STOC2027BoolCSP.Approximation
open scoped MatrixOrder
namespace Lem72
variable {N : ℕ}
theorem ratToReal_eq (A : Matrix (Fin N) (Fin N) ℚ) :
    ratToReal A = (Rat.castHom ℝ).mapMatrix A := rfl
theorem ratToReal_smul (q : ℚ) (A : Matrix (Fin N) (Fin N) ℚ) :
    ratToReal (q • A) = (q : ℝ) • ratToReal A := by
  ext i j; simp [ratToReal]
theorem ratToReal_scoreFactor (k : ℕ) (B : Matrix (Fin N) (Fin N) ℚ) (μ : ℚ) :
    ratToReal (scoreFactor k N B μ) =
      (((Nat.sqrt (N * 4 ^ sfPrec N μ) : ℚ) / 2 ^ sfPrec N μ : ℚ) : ℝ) •
        (1 - ∑ j ∈ Finset.Icc 1 (sfDegree N μ), ((sqrtCoeff j : ℚ) : ℝ) •
          ((1 : Matrix (Fin N) (Fin N) ℝ) - ((1 / (N : ℚ) : ℚ) : ℝ) •
            (((machinPi (sfPrec N μ) / ((k : ℚ) + 1) : ℚ) : ℝ) • ratToReal B +
              (1 - ((machinPi (sfPrec N μ) / ((k : ℚ) + 1) : ℚ) : ℝ)) • 1)) ^ j) := by
  unfold scoreFactor sfX
  rw [ratToReal_smul, ratToReal_eq, map_sub, map_one, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ratToReal_eq, ratToReal_smul, ratToReal_eq, map_pow, map_sub, map_one,
    ← ratToReal_eq, ratToReal_smul, ratToReal_eq, map_add, ← ratToReal_eq, ratToReal_smul,
    ← ratToReal_eq, ratToReal_smul, ratToReal_eq (1 : Matrix _ _ ℚ), map_one]
  push_cast; rfl
end Lem72

open STOC2027BoolCSP.Approximation
namespace Lem72

theorem choose_succ_real (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * (a - n) / (n + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    Nat.factorial_succ]
  simp only [smul_eq_mul, pow_one, pow_zero, Nat.cast_mul, Nat.cast_succ, nsmul_eq_mul, mul_one]
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

theorem sqrtCoeff_real (n : ℕ) :
    ((sqrtCoeff n : ℚ) : ℝ) = (Nat.choose (2 * n) n : ℝ) / (4 ^ n * (2 * (n : ℝ) - 1)) := by
  unfold sqrtCoeff; push_cast; ring

theorem two_n_sub_one_ne (n : ℕ) : (2 * (n : ℝ) - 1) ≠ 0 := by
  intro h
  have : (2 * n : ℝ) = 1 := by linarith
  have h' : (2 * n : ℕ) = 1 := by exact_mod_cast this
  omega

theorem sqrtCoeff_succ (n : ℕ) :
    ((sqrtCoeff (n + 1) : ℚ) : ℝ) = ((sqrtCoeff n : ℚ) : ℝ) * (2 * n - 1) / (2 * n + 2) := by
  rw [sqrtCoeff_real, sqrtCoeff_real]
  have hc : ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
      2 * (2 * n + 1) * (Nat.choose (2 * n) n : ℝ) := by
    have := Nat.succ_mul_centralBinom_succ n
    simp only [Nat.centralBinom] at this
    exact_mod_cast this
  have h1 := two_n_sub_one_ne n
  have h3 : (2 * ((n + 1 : ℕ) : ℝ) - 1) = 2 * n + 1 := by push_cast; ring
  rw [h3]
  have h4 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h5 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hC : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
      2 * (2 * n + 1) * (Nat.choose (2 * n) n : ℝ) / (n + 1) := by
    field_simp; linarith
  rw [hC]
  field_simp
  ring

theorem choose_half_eq (n : ℕ) :
    Ring.choose (1 / 2 : ℝ) n * (-1) ^ n = -((sqrtCoeff n : ℚ) : ℝ) := by
  induction n with
  | zero => simp [sqrtCoeff]
  | succ n ih =>
    rw [choose_succ_real, sqrtCoeff_succ, pow_succ]
    have h4 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have : Ring.choose (1 / 2 : ℝ) n * (1 / 2 - n) / (n + 1) * ((-1) ^ n * -1) =
        (Ring.choose (1 / 2 : ℝ) n * (-1) ^ n) * ((1 / 2 - n) / (n + 1)) * (-1) := by ring
    rw [this, ih]
    field_simp
    ring

theorem sqrtCoeff_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ ((sqrtCoeff n : ℚ) : ℝ) := by
  rw [sqrtCoeff_real]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply div_nonneg (by positivity)
  apply mul_nonneg (by positivity); linarith

theorem sqrtCoeff_le (n : ℕ) (hn : 1 ≤ n) : ((sqrtCoeff n : ℚ) : ℝ) ≤ 1 / 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [sqrtCoeff]; norm_num
    · rw [sqrtCoeff_succ]
      have h0 := sqrtCoeff_nonneg n h
      have h1 := ih h
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h
      rw [div_le_iff₀ (by positivity)]
      nlinarith

theorem hasSum_sqrt (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n => -((sqrtCoeff n : ℚ) : ℝ) * x ^ n) (Real.sqrt (1 - x)) := by
  have hb := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum
    (y := -x) (by
      rw [Metric.mem_eball, edist_zero_right, enorm_neg, Real.enorm_eq_ofReal_abs,
        abs_of_nonneg hx0, ENNReal.ofReal_lt_one]
      exact hx1)
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    zero_add] at hb
  rw [Real.sqrt_eq_rpow, sub_eq_add_neg]
  have heq : (fun n => -((sqrtCoeff n : ℚ) : ℝ) * x ^ n) =
      fun n => Ring.choose (1 / 2 : ℝ) n * (-x) ^ n := by
    funext n
    rw [← choose_half_eq, neg_pow]
    ring
  rw [heq]
  exact hb

end Lem72

open STOC2027BoolCSP.Approximation
namespace Lem72

theorem sum_Icc_eq_range (f : ℕ → ℝ) (L : ℕ) :
    ∑ j ∈ Finset.Icc 1 L, f j = ∑ i ∈ Finset.range L, f (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

theorem trunc_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (L : ℕ) :
    0 ≤ (1 - ∑ j ∈ Finset.Icc 1 L, ((sqrtCoeff j : ℚ) : ℝ) * x ^ j) - Real.sqrt (1 - x) ∧
    (1 - ∑ j ∈ Finset.Icc 1 L, ((sqrtCoeff j : ℚ) : ℝ) * x ^ j) - Real.sqrt (1 - x) ≤
      x ^ (L + 1) / (1 - x) := by
  set f : ℕ → ℝ := fun n => ((sqrtCoeff n : ℚ) : ℝ) * x ^ n with hf
  have hs : HasSum f (-Real.sqrt (1 - x)) := by
    have := (hasSum_sqrt x hx0 hx1).neg
    simpa [hf, neg_mul] using this
  have ht := (hasSum_nat_add_iff' (L + 1)).mpr hs
  have hrange : ∑ i ∈ Finset.range (L + 1), f i =
      -1 + ∑ j ∈ Finset.Icc 1 L, ((sqrtCoeff j : ℚ) : ℝ) * x ^ j := by
    rw [Finset.sum_range_succ', sum_Icc_eq_range]
    simp [hf, sqrtCoeff]
    ring
  rw [hrange] at ht
  have hval : -Real.sqrt (1 - x) - (-1 + ∑ j ∈ Finset.Icc 1 L, ((sqrtCoeff j : ℚ) : ℝ) * x ^ j) =
      (1 - ∑ j ∈ Finset.Icc 1 L, ((sqrtCoeff j : ℚ) : ℝ) * x ^ j) - Real.sqrt (1 - x) := by ring
  rw [hval] at ht
  have hnn : ∀ n, 0 ≤ f (n + (L + 1)) := fun n =>
    mul_nonneg (sqrtCoeff_nonneg _ (by omega)) (pow_nonneg hx0 _)
  refine ⟨ht.nonneg hnn, ?_⟩
  have hg : HasSum (fun n : ℕ => x ^ (L + 1) * x ^ n) (x ^ (L + 1) * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 hx1).mul_left _
  have := hasSum_le (fun n => ?_) ht hg
  · rwa [div_eq_mul_inv]
  · simp only [hf]
    rw [pow_add, mul_comm (x ^ n)]
    have h1 := sqrtCoeff_le (n + (L + 1)) (by omega)
    have h2 : 0 ≤ x ^ (L + 1) * x ^ n := by positivity
    nlinarith
end Lem72

open STOC2027BoolCSP.Approximation
namespace Lem72

theorem arctanPartial_real (y : ℚ) (n : ℕ) :
    ((arctanPartial y n : ℚ) : ℝ) =
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * ((y : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
  unfold arctanPartial; push_cast
  refine Finset.sum_congr rfl fun i _ => by ring

theorem arctan_err (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    |Real.arctan y - ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (y ^ (2 * i + 1) / (2 * i + 1))| ≤
      y ^ (2 * n + 1) := by
  set f : ℕ → ℝ := fun i => y ^ (2 * i + 1) / (2 * i + 1) with hf
  have hfa : Antitone f := by
    refine antitone_nat_of_succ_le fun i => ?_
    simp only [hf]
    have h1 : y ^ (2 * (i + 1) + 1) ≤ y ^ (2 * i + 1) :=
      pow_le_pow_of_le_one hy0 hy1.le (by omega)
    have h2 : (0 : ℝ) ≤ y ^ (2 * (i + 1) + 1) := by positivity
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_nonneg hy0 (2 * i + 1)]
  have hfle : ∀ i, f i ≤ y ^ (2 * i + 1) := fun i => by
    simp only [hf]
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ y ^ (2 * i + 1) := by positivity
    nlinarith
  have hfs : Summable f := by
    refine Summable.of_nonneg_of_le (fun i => by simp only [hf]; positivity) hfle ?_
    have : Summable (fun i : ℕ => y * (y ^ 2) ^ i) :=
      (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left y
    refine this.congr fun i => ?_
    ring
  have hsum := Real.hasSum_arctan (x := y) (by rw [Real.norm_eq_abs, abs_of_nonneg hy0]; exact hy1)
  have htsum : (∑' i : ℕ, (-1 : ℝ) ^ i * f i) = Real.arctan y := by
    rw [← hsum.tsum_eq]
    congr 1; funext i; simp only [hf]; push_cast; ring
  have := alternating_series_error_bound f hfa hfs n
  rw [htsum] at this
  exact this.trans (hfle n)

theorem machinPi_err (K : ℕ) : |((machinPi K : ℚ) : ℝ) - Real.pi| ≤ 4 * (1 / 25 : ℝ) ^ K := by
  have h5 := arctan_err (1 / 5) (by norm_num) (by norm_num) K
  have h239 := arctan_err (1 / 239) (by norm_num) (by norm_num) K
  have hpi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
    have := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    simp only [one_div]; linarith
  have hp : ((machinPi K : ℚ) : ℝ) =
      16 * ∑ i ∈ Finset.range K, (-1 : ℝ) ^ i * ((1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) -
      4 * ∑ i ∈ Finset.range K, (-1 : ℝ) ^ i * ((1 / 239 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
    unfold machinPi; push_cast [arctanPartial_real]; norm_num
  rw [hp, hpi]
  have e5 : (1 / 5 : ℝ) ^ (2 * K + 1) = (1 / 5) * (1 / 25) ^ K := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have e239 : (1 / 239 : ℝ) ^ (2 * K + 1) ≤ (1 / 239) * (1 / 25) ^ K := by
    rw [pow_succ, pow_mul, mul_comm]
    gcongr
    norm_num
  rw [e5] at h5
  have hK : (0 : ℝ) ≤ (1 / 25) ^ K := by positivity
  rw [abs_le] at h5 h239 ⊢
  constructor <;> nlinarith [h5.1, h5.2, h239.1, h239.2]
end Lem72

open STOC2027BoolCSP.Approximation
namespace Lem72

theorem le_two_pow_ceilLog2 (r : ℚ) : (r : ℝ) ≤ 2 ^ ceilLog2 r := by
  have h1 := Int.self_le_zpow_clog (R := ℚ) (b := 2) (by norm_num) r
  have h2 : (2 : ℚ) ^ Int.clog 2 r ≤ (2 : ℚ) ^ ((Int.clog 2 r).toNat : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (Int.self_le_toNat _)
  rw [zpow_natCast] at h2
  have h3 : r ≤ (2 : ℚ) ^ ceilLog2 r := by
    unfold ceilLog2; push_cast at h1 h2 ⊢; linarith
  exact_mod_cast h3

theorem sqrt_approx (N K : ℕ) :
    0 ≤ (Nat.sqrt (N * 4 ^ K) : ℝ) / 2 ^ K ∧
    (Nat.sqrt (N * 4 ^ K) : ℝ) / 2 ^ K ≤ Real.sqrt N ∧
    Real.sqrt N - (Nat.sqrt (N * 4 ^ K) : ℝ) / 2 ^ K ≤ (1 / 2) ^ K := by
  have h1 := Real.nat_sqrt_le_real_sqrt (a := N * 4 ^ K)
  have h2 := Real.real_sqrt_lt_nat_sqrt_succ (a := N * 4 ^ K)
  have hs : Real.sqrt ((N * 4 ^ K : ℕ) : ℝ) = Real.sqrt N * 2 ^ K := by
    push_cast
    rw [Real.sqrt_mul (by positivity), show (4 : ℝ) ^ K = (2 ^ K) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  rw [hs] at h1 h2
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hK]; exact h1
  · rw [one_div, inv_pow, sub_le_iff_le_add, inv_eq_one_div, ← add_div, le_div_iff₀ hK]
    linarith

theorem pow_bound (N : ℕ) (hN : 1 ≤ N) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - 1 / (3 * N))
    (c : ℕ) : x ^ (3 * N * c) ≤ (1 / 2) ^ c := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : x ^ (3 * N) ≤ 1 / 2 := by
    have he : x ≤ Real.exp (-(1 / (3 * N))) := by
      have := Real.add_one_le_exp (-(1 / (3 * (N : ℝ)))); linarith
    have h4 : x ^ (3 * N) ≤ Real.exp (-(1 / (3 * N))) ^ (3 * N) :=
      pow_le_pow_left₀ hx0 he _
    rw [← Real.exp_nat_mul] at h4
    have h5 : ((3 * N : ℕ) : ℝ) * -(1 / (3 * (N : ℝ))) = -1 := by
      push_cast; field_simp
    rw [h5] at h4
    have h6 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (by norm_num)
      have := Real.add_one_le_exp 1; linarith
    linarith
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hx0 _) h3 c

theorem sqrt_lip (a b : ℝ) (ha : 1 / 3 ≤ a) (hb : 1 / 3 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| := by
  have hsa : 1 / 2 ≤ Real.sqrt a := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsb : 1 / 2 ≤ Real.sqrt b := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hab : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    rw [show a - b = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]]
    ring
  rw [hab, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt a + Real.sqrt b)]
  have := abs_nonneg (Real.sqrt a - Real.sqrt b)
  nlinarith
end Lem72

open STOC2027BoolCSP.Approximation
namespace Lem72

set_option maxHeartbeats 1000000 in
theorem scalar_core (N : ℕ) (hN : 1 ≤ N) (μ s p κ β : ℝ) (L : ℕ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ Real.sqrt N) (hs2 : Real.sqrt N - s ≤ μ / (32 * N))
    (hp : |p - Real.pi| ≤ μ / (32 * N)) (hκ : 6 ≤ κ) (hβ0 : 0 ≤ β) (hβN : β ≤ N)
    (hL : ∀ x : ℝ, 0 ≤ x → x ≤ 1 - 1 / (3 * N) → x ^ L ≤ μ / (12 * N ^ 2)) :
    |s * (1 - ∑ j ∈ Finset.Icc 1 L, ((sqrtCoeff j : ℚ) : ℝ) *
        (1 - 1 / (N : ℝ) * (p / κ * β + (1 - p / κ))) ^ j) -
      Real.sqrt (Real.pi / κ * β + (1 - Real.pi / κ))| ≤ μ := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hμN : μ / (32 * N) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [abs_le] at hp
  have hκpos : 0 < κ := by linarith
  set d' := p / κ with hd'
  set d := Real.pi / κ with hd
  have hd'0 : 0 ≤ d' := div_nonneg (by linarith) hκpos.le
  have hd'1 : d' ≤ 0.54 := by rw [hd', div_le_iff₀ hκpos]; nlinarith
  have hd0 : 0 ≤ d := div_nonneg (by linarith) hκpos.le
  have hd1 : d ≤ 0.54 := by rw [hd, div_le_iff₀ hκpos]; nlinarith
  set h' := d' * β + (1 - d') with hh'
  set h := d * β + (1 - d) with hh
  have hh'lo : 1 / 3 ≤ h' := by nlinarith
  have hhlo : 1 / 3 ≤ h := by nlinarith
  have hh'hi : h' ≤ N := by nlinarith
  set x := 1 - 1 / (N : ℝ) * h' with hx
  have hx0 : 0 ≤ x := by
    rw [hx, one_div, ← div_eq_inv_mul, sub_nonneg, div_le_one hNpos]; exact hh'hi
  have hx1 : x ≤ 1 - 1 / (3 * N) := by
    rw [hx]
    have : 1 / (3 * (N : ℝ)) ≤ 1 / N * h' := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hNpos]; nlinarith
    linarith
  have hxlt : x < 1 := by
    have : 0 < 1 / (3 * (N : ℝ)) := by positivity
    linarith
  have h1x : 1 - x = h' / N := by rw [hx]; ring
  obtain ⟨hT0, hT1⟩ := trunc_bound x hx0 hxlt L
  set T := 1 - ∑ j ∈ Finset.Icc 1 L, ((sqrtCoeff j : ℚ) : ℝ) * x ^ j with hT
  have hxL := hL x hx0 hx1
  -- tail bound
  have hinv : 1 / (1 - x) ≤ 3 * N := by
    rw [h1x, one_div_div, div_le_iff₀ (by linarith)]; nlinarith
  have htail : x ^ (L + 1) / (1 - x) ≤ 3 * N * (μ / (12 * N ^ 2)) := by
    rw [div_eq_mul_one_div]
    have hxL1 : x ^ (L + 1) ≤ x ^ L := pow_le_pow_of_le_one hx0 hxlt.le (by omega)
    have : 0 ≤ x ^ (L + 1) := pow_nonneg hx0 _
    have : 0 ≤ 1 / (1 - x) := by rw [h1x]; positivity
    calc x ^ (L + 1) * (1 / (1 - x)) ≤ (μ / (12 * N ^ 2)) * (3 * N) := by
          apply mul_le_mul (hxL1.trans hxL) hinv this (by positivity)
      _ = _ := by ring
  have htail' : 3 * N * (μ / (12 * N ^ 2)) = μ / (4 * N) := by field_simp; ring
  rw [htail'] at htail
  have hsq1x : Real.sqrt N * Real.sqrt (1 - x) = Real.sqrt h' := by
    rw [← Real.sqrt_mul hNpos.le, h1x, mul_div_cancel₀ _ hNpos.ne']
  have hsq1 : Real.sqrt (1 - x) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hsqN : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N := Real.sqrt_sq hNpos.le
  have hsqN0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hμ4N : μ / (4 * N) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  -- three pieces
  have hA : |(s - Real.sqrt N) * T| ≤ 2 * (μ / (32 * N)) := by
    rw [abs_mul, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith [Real.sqrt_nonneg (1 - x)])]
    have hT2 : T ≤ 2 := by linarith
    have hneg : -(s - Real.sqrt N) ≤ μ / (32 * N) := by linarith
    calc -(s - Real.sqrt N) * T ≤ (μ / (32 * N)) * 2 :=
          mul_le_mul hneg hT2 (by linarith [Real.sqrt_nonneg (1 - x)]) (by positivity)
      _ = 2 * (μ / (32 * N)) := by ring
  have hB : |Real.sqrt N * (T - Real.sqrt (1 - x))| ≤ μ / 4 := by
    rw [abs_mul, abs_of_nonneg hsqN0, abs_of_nonneg hT0]
    calc Real.sqrt N * (T - Real.sqrt (1 - x)) ≤ N * (μ / (4 * N)) :=
          mul_le_mul hsqN (hT1.trans htail) hT0 hNpos.le
      _ = μ / 4 := by field_simp
  have hC : |Real.sqrt h' - Real.sqrt h| ≤ μ / 192 := by
    refine (sqrt_lip h' h hh'lo hhlo).trans ?_
    have : h' - h = (p - Real.pi) / κ * (β - 1) := by rw [hh', hh, hd', hd]; ring
    rw [this, abs_mul, abs_div, abs_of_pos hκpos]
    have hb1 : |β - 1| ≤ N := by rw [abs_le]; constructor <;> linarith
    have hp' : |p - Real.pi| ≤ μ / (32 * N) := abs_le.mpr hp
    have hq0 : (0 : ℝ) ≤ μ / (32 * N) / 6 := by positivity
    have hq : |p - Real.pi| / κ ≤ μ / (32 * N) / 6 :=
      div_le_div₀ (by positivity) hp' (by norm_num) hκ
    have hfin : μ / (32 * N) / 6 * N = μ / 192 := by field_simp; ring
    calc |p - Real.pi| / κ * |β - 1| ≤ (μ / (32 * N)) / 6 * N :=
          mul_le_mul hq hb1 (abs_nonneg _) hq0
      _ = μ / 192 := hfin
  have hsplit : s * T - Real.sqrt h =
      (s - Real.sqrt N) * T + Real.sqrt N * (T - Real.sqrt (1 - x)) +
        (Real.sqrt h' - Real.sqrt h) := by
    rw [← hsq1x]; ring
  rw [hsplit]
  have hμN2 : 2 * (μ / (32 * N)) ≤ μ / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hμN
    have : μ / (32 * N) ≤ μ / 32 := by
      apply div_le_div_of_nonneg_left hμ0.le (by norm_num); linarith
    linarith
  have e1 := abs_add_le ((s - Real.sqrt N) * T + Real.sqrt N * (T - Real.sqrt (1 - x)))
    (Real.sqrt h' - Real.sqrt h)
  have e2 := abs_add_le ((s - Real.sqrt N) * T) (Real.sqrt N * (T - Real.sqrt (1 - x)))
  linarith
end Lem72

open STOC2027BoolCSP.Approximation
namespace Lem72

theorem prec_K (N : ℕ) (hN : 1 ≤ N) (μ : ℚ) (hμ0 : 0 < μ) :
    (1 / 2 : ℝ) ^ sfPrec N μ ≤ (μ : ℝ) / (32 * N) := by
  have h := le_two_pow_ceilLog2 (16 * N / μ)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ0
  push_cast at h
  unfold sfPrec
  rw [one_div, inv_pow, pow_succ]
  rw [div_le_iff₀ hμ'] at h
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  rw [div_eq_mul_inv]
  have : (32 * (N : ℝ))⁻¹ * 32 * N = 1 := by field_simp
  nlinarith [inv_pos.mpr (show (0 : ℝ) < 32 * N by positivity)]

theorem sfPrec_pos (N : ℕ) (μ : ℚ) : 1 ≤ sfPrec N μ := by unfold sfPrec; omega

theorem machin_close (N : ℕ) (hN : 1 ≤ N) (μ : ℚ) (hμ0 : 0 < μ) :
    |((machinPi (sfPrec N μ) : ℚ) : ℝ) - Real.pi| ≤ (μ : ℝ) / (32 * N) := by
  refine (machinPi_err _).trans ?_
  refine le_trans ?_ (prec_K N hN μ hμ0)
  obtain ⟨m, hm⟩ : ∃ m, sfPrec N μ = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (sfPrec_pos N μ)).symm⟩
  rw [hm, pow_succ, pow_succ]
  have h1 : (1 / 25 : ℝ) ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h0 : (0 : ℝ) ≤ (1 / 25) ^ m := by positivity
  nlinarith

theorem prec_L (N : ℕ) (hN : 1 ≤ N) (μ : ℚ) (hμ0 : 0 < μ) (x : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 - 1 / (3 * N)) : x ^ sfDegree N μ ≤ (μ : ℝ) / (12 * N ^ 2) := by
  have h := le_two_pow_ceilLog2 (12 * N ^ 2 / μ)
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ0
  push_cast at h
  unfold sfDegree
  refine (pow_bound N hN x hx0 hx1 _).trans ?_
  rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hμ'] at h
  have : (μ : ℝ) / (12 * N ^ 2) * (12 * N ^ 2) = μ := by field_simp
  nlinarith [show (0 : ℝ) < μ / (12 * N ^ 2) by positivity]
end Lem72

open Matrix STOC2027BoolCSP.Approximation
open scoped MatrixOrder

theorem solution (k : ℕ) (hk : 5 ≤ k) (N : ℕ)
    (B : Matrix (Fin N) (Fin N) ℚ) (hB : (ratToReal B).PosSemidef) (hdiag : ∀ i, B i i = 1)
    (μ : ℚ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    opNorm (ratToReal (scoreFactor k N B μ) - psdSqrt (scoreCov k (ratToReal B))) ≤ μ := by
  have hH : (ratToReal B).IsHermitian := hB.isHermitian
  have hsa : IsSelfAdjoint (ratToReal B) := hH
  have hd : ∀ i, ratToReal B i i = 1 := fun i => by simp [ratToReal, hdiag]
  have hδ0 : 0 ≤ ConjInstance.roundDelta k := by
    unfold ConjInstance.roundDelta; positivity
  have hδ1 : ConjInstance.roundDelta k ≤ 1 := by
    unfold ConjInstance.roundDelta
    rw [div_le_one (by positivity)]
    have : (5 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [Real.pi_lt_d2]
  have hcov : (scoreCov k (ratToReal B)).PosSemidef := by
    unfold scoreCov
    exact (hB.smul hδ0).add (Matrix.PosSemidef.one.smul (by linarith))
  rw [Lem72.ratToReal_scoreFactor, Lem72.affine_cfc hH, Lem72.poly_cfc hH _ (by fun_prop),
    Lem72.sqrt_scoreCov_eq_cfc k _ hH hcov, ← cfc_sub ..]
  refine Lem72.opNorm_cfc_le hH _ (μ : ℝ) (by exact_mod_cast hμ0.le) fun i => ?_
  obtain ⟨he0, heN⟩ := Lem72.eig_mem hB hd i
  have hN : 1 ≤ N := by have := i.2; omega
  obtain ⟨hs0, hs1, hs2⟩ := Lem72.sqrt_approx N (sfPrec N μ)
  have hK := Lem72.prec_K N hN μ hμ0
  have hκ : (6 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (5 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have := Lem72.scalar_core N hN μ ((Nat.sqrt (N * 4 ^ sfPrec N μ) : ℝ) / 2 ^ sfPrec N μ)
    (machinPi (sfPrec N μ)) ((k : ℝ) + 1) (hH.eigenvalues i) (sfDegree N μ)
    (by exact_mod_cast hμ0) (by exact_mod_cast hμ1) hs0 hs1 (hs2.trans hK)
    (Lem72.machin_close N hN μ hμ0) hκ he0 heN (Lem72.prec_L N hN μ hμ0)
  unfold ConjInstance.roundDelta
  push_cast
  exact this

