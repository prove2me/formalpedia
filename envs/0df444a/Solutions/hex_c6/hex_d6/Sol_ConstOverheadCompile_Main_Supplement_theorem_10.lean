-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.theorem_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T13:06:31.923679+00:00
-- url     : https://prove2.me/submissions/c1ac4b69-b0b8-4d1a-a67c-b78d33813bc6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient
import Theorems.hex_b8.hex_47.Thm_ConstOverheadCompile_Main_Supplement_lemma_11
import Theorems.hex_d1.hex_dc.Thm_ConstOverheadCompile_Main_Supplement_lemma_12
import Theorems.hex_bd.hex_1b.Thm_ConstOverheadCompile_Main_Supplement_lemma_13

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

namespace Theorem10Helper

/-! ### Part 1: Arithmetic, `lambdaK`, `gammaC`, and Taylor truncation bounds -/

lemma lambdaK_ge_one (K : ℕ) : (1 : ℝ) ≤ lambdaK K := by
  unfold lambdaK
  have h0 : (0 : ℕ) ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.succ_pos K)
  have hnonneg : ∀ k ∈ Finset.range (K + 1), (0 : ℝ) ≤ Real.pi ^ k / (k.factorial : ℝ) := by
    intro k _; positivity
  have := Finset.single_le_sum hnonneg h0
  simpa using this

lemma lambdaK_pos (K : ℕ) : 0 < lambdaK K :=
  lt_of_lt_of_le zero_lt_one (lambdaK_ge_one K)

lemma lambdaK_le_exp_pi (K : ℕ) : lambdaK K ≤ Real.exp Real.pi := by
  unfold lambdaK
  have hsum : HasSum (fun k : ℕ => Real.pi ^ k / (k.factorial : ℝ)) (Real.exp Real.pi) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_mul_inv] using NormedSpace.expSeries_div_hasSum_exp Real.pi
  rw [← hsum.tsum_eq]
  exact hsum.summable.sum_le_tsum (Finset.range (K + 1)) (fun k _ => by positivity)

lemma norm_gammaC_ge (c : ℝ) (n : ℕ) : (0.01 : ℝ) ≤ ‖gammaC c n‖ := by
  unfold gammaC
  rw [norm_div]
  have hexp : ‖Complex.exp (-((Real.pi * ((1 : ℝ) / 2) ^ n : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [show -((Real.pi * ((1 : ℝ) / 2) ^ n : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi * ((1 : ℝ) / 2) ^ n) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lambdaK_pos _))]
  have hle : lambdaK (taylorK c n) ≤ 100 := by
    have h1 := lambdaK_le_exp_pi (taylorK c n)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h2 : Real.exp Real.pi < Real.exp 3.15 := Real.exp_lt_exp.mpr hpi
    have h3 : Real.exp 3.15 < Real.exp 4 := Real.exp_lt_exp.mpr (by norm_num)
    have h4 : Real.exp 4 < 100 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hpow3 : (Real.exp 1) ^ 4 < 3 ^ 4 :=
        pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
      rw [hpow]; norm_num at hpow3; linarith
    linarith
  rw [le_div_iff₀ (lambdaK_pos _)]
  linarith

lemma factorial_ge_pow_div_three (m : ℕ) : ((m : ℝ) / 3) ^ m ≤ (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ j =>
      set m := j + 1 with hm_def
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hstep : (((m + 1 : ℕ) : ℝ) / 3) ^ (m + 1) ≤ ((m : ℝ) / 3) ^ m * (m + 1 : ℝ) := by
        have h1 : (((m + 1 : ℕ) : ℝ) / 3) ^ (m + 1) =
            ((m + 1 : ℝ) / 3) * (((m + 1 : ℝ) / (m : ℝ)) ^ m * ((m : ℝ) / 3) ^ m) := by
          rw [pow_succ', ← mul_pow]
          congr 1
          · exact congrArg (· / 3) (Nat.cast_add_one (R := ℝ) m)
          · congr 1; rw [Nat.cast_add_one]; field_simp
        rw [h1]
        have hrat : ((m + 1 : ℝ) / (m : ℝ)) ^ m ≤ 3 := by
          have hle : (m + 1 : ℝ) / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
            have := Real.add_one_le_exp (1 / (m : ℝ))
            have hEq : 1 / (m : ℝ) + 1 = (m + 1 : ℝ) / (m : ℝ) := by field_simp; ring
            linarith
          calc ((m + 1 : ℝ) / (m : ℝ)) ^ m
              ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hle m
            _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by congr 1; field_simp
            _ ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hnonneg : (0 : ℝ) ≤ ((m : ℝ) / 3) ^ m := by positivity
        have hmul : ((m + 1 : ℝ) / (m : ℝ)) ^ m * ((m : ℝ) / 3) ^ m ≤ 3 * ((m : ℝ) / 3) ^ m :=
          mul_le_mul_of_nonneg_right hrat hnonneg
        have hpos3 : (0 : ℝ) ≤ (m + 1 : ℝ) / 3 := by positivity
        calc ((m + 1 : ℝ) / 3) * (((m + 1 : ℝ) / (m : ℝ)) ^ m * ((m : ℝ) / 3) ^ m)
            ≤ ((m + 1 : ℝ) / 3) * (3 * ((m : ℝ) / 3) ^ m) := mul_le_mul_of_nonneg_left hmul hpos3
          _ = ((m : ℝ) / 3) ^ m * (m + 1 : ℝ) := by ring
      calc (((m + 1 : ℕ) : ℝ) / 3) ^ (m + 1)
          ≤ ((m : ℝ) / 3) ^ m * (m + 1 : ℝ) := hstep
        _ ≤ (m.factorial : ℝ) * (m + 1 : ℝ) := by gcongr
        _ = ((m + 1).factorial : ℝ) := by rw [Nat.factorial_succ m]; push_cast; ring

lemma complex_exp_taylor_tail {z : ℂ} {K : ℕ} (hz : ‖z‖ ≤ 4) (hK : 6 ≤ K) :
    ‖Complex.exp z - ∑ k ∈ Finset.range (K + 1), z ^ k / (k.factorial : ℂ)‖ ≤
      2 * (12 / ((K + 1 : ℕ) : ℝ)) ^ (K + 1) := by
  have hsum : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [div_eq_mul_inv] using NormedSpace.expSeries_div_hasSum_exp z
  have hshift : HasSum (fun k : ℕ => z ^ (K + 1 + k) / ((K + 1 + k).factorial : ℂ))
      (Complex.exp z - ∑ k ∈ Finset.range (K + 1), z ^ k / (k.factorial : ℂ)) := by
    have h1 := (hasSum_nat_add_iff' (K + 1)).mpr hsum
    simpa [add_comm] using h1
  have hgeom : HasSum (fun k : ℕ => (‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ)) * ((1 : ℝ) / 2) ^ k)
      ((‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ)) * 2) := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    have hg2 : (1 - (1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    rw [hg2] at hg
    exact hg.mul_left _
  have hle_term : ∀ k : ℕ, ‖z ^ (K + 1 + k) / ((K + 1 + k).factorial : ℂ)‖ ≤
      (‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ)) * ((1 : ℝ) / 2) ^ k := by
    intro k
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hfac : ((K + 1).factorial : ℝ) * ((K + 2 : ℝ) ^ k) ≤ ((K + 1 + k).factorial : ℝ) := by
      induction k with
      | zero => simp
      | succ j ih =>
        rw [show K + 1 + (j + 1) = (K + 1 + j) + 1 by omega, Nat.factorial_succ (K + 1 + j), pow_succ]
        push_cast
        have hge : (K + 2 : ℝ) ≤ (K + 1 + j + 1 : ℝ) := by
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        have hpos : (0 : ℝ) ≤ ((K + 1).factorial : ℝ) * (K + 2 : ℝ) ^ j := by positivity
        nlinarith
    have hdiv : ‖z‖ ^ (K + 1 + k) / ((K + 1 + k).factorial : ℝ) ≤
        ‖z‖ ^ (K + 1 + k) / (((K + 1).factorial : ℝ) * (K + 2 : ℝ) ^ k) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    calc ‖z‖ ^ (K + 1 + k) / ((K + 1 + k).factorial : ℝ)
        ≤ ‖z‖ ^ (K + 1 + k) / (((K + 1).factorial : ℝ) * (K + 2 : ℝ) ^ k) := hdiv
      _ = (‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ)) * (‖z‖ / (K + 2 : ℝ)) ^ k := by
        rw [pow_add, div_pow]; ring
      _ ≤ (‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ)) * ((1 : ℝ) / 2) ^ k := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) _ k) (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (6 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
  have hnorm_le : ‖Complex.exp z - ∑ k ∈ Finset.range (K + 1), z ^ k / (k.factorial : ℂ)‖ ≤
      (‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ)) * 2 := by
    have h1 := norm_tsum_le_tsum_norm hshift.summable.norm
    rw [hshift.tsum_eq] at h1
    have h2 : ∑' k, ‖z ^ (K + 1 + k) / ((K + 1 + k).factorial : ℂ)‖ ≤
        ∑' k, (‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ)) * ((1 : ℝ) / 2) ^ k :=
      hshift.summable.norm.tsum_le_tsum hle_term hgeom.summable
    rw [hgeom.tsum_eq] at h2
    exact le_trans h1 h2
  have hfact := factorial_ge_pow_div_three (K + 1)
  have hbound : ‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ) ≤ (12 / ((K + 1 : ℕ) : ℝ)) ^ (K + 1) := by
    calc ‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ)
        ≤ 4 ^ (K + 1) / (((K + 1 : ℕ) : ℝ) / 3) ^ (K + 1) := by
          apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity) hfact
      _ = (12 / ((K + 1 : ℕ) : ℝ)) ^ (K + 1) := by
          rw [← div_pow]; congr 1; field_simp; ring
  linarith

lemma taylorK_tail_le {c : ℝ} {n : ℕ} (hc : 250 ≤ c) (hn : 1 ≤ n) :
    6 ≤ taylorK c n ∧ 2 * (12 / ((taylorK c n + 1 : ℕ) : ℝ)) ^ (taylorK c n + 1) ≤ ((1 : ℝ) / 2) ^ (5 * n) := by
  set K := taylorK c n with hK_def
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) + 2) := by
    apply Real.logb_pos (by norm_num)
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hK_ge : c * (n : ℝ) / Real.logb 2 ((n : ℝ) + 2) ≤ (K : ℝ) := Nat.le_ceil _
  by_cases hsmall : n ≤ 256
  · have hlog_le : Real.logb 2 ((n : ℝ) + 2) ≤ 9 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      have : (n : ℝ) ≤ 256 := by exact_mod_cast hsmall
      norm_num; linarith
    have hK_ge_27n : 27 * (n : ℝ) ≤ (K : ℝ) := by
      have h1 : 250 * (n : ℝ) / 9 ≤ c * (n : ℝ) / Real.logb 2 ((n : ℝ) + 2) := by
        apply div_le_div₀ (by positivity) (by nlinarith) hlog_pos hlog_le
      linarith
    have hK6 : 6 ≤ K := by
      have : (27 : ℝ) ≤ (K : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact_mod_cast (by linarith : (6 : ℝ) ≤ (K : ℝ))
    refine ⟨hK6, ?_⟩
    have hrat : 12 / ((K + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (27 : ℝ) ≤ (K : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      push_cast; linarith
    have hpow : (12 / ((K + 1 : ℕ) : ℝ)) ^ (K + 1) ≤ ((1 : ℝ) / 2) ^ (K + 1) :=
      pow_le_pow_left₀ (by positivity) hrat _
    have hexp : 5 * n + 1 ≤ K + 1 := by
      have : (5 * n : ℝ) ≤ (K : ℝ) := by linarith
      have : 5 * n ≤ K := by exact_mod_cast this
      omega
    have hpow2 : ((1 : ℝ) / 2) ^ (K + 1) ≤ ((1 : ℝ) / 2) ^ (5 * n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    calc 2 * (12 / ((K + 1 : ℕ) : ℝ)) ^ (K + 1)
        ≤ 2 * ((1 : ℝ) / 2) ^ (5 * n + 1) := by linarith
      _ = ((1 : ℝ) / 2) ^ (5 * n) := by rw [pow_succ]; ring
  · push_neg at hsmall
    set u := Real.logb 2 ((n : ℝ) + 2) with hu_def
    have hu_gt_8 : 8 < u := by
      rw [hu_def, Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
      have : (257 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall
      norm_num; linarith
    have h2u : (2 : ℝ) ^ u = (n : ℝ) + 2 := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have h2u_half_ge_u : u ≤ (2 : ℝ) ^ (u / 2) := by
      have h1 : (2 : ℝ) ^ (u / 2) = Real.exp ((u / 2) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
      -- Since u > 8, u/2 * log 2 > 4 * 0.69 = 2.76, and exp(x) ≥ 1 + x + x^2/2 + x^3/6
      -- Even simpler: 2^(u/2) ≥ (u/2 * log 2)^2 / 2? Let's use Real.quadratic_le_exp_of_nonneg
      have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hx : 0 ≤ (u / 2) * Real.log 2 := by positivity
      have hexp := Real.sum_le_exp_of_nonneg hx 4
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      rw [h1]
      have hxt : 2.76 < (u / 2) * Real.log 2 := by nlinarith
      nlinarith [sq_nonneg ((u / 2) * Real.log 2)]
    have hK_ge_12 : 12 * (2 : ℝ) ^ (u / 2) ≤ ((K + 1 : ℕ) : ℝ) := by
      have hn257 : (257 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall
      have hn_ge : (2 : ℝ) ^ u / 2 ≤ (n : ℝ) := by linarith
      have h1 : 12 * (2 : ℝ) ^ (u / 2) ≤ 250 * ((2 : ℝ) ^ u / 2) / u := by
        rw [le_div_iff₀ (by linarith)]
        have hsq : (2 : ℝ) ^ (u / 2) * (2 : ℝ) ^ (u / 2) = (2 : ℝ) ^ u := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (u / 2)]
      have h2 : 250 * ((2 : ℝ) ^ u / 2) / u ≤ c * (n : ℝ) / u := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        nlinarith
      push_cast; linarith
    have hK6 : 6 ≤ K := by
      have : (96 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by nlinarith
      have : 96 ≤ K + 1 := by exact_mod_cast this
      omega
    refine ⟨hK6, ?_⟩
    have hrat : 12 / ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(u / 2)) := by
      rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hpow : (12 / ((K + 1 : ℕ) : ℝ)) ^ (K + 1) ≤ ((2 : ℝ) ^ (-(u / 2))) ^ (K + 1) :=
      pow_le_pow_left₀ (by positivity) hrat _
    have hpow_eq : ((2 : ℝ) ^ (-(u / 2))) ^ (K + 1) = (2 : ℝ) ^ (-(u / 2) * ((K + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp_le : -(u / 2) * ((K + 1 : ℕ) : ℝ) ≤ -((5 * n + 1 : ℕ) : ℝ) := by
      have hKu : 250 * (n : ℝ) ≤ u * (K : ℝ) := by
        rw [← div_le_iff₀' (by linarith)]
        have : 250 * (n : ℝ) / u ≤ c * (n : ℝ) / u :=
          div_le_div_of_nonneg_right (by nlinarith) (by linarith)
        linarith
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
    have h2pow : (2 : ℝ) ^ (-(u / 2) * ((K + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((5 * n + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hhalf : (2 : ℝ) ^ (-((5 * n + 1 : ℕ) : ℝ)) = ((1 : ℝ) / 2) ^ (5 * n + 1) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    calc 2 * (12 / ((K + 1 : ℕ) : ℝ)) ^ (K + 1)
        ≤ 2 * ((1 : ℝ) / 2) ^ (5 * n + 1) := by linarith
      _ = ((1 : ℝ) / 2) ^ (5 * n) := by rw [pow_succ]; ring

/-! ### Part 2: Eigenvalues of `selP` / `selProd` and inner products with `plusM` -/

def selEig (n : ℕ) (ℓ : ℕ+) (x : Qubits n) : ℝ :=
  if h : (ℓ : ℕ) ≤ n then (if x ⟨(ℓ : ℕ) - 1, by have := ℓ.pos; omega⟩ then -1 else 1) else 1

lemma selEig_abs (n : ℕ) (ℓ : ℕ+) (x : Qubits n) : |selEig n ℓ x| = 1 := by
  unfold selEig
  split_ifs <;> norm_num

lemma selP_apply_diag (n : ℕ) (ℓ : ℕ+) (x : Qubits n) :
    selP n ℓ x x = ((selEig n ℓ x : ℝ) : ℂ) := by
  unfold selP selEig
  simp only [Matrix.diagonal_apply_eq]
  split_ifs <;> simp

lemma act_selP_ket (n : ℕ) (ℓ : ℕ+) (x : Qubits n) :
    act (selP n ℓ) (ket x) = ((selEig n ℓ x : ℝ) : ℂ) • ket x := by
  ext y
  simp only [act, ket, Matrix.mulVec, dotProduct, selP, Matrix.diagonal_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply, WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single x]
  · by_cases hyx : y = x
    · subst hyx; unfold selEig; simp only [↓reduceIte, mul_one]; split_ifs <;> simp
    · simp [hyx]
  · intro b _ hbx; simp [hbx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

lemma act_selProd_ket (n : ℕ) {k : ℕ} (ℓ : Fin k → ℕ+) (x : Qubits n) :
    act (selProd n ℓ) (ket x) = (((∏ j : Fin k, selEig n (ℓ j) x : ℝ) : ℂ)) • ket x := by
  unfold selProd
  induction k with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty,
      Complex.ofReal_one, one_smul]
    ext y; simp [act]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, show act (selP n (ℓ 0) * (List.ofFn fun i : Fin m => selP n (ℓ i.succ)).prod) (ket x) =
      act (selP n (ℓ 0)) (act (List.ofFn fun i : Fin m => selP n (ℓ i.succ)).prod (ket x)) by
      ext y; simp [act, Matrix.mulVec_mulVec]]
    rw [ih (fun i => ℓ i.succ)]
    rw [show act (selP n (ℓ 0)) (((∏ j : Fin m, selEig n (ℓ j.succ) x : ℝ) : ℂ) • ket x) =
      ((∏ j : Fin m, selEig n (ℓ j.succ) x : ℝ) : ℂ) • act (selP n (ℓ 0)) (ket x) by
      ext y; simp [act, Matrix.mulVec_smul]]
    rw [act_selP_ket, smul_smul, Fin.prod_univ_succ]
    push_cast; ring_nf

lemma hasSum_selEig_series (n : ℕ) (x : Qubits n) :
    HasSum (fun m : ℕ => ((1 : ℝ) / 2) ^ (m + 1) * selEig n ⟨m + 1, Nat.succ_pos m⟩ x)
      ((gradHamEig n x + Real.pi * ((1 : ℝ) / 2) ^ n) / Real.pi) := by
  have hsplit : ∀ m : ℕ, ((1 : ℝ) / 2) ^ (m + 1) * selEig n ⟨m + 1, Nat.succ_pos m⟩ x =
      ((1 : ℝ) / 2) ^ (m + 1) +
      (if h : m < n then ((1 : ℝ) / 2) ^ (m + 1) * ((if x ⟨m, h⟩ then -1 else 1) - 1) else 0) := by
    intro m
    unfold selEig
    by_cases h : m < n
    · have h1 : m + 1 ≤ n := h
      simp only [PNat.mk_coe, h, h1, ↓reduceDIte, Nat.add_sub_cancel]
      ring
    · have h1 : ¬ m + 1 ≤ n := by omega
      simp [h, h1]
  have hgeom : HasSum (fun m : ℕ => ((1 : ℝ) / 2) ^ (m + 1)) 1 := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    have hmul := hg.mul_left ((1 : ℝ) / 2)
    have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [hval] at hmul
    simpa [pow_succ'] using hmul
  have hfin : HasSum (fun m : ℕ => if h : m < n then ((1 : ℝ) / 2) ^ (m + 1) * ((if x ⟨m, h⟩ then -1 else 1) - 1) else 0)
      (∑ j : Fin n, ((1 : ℝ) / 2) ^ ((j : ℕ) + 1) * ((if x j then -1 else 1) - 1)) := by
    have h1 : HasSum (fun m : ℕ => if h : m < n then ((1 : ℝ) / 2) ^ (m + 1) * ((if x ⟨m, h⟩ then -1 else 1) - 1) else 0)
        (∑ m ∈ Finset.range n, if h : m < n then ((1 : ℝ) / 2) ^ (m + 1) * ((if x ⟨m, h⟩ then -1 else 1) - 1) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun m hm => by
        simp only [Finset.mem_range, not_lt] at hm
        simp [not_lt.mpr hm])
    convert h1 using 1
    rw [Finset.sum_fin_eq_sum_range]
  have hsum := hgeom.add hfin
  convert hsum using 1
  · funext m; exact hsplit m
  · have hsum_half : ∀ k : ℕ, ∑ j : Fin k, ((1 : ℝ) / 2) ^ ((j : ℕ) + 1) = 1 - ((1 : ℝ) / 2) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.coe_castSucc, Fin.val_last]
        rw [ih, pow_succ]; ring
    unfold gradHamEig
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi_ne]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_half n]
    ring

lemma abs_gradHamEig_add_le_pi (n : ℕ) (x : Qubits n) :
    |gradHamEig n x + Real.pi * ((1 : ℝ) / 2) ^ n| ≤ Real.pi := by
  have hsum := hasSum_selEig_series n x
  have hgeom : HasSum (fun m : ℕ => ((1 : ℝ) / 2) ^ (m + 1)) 1 := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    have hmul := hg.mul_left ((1 : ℝ) / 2)
    have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [hval] at hmul
    simpa [pow_succ'] using hmul
  have hnorm : ‖(gradHamEig n x + Real.pi * ((1 : ℝ) / 2) ^ n) / Real.pi‖ ≤ 1 := by
    have h1 := norm_tsum_le_tsum_norm hsum.summable.norm
    rw [hsum.tsum_eq] at h1
    have h2 : ∑' m, ‖((1 : ℝ) / 2) ^ (m + 1) * selEig n ⟨m + 1, Nat.succ_pos m⟩ x‖ ≤
        ∑' m, ((1 : ℝ) / 2) ^ (m + 1) := by
      apply hsum.summable.norm.tsum_le_tsum _ hgeom.summable
      intro m
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, selEig_abs n ⟨m + 1, Nat.succ_pos m⟩ x,
        mul_one, abs_of_nonneg (by positivity)]
    rw [hgeom.tsum_eq] at h2
    exact le_trans h1 h2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos] at hnorm
  exact hnorm

lemma norm_plusM (M : ℕ) : ‖plusM M‖ = 1 := by
  have hsq : ‖plusM M‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ x : Qubits M, ‖plusM M x‖ ^ 2 = ((1 : ℝ) / 2) ^ M := by
      intro x
      unfold plusM
      simp only [Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ ^ M)]
      rw [← pow_mul, mul_comm M 2, pow_mul]
      norm_num [inv_pow]
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  nlinarith [norm_nonneg (plusM M)]

lemma inner_plusM_tuplePlusVec (M : ℕ) {k : ℕ} (ℓ : Fin k → ℕ+) (hℓ : tupleLen ℓ ≤ M) :
    @inner ℂ _ _ (plusM M) (tuplePlusVec M ℓ) =
      ((((Real.sqrt 2)⁻¹) ^ tupleLen ℓ : ℝ) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, plusM, tuplePlusVec, WithLp.ofLp_toLp,
    Complex.star_def, Complex.conj_ofReal]
  have hcard : (Finset.univ.filter (fun z : Qubits M =>
      ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → z p = tupleBit ℓ p)).card = 2 ^ (M - tupleLen ℓ) := by
    let S : Finset (Fin M) := Finset.univ.filter (fun p : Fin M => ¬ (p : ℕ) < tupleLen ℓ)
    let e : {z : Qubits M // ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → z p = tupleBit ℓ p} ≃ (S → Bool) :=
      { toFun := fun z p => z.1 p.1
        invFun := fun f =>
          ⟨fun p => if h : (p : ℕ) < tupleLen ℓ then tupleBit ℓ p else f ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩,
           fun p hp => by simp [hp]⟩
        left_inv := fun ⟨z, hz⟩ => by
          ext p; dsimp; split_ifs with hp
          · exact (hz p hp).symm
          · rfl
        right_inv := fun f => by
          ext ⟨p, hp⟩
          have hnot : ¬ (p : ℕ) < tupleLen ℓ := (Finset.mem_filter.mp hp).2
          simp [hnot] }
    have h1 := Fintype.card_congr e
    rw [Fintype.card_subtype, Fintype.card_pi] at h1
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at h1
    rw [h1]
    congr 1
    have hcompl : S.card + (Finset.univ.filter (fun p : Fin M => (p : ℕ) < tupleLen ℓ)).card = M := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
      have hunion : S ∪ Finset.univ.filter (fun p : Fin M => (p : ℕ) < tupleLen ℓ) = Finset.univ := by
        ext p; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hlt_card : (Finset.univ.filter (fun p : Fin M => (p : ℕ) < tupleLen ℓ)).card = tupleLen ℓ := by
      let f : Fin (tupleLen ℓ) ↪ Fin M := ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hmap : Finset.univ.map f = Finset.univ.filter (fun p : Fin M => (p : ℕ) < tupleLen ℓ) := by
        ext p; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, f]
        constructor
        · rintro ⟨i, rfl⟩; exact i.2
        · intro hp; exact ⟨⟨p.1, hp⟩, Fin.ext rfl⟩
      rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  have hsum : ∑ z : Qubits M,
      (if ∀ p : Fin M, (p : ℕ) < tupleLen ℓ → z p = tupleBit ℓ p then
        (((Real.sqrt 2)⁻¹ ^ (M - tupleLen ℓ) : ℝ) : ℂ) else 0) *
      (((Real.sqrt 2)⁻¹ ^ M : ℝ) : ℂ) =
      (((2 ^ (M - tupleLen ℓ) : ℕ) : ℝ) : ℂ) *
        ((((Real.sqrt 2)⁻¹ ^ M : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ ^ (M - tupleLen ℓ) : ℝ) : ℂ)) := by
    simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast; ring
  rw [hsum]
  norm_cast
  have hM : (Real.sqrt 2)⁻¹ ^ M = (Real.sqrt 2)⁻¹ ^ tupleLen ℓ * (Real.sqrt 2)⁻¹ ^ (M - tupleLen ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hℓ]
  rw [hM, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ℝ) ^ (M - tupleLen ℓ) *
      ((Real.sqrt 2)⁻¹ ^ tupleLen ℓ * (Real.sqrt 2)⁻¹ ^ (M - tupleLen ℓ) * (Real.sqrt 2)⁻¹ ^ (M - tupleLen ℓ)) =
      (Real.sqrt 2)⁻¹ ^ tupleLen ℓ * ((2 : ℝ) * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) ^ (M - tupleLen ℓ) by
      rw [mul_pow, mul_pow]; ring]
  have h2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [h2, one_pow, mul_one]

/-! ### Part 3: Eigenvalue approximation via `lemma_11` and circuit combinators -/

noncomputable def hTilde (n : ℕ) (x : Qubits n) : ℝ :=
  (gradHamEig n x + Real.pi * ((1 : ℝ) / 2) ^ n) / Real.pi

noncomputable def truncSelEig (n M k : ℕ) (x : Qubits n) : ℝ :=
  if k = 0 then 1
  else
    ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin M => tupleLen (succTuple f) ≤ M),
      ((1 : ℝ) / 2) ^ tupleLen (succTuple f) * ∏ j : Fin k, selEig n (succTuple f j) x

lemma inner_plusM_phiState (k M : ℕ) :
    @inner ℂ _ _ (plusM M) (phiState k M) =
      if k = 0 then 1
      else
        ((∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin M => tupleLen (succTuple f) ≤ M),
          ((1 : ℝ) / 2) ^ tupleLen (succTuple f) : ℝ) : ℂ) := by
  unfold phiState
  split_ifs with hk
  · rw [inner_self_eq_norm_sq_to_K, norm_plusM]; simp
  · rw [inner_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [inner_smul_right, inner_plusM_tuplePlusVec M (succTuple f) hf.2]
    norm_cast
    rw [← mul_pow]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
    push_cast; rfl

lemma phiState_eig_approx (n M k : ℕ) (hM : 1 ≤ M) (hk : 4 * k ≤ M) (x : Qubits n) :
    |hTilde n x ^ k - truncSelEig n M k x| ≤ (2 : ℝ) ^ (-(M : ℝ) / 12) := by
  unfold truncSelEig
  by_cases hk0 : k = 0
  · subst hk0; simp; positivity
  · simp only [hk0, ↓reduceIte]
    let S : Finset (Fin k → Fin M) :=
      Finset.univ.filter (fun f : Fin k → Fin M => tupleLen (succTuple f) ≤ M)
    let a : ℕ → ℝ := fun m => ((1 : ℝ) / 2) ^ (m + 1) * selEig n ⟨m + 1, Nat.succ_pos m⟩ x
    let b : ℕ → ℝ := fun m => ((1 : ℝ) / 2) ^ (m + 1)
    have htend : Filter.Tendsto (fun N : ℕ => |(∑ m ∈ Finset.range N, a m) ^ k -
        ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) * ∏ j : Fin k, selEig n (succTuple f j) x|)
        Filter.atTop (nhds |hTilde n x ^ k -
          ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) * ∏ j : Fin k, selEig n (succTuple f j) x|) := by
      have ha : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, a m) Filter.atTop (nhds (hTilde n x)) :=
        (hasSum_selEig_series n x).tendsto_sum_nat
      exact ((ha.pow k).sub_const _).abs
    have hcs : 1 - ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) ≤ ‖plusM M - phiState k M‖ := by
      have hinner : @inner ℂ _ _ (plusM M) (plusM M - phiState k M) =
          (((1 - ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) : ℝ) : ℂ)) := by
        rw [inner_sub_right, inner_self_eq_norm_sq_to_K, norm_plusM, inner_plusM_phiState, if_neg hk0]
        simp [S]
      have hnorm_inner := @norm_inner_le_norm ℂ _ _ _ _ (plusM M) (plusM M - phiState k M)
      rw [hinner, norm_plusM, one_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm_inner
      exact le_trans (le_abs_self _) hnorm_inner
    have hbound : ∀ N : ℕ, M ≤ N →
        |(∑ m ∈ Finset.range N, a m) ^ k -
          ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) * ∏ j : Fin k, selEig n (succTuple f j) x| ≤
          1 - ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) := by
      intro N hMN
      have hpow_a : (∑ m ∈ Finset.range N, a m) ^ k =
          ∑ g : Fin k → Fin N, ∏ j : Fin k, a (g j : ℕ) := by
        conv_lhs =>
          rw [← Fin.sum_univ_eq_sum_range a N, ← Fintype.card_fin k, ← Finset.card_univ,
            ← Finset.prod_const, Fintype.prod_sum]
      have hpow_b : (∑ m ∈ Finset.range N, b m) ^ k =
          ∑ g : Fin k → Fin N, ∏ j : Fin k, b (g j : ℕ) := by
        conv_lhs =>
          rw [← Fin.sum_univ_eq_sum_range b N, ← Fintype.card_fin k, ← Finset.card_univ,
            ← Finset.prod_const, Fintype.prod_sum]
      let emb : (Fin k → Fin M) ↪ (Fin k → Fin N) :=
        ⟨fun f j => ⟨(f j : ℕ), lt_of_lt_of_le (f j).2 hMN⟩,
         fun f₁ f₂ h => funext fun j => Fin.ext (by simpa using congrArg Fin.val (congrFun h j))⟩
      let T : Finset (Fin k → Fin N) := S.map emb
      have hsum_T_a : ∑ g ∈ T, ∏ j : Fin k, a (g j : ℕ) =
          ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) * ∏ j : Fin k, selEig n (succTuple f j) x := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro f _
        change (∏ j : Fin k, ((1 : ℝ) / 2) ^ ((f j : ℕ) + 1) * selEig n ⟨(f j : ℕ) + 1, _⟩ x) = _
        rw [Finset.prod_mul_distrib]
        congr 1
        unfold tupleLen succTuple
        rw [← Finset.prod_pow_eq_pow_sum]
        rfl
      have hsum_T_b : ∑ g ∈ T, ∏ j : Fin k, b (g j : ℕ) =
          ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro f _
        change (∏ j : Fin k, ((1 : ℝ) / 2) ^ ((f j : ℕ) + 1)) = _
        unfold tupleLen succTuple
        rw [← Finset.prod_pow_eq_pow_sum]
        rfl
      rw [hpow_a, ← hsum_T_a, ← Finset.sum_sdiff (Finset.subset_univ T)]
      rw [add_sub_cancel_right]
      have htri : |∑ g ∈ Finset.univ \ T, ∏ j : Fin k, a (g j : ℕ)| ≤
          ∑ g ∈ Finset.univ \ T, ∏ j : Fin k, b (g j : ℕ) := by
        calc |∑ g ∈ Finset.univ \ T, ∏ j : Fin k, a (g j : ℕ)|
            ≤ ∑ g ∈ Finset.univ \ T, |∏ j : Fin k, a (g j : ℕ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ g ∈ Finset.univ \ T, ∏ j : Fin k, b (g j : ℕ) := by
              apply Finset.sum_congr rfl
              intro g _
              rw [Finset.abs_prod]
              apply Finset.prod_congr rfl
              intro j _
              dsimp only [a, b]
              rw [abs_mul, selEig_abs n ⟨(g j : ℕ) + 1, Nat.succ_pos _⟩ x, mul_one,
                abs_of_nonneg (by positivity)]
      have hsdiff_b : ∑ g ∈ Finset.univ \ T, ∏ j : Fin k, b (g j : ℕ) =
          (∑ m ∈ Finset.range N, b m) ^ k - ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) := by
        rw [hpow_b, ← hsum_T_b, ← Finset.sum_sdiff (Finset.subset_univ T), add_sub_cancel_right]
      have hsum_b_le : ∑ m ∈ Finset.range N, b m ≤ 1 := by
        have hsum_half : ∀ r : ℕ, ∑ m ∈ Finset.range r, b m = 1 - ((1 : ℝ) / 2) ^ r := by
          intro r
          induction r with
          | zero => simp
          | succ j ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [b]; rw [pow_succ]; ring
        rw [hsum_half N]
        have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ N := by positivity
        linarith
      have hpow_b_le : (∑ m ∈ Finset.range N, b m) ^ k ≤ 1 := by
        calc (∑ m ∈ Finset.range N, b m) ^ k ≤ 1 ^ k :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_b_le k
          _ = 1 := one_pow k
      linarith
    have hle : |hTilde n x ^ k -
        ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) * ∏ j : Fin k, selEig n (succTuple f j) x| ≤
        1 - ∑ f ∈ S, ((1 : ℝ) / 2) ^ tupleLen (succTuple f) :=
      le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨M, hbound⟩)
    exact le_trans hle (le_trans hcs (ConstOverheadCompile.Main.Supplement.lemma_11 M k hM hk))

/-! ### Part 3b: Circuit combinators, `hadamardLayer`, and `phaseNegICircuit` -/

lemma circuit_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).unitary = c₂.unitary * c₁.unitary := by
  simp [Circuit.unitary]

lemma circuit_size_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).size = c₁.size + c₂.size := List.length_append

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  ext i; simp [act, Matrix.mulVec_mulVec]

lemma act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) v = v := by
  ext i; simp [act]

lemma act_vadd {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A (u + v) = act A u + act A v := by
  ext i; simp [act, Matrix.mulVec_add]

lemma act_vsub {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A (u - v) = act A u - act A v := by
  ext i; simp [act, Matrix.mulVec_sub]

lemma act_vsmul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    act A (c • v) = c • act A v := by
  ext i; simp [act, Matrix.mulVec_smul]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (t : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ i ∈ t, f i) = ∑ i ∈ t, act A (f i) := by
  ext y
  simp [act, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma inner_act_left {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    @inner ℂ _ _ (act A u) v = @inner ℂ _ _ u (act (star A) v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, act, Matrix.star_eq_conjTranspose]
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma act_norm_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖act U v‖ = ‖v‖ := by
  have hsq : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : (@inner ℂ _ _ (act U v) (act U v)) = @inner ℂ _ _ v v := by
      rw [inner_act_left, ← act_mul, Matrix.mem_unitaryGroup_iff'.mp hU, act_one]
    have h2 := congrArg RCLike.re h1
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
    exact h2
  nlinarith [norm_nonneg (act U v), norm_nonneg v]

lemma embedOp_star {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp M w) = embedOp (star M) w := by
  ext y z
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · have h' : ∀ a : Fin n, a ∉ Set.range w → z a = y a := fun a ha => (h a ha).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ a : Fin n, a ∉ Set.range w → z a = y a := fun h' => h (fun a ha => (h' a ha).symm)
    rw [if_neg h', if_neg h, star_zero]

lemma embedOp_one {k n : ℕ} (w : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exfalso; apply hyz; funext a
      by_cases ha : a ∈ Set.range w
      · rcases ha with ⟨i, rfl⟩; exact congrFun h2 i
      · exact h1 a ha
    · rfl
    · rfl

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h]
    let lift : Qubits k → Qubits n := fun u a =>
      if ha : a ∈ Set.range w then u (Classical.choose ha) else y a
    have hlift_comp : ∀ u : Qubits k, lift u ∘ w = u := by
      intro u; funext i
      have hi : w i ∈ Set.range w := ⟨i, rfl⟩
      simp only [Function.comp_apply, lift, hi, ↓reduceDIte]
      exact congrArg u (w.injective (Classical.choose_spec hi))
    have hlift_off : ∀ u : Qubits k, ∀ a : Fin n, a ∉ Set.range w → y a = lift u a := by
      intro u a ha; dsimp [lift]; rw [dif_neg ha]
    have hlift_off2 : ∀ u : Qubits k, ∀ a : Fin n, a ∉ Set.range w → lift u a = z a := by
      intro u a ha; dsimp [lift]; rw [dif_neg ha]; exact h a ha
    have hlift_inj : Function.Injective lift := by
      intro u₁ u₂ hu
      have := congrArg (fun f => f ∘ w) hu
      simpa [hlift_comp] using this
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
      apply Finset.sum_congr rfl
      intro u _
      rw [if_pos (hlift_off u), if_pos (hlift_off2 u), hlift_comp u]
    · intro x _ hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
      by_cases hx1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx (x ∘ w); funext a
        by_cases ha : a ∈ Set.range w
        · simp only [lift, ha, ↓reduceDIte, Function.comp_apply]
          rw [Classical.choose_spec ha]
        · simp only [lift, ha, ↓reduceDIte]; exact hx1 a ha
      · rw [if_neg hx1, zero_mul]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
    · have hx2 : ¬ ∀ a : Fin n, a ∉ Set.range w → x a = z a := by
        intro hx2; apply h; intro a ha; exact (hx1 a ha).trans (hx2 a ha)
      rw [if_neg hx2, mul_zero]
    · rw [if_neg hx1, zero_mul]

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a
  · rw [if_pos h]
    have h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a := by
      intro a ha; apply h; rintro ⟨i, hi⟩; exact ha ⟨w i, hi⟩
    have h2 : ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b := by
      intro b hb; apply h; rintro ⟨i, hi⟩; exact hb ⟨i, e.injective hi⟩
    rw [if_pos h1, if_pos h2]; rfl
  · rw [if_neg h]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · rw [if_pos h1]
      have h2 : ¬ ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b := by
        intro h2; apply h; intro a ha
        by_cases hae : a ∈ Set.range e
        · rcases hae with ⟨b, rfl⟩
          exact h2 b (fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩)
        · exact h1 a hae
      rw [if_neg h2]
    · rw [if_neg h1]

def embedCircuit {S : Set Gate} {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit S m) : Circuit S n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans e⟩

lemma embedCircuit_size {S : Set Gate} {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit S m) :
    (embedCircuit e c).size = c.size := List.length_map _

lemma embedCircuit_unitary {S : Set Gate} {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit S m) :
    (embedCircuit e c).unitary = embedOp c.unitary e := by
  induction c with
  | nil => simp [embedCircuit, Circuit.unitary, embedOp_one]
  | cons g gs ih =>
    simp only [embedCircuit, List.map_cons, Circuit.unitary, List.reverse_cons, List.prod_append,
      List.prod_singleton] at ih ⊢
    rw [ih, ← embedOp_trans, ← embedOp_mul]

lemma star_hadamard : star hadamard = hadamard := by
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hadamard, Matrix.of_apply]
  cases a <;> cases b <;> simp

lemma star_cnot : star cnot = cnot := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, cnot, Matrix.of_apply]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp

lemma gateT_pow_seven : gateT ^ 7 = star gateT := by
  have hpow : ∀ k : ℕ, gateT ^ k = Matrix.diagonal (fun a : Bool =>
      if a then (Complex.exp (Complex.I * Real.pi / 4)) ^ k else 1) := by
    intro k
    induction k with
    | zero =>
      ext a b; cases a <;> cases b <;> simp [Matrix.diagonal]
    | succ m ih =>
      rw [pow_succ, ih]
      ext a b
      simp only [gateT, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with hab ha
      · subst hab; rw [pow_succ]
      · simp
      · rfl
  rw [hpow 7]
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateT, Matrix.diagonal_apply]
  cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, star_zero, star_one]
  rw [Complex.star_def, ← Complex.exp_nat_mul, ← Complex.exp_conj]
  rw [show (starRingEnd ℂ) (Complex.I * ↑Real.pi / 4) = -(Complex.I * ↑Real.pi / 4) by
    simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨1, ?_⟩
  push_cast
  ring

lemma gateT_mul_star : gateT * star gateT = 1 := by
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateT,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  cases a <;> cases b <;> simp
  rw [← Complex.exp_conj, ← Complex.exp_add]
  rw [show Complex.I * ↑Real.pi / 4 + (starRingEnd ℂ) (Complex.I * ↑Real.pi / 4) = 0 by
    simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring]
  exact Complex.exp_zero

lemma cnot_mul_self : cnot * cnot = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [cnot, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp

lemma CliffordT_gate_unitary {g : Gate} (hg : g ∈ CliffordT) :
    g.mat ∈ Matrix.unitaryGroup (Qubits g.arity) ℂ := by
  rcases hg with rfl | rfl | rfl
  · rw [Matrix.mem_unitaryGroup_iff]
    change (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
      star (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (hadamard * star hadamard) (y 0) (z 0) = (1 : Matrix Bool Bool ℂ) (y 0) (z 0) := by
      rw [star_hadamard, hadamard_mul_self]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 1, hadamard (y 0) (x 0) * star (hadamard (z 0) (x 0)) =
        ∑ b : Bool, hadamard (y 0) b * star (hadamard (z 0) b) := by
      let e : Qubits 1 ≃ Bool :=
        { toFun := fun x => x 0, invFun := fun b _ => b,
          left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
      exact Equiv.sum_comp e (fun b => hadamard (y 0) b * star (hadamard (z 0) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_one] using hmul
  · rw [Matrix.mem_unitaryGroup_iff]
    change (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
      star (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (gateT * star gateT) (y 0) (z 0) = (1 : Matrix Bool Bool ℂ) (y 0) (z 0) := by
      rw [gateT_mul_star]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 1, gateT (y 0) (x 0) * star (gateT (z 0) (x 0)) =
        ∑ b : Bool, gateT (y 0) b * star (gateT (z 0) b) := by
      let e : Qubits 1 ≃ Bool :=
        { toFun := fun x => x 0, invFun := fun b _ => b,
          left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
      exact Equiv.sum_comp e (fun b => gateT (y 0) b * star (gateT (z 0) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_one] using hmul
  · rw [Matrix.mem_unitaryGroup_iff]
    change (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) *
      star (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (cnot * star cnot) (y 0, y 1) (z 0, z 1) = (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y 0, y 1) (z 0, z 1) := by
      rw [star_cnot, cnot_mul_self]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 2, cnot (y 0, y 1) (x 0, x 1) * star (cnot (z 0, z 1) (x 0, x 1)) =
        ∑ b : Bool × Bool, cnot (y 0, y 1) b * star (cnot (z 0, z 1) b) := by
      let e : Qubits 2 ≃ Bool × Bool :=
        { toFun := fun x => (x 0, x 1),
          invFun := fun p i => if i = 0 then p.1 else p.2,
          left_inv := fun x => by funext i; fin_cases i <;> rfl,
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Equiv.sum_comp e (fun b => cnot (y 0, y 1) b * star (cnot (z 0, z 1) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_two] using hmul

lemma embedOp_mem_unitaryGroup {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, embedOp_star, ← embedOp_mul,
    Matrix.mem_unitaryGroup_iff.mp hM, embedOp_one]

lemma cliffordT_circuit_unitary {n : ℕ} (c : Circuit CliffordT n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil => simp [Circuit.unitary]
  | cons g gs ih =>
    simp only [Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton] at ih ⊢
    exact Submonoid.mul_mem _ ih (embedOp_mem_unitaryGroup (CliffordT_gate_unitary g.mem) g.wires)

open scoped Classical in
noncomputable def adjointGate {n : ℕ} (g : GateApp CliffordT n) : Circuit CliffordT n :=
  if g.gate = Gate.ofMatrix1 gateT then List.replicate 7 g else [g]

lemma adjointGate_size {n : ℕ} (g : GateApp CliffordT n) :
    (adjointGate g).size ≤ 7 := by
  unfold adjointGate
  split_ifs <;> simp [Circuit.size]

lemma adjointGate_unitary {n : ℕ} (g : GateApp CliffordT n) :
    (adjointGate g).unitary = star (embedOp g.gate.mat g.wires) := by
  unfold adjointGate
  rw [embedOp_star]
  split_ifs with hT
  · simp only [Circuit.unitary, List.map_replicate, List.reverse_replicate, List.prod_replicate]
    have hpow : ∀ m : ℕ, (embedOp g.gate.mat g.wires) ^ m = embedOp (g.gate.mat ^ m) g.wires := by
      intro m
      induction m with
      | zero => simp [embedOp_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← embedOp_mul]
    rw [hpow 7]
    congr 1
    rcases g with ⟨gate, mem, wires⟩
    dsimp at hT ⊢
    subst hT
    have hsub : ∀ m : ℕ, (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) ^ m =
        (gateT ^ m).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
      intro m
      induction m with
      | zero =>
        ext y z
        simp only [pow_zero, Matrix.one_apply, Matrix.submatrix_apply, funext_iff, Fin.forall_fin_one]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        ext y z
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        let e : Qubits 1 ≃ Bool :=
          { toFun := fun x => x 0, invFun := fun b _ => b,
            left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
        exact Equiv.sum_comp e (fun b => (gateT ^ k) (y 0) b * gateT b (z 0))
    exact (hsub 7).trans (by rw [gateT_pow_seven]; rfl)
  · simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton]
    congr 1
    rcases g with ⟨gate, mem, wires⟩
    dsimp at hT ⊢
    rcases mem with rfl | rfl | rfl
    · change hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) =
        star (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
      ext y z
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact (congrFun (congrFun star_hadamard (y 0)) (z 0)).symm
    · exact absurd rfl hT
    · change cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)) =
        star (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
      ext y z
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact (congrFun (congrFun star_cnot (y 0, y 1)) (z 0, z 1)).symm

noncomputable def adjointCircuit {n : ℕ} (c : Circuit CliffordT n) : Circuit CliffordT n :=
  (c.map adjointGate).reverse.flatten

lemma adjointCircuit_size {n : ℕ} (c : Circuit CliffordT n) :
    (adjointCircuit c).size ≤ 7 * c.size := by
  induction c with
  | nil => simp [adjointCircuit, Circuit.size]
  | cons g gs ih =>
    simp only [adjointCircuit, List.map_cons, List.reverse_cons, List.flatten_append,
      List.flatten_singleton, Circuit.size, List.length_append, List.length_cons] at ih ⊢
    have h1 := adjointGate_size g
    simp only [Circuit.size] at h1
    omega

lemma adjointCircuit_unitary {n : ℕ} (c : Circuit CliffordT n) :
    (adjointCircuit c).unitary = star c.unitary := by
  induction c with
  | nil => simp [adjointCircuit, Circuit.unitary]
  | cons g gs ih =>
    simp only [adjointCircuit, List.map_cons, List.reverse_cons, List.flatten_append,
      List.flatten_singleton] at ih ⊢
    rw [circuit_unitary_append, ih, adjointGate_unitary]
    simp only [Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, star_mul]

def emb1 {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => w, fun a b _ => Subsingleton.elim a b⟩

noncomputable def hadamardApp {n : ℕ} (w : Fin n) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix1 hadamard, Or.inl rfl, emb1 w⟩

noncomputable def gateTApp {n : ℕ} (w : Fin n) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix1 gateT, Or.inr (Or.inl rfl), emb1 w⟩

noncomputable def hadamardLayer (m : ℕ) : Circuit CliffordT m :=
  (List.finRange m).map hadamardApp

lemma hadamardLayer_size (m : ℕ) : (hadamardLayer m).size = m := by
  simp [hadamardLayer, Circuit.size]

lemma act_hadamard_single {m : ℕ} (w : Fin m) (ψ : EuclideanSpace ℂ (Qubits m)) (z : Qubits m) :
    act (Circuit.unitary [hadamardApp w]) ψ z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ (Function.update z w false) + (if z w then -1 else 1) * ψ (Function.update z w true)) := by
  simp only [act, Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    hadamardApp, embedOp, Matrix.mulVec, dotProduct, Matrix.of_apply, Gate.ofMatrix1,
    Matrix.submatrix_apply, Function.comp_apply, WithLp.ofLp_toLp]
  have hsub : ∀ x : Qubits m,
      (if ∀ a : Fin m, a ∉ Set.range (emb1 w) → z a = x a then
        (if z w = true ∧ x w = true then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0) * ψ x =
      (if x = Function.update z w false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ (Function.update z w false) else 0) +
      (if x = Function.update z w true then
        (if z w = true then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          ψ (Function.update z w true) else 0) := by
    intro x
    have hne : Function.update z w false ≠ Function.update z w true := by
      intro h; have := congrFun h w; simp at this
    by_cases h0 : x = Function.update z w false
    · subst h0
      have hoff : ∀ a : Fin m, a ∉ Set.range (emb1 w) → z a = Function.update z w false a := by
        intro a ha
        have haw : a ≠ w := fun h => ha ⟨0, h.symm⟩
        simp [Function.update_of_ne haw]
      rw [if_pos hoff]
      cases z w <;> simp [hne, Function.update_self]
    · by_cases h1 : x = Function.update z w true
      · subst h1
        have hoff : ∀ a : Fin m, a ∉ Set.range (emb1 w) → z a = Function.update z w true a := by
          intro a ha
          have haw : a ≠ w := fun h => ha ⟨0, h.symm⟩
          simp [Function.update_of_ne haw]
        rw [if_pos hoff]
        cases z w <;> simp [h0, Function.update_self]
      · have hnot : ¬ ∀ a : Fin m, a ∉ Set.range (emb1 w) → z a = x a := by
          intro h
          cases hxw : x w
          · apply h0; funext a
            by_cases haw : a = w
            · subst haw; simp [hxw]
            · simp [Function.update_of_ne haw, (h a (by rintro ⟨i, hi⟩; exact haw hi.symm)).symm]
          · apply h1; funext a
            by_cases haw : a = w
            · subst haw; simp [hxw]
            · simp [Function.update_of_ne haw, (h a (by rintro ⟨i, hi⟩; exact haw hi.symm)).symm]
        rw [if_neg hnot]
        simp [h0, h1]
  have hhad : ∀ a b : Bool, hadamard a b =
      if a = true ∧ b = true then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro a b; cases a <;> cases b <;> simp [hadamard]
  have hsum : ∑ x : Qubits m,
      (if ∀ a : Fin m, a ∉ Set.range (emb1 w) → z a = x a then
        hadamard (z (emb1 w 0)) (x (emb1 w 0))
      else 0) * ψ x =
      ∑ x : Qubits m,
        ((if x = Function.update z w false then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ (Function.update z w false) else 0) +
        (if x = Function.update z w true then
          (if z w = true then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            ψ (Function.update z w true) else 0)) := by
    apply Finset.sum_congr rfl; intro x _
    rw [hhad]; exact hsub x
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ↓reduceIte]
  cases z w <;> simp <;> ring

lemma act_hadamardList_zeroKet {m : ℕ} (l : List (Fin m)) (hnd : l.Nodup) :
    act (Circuit.unitary (l.map hadamardApp)) (zeroKet m) =
      WithLp.toLp 2 fun z =>
        (if ∀ i : Fin m, i ∉ l → z i = false then
          ((((Real.sqrt 2)⁻¹) ^ l.length : ℝ) : ℂ) else 0) := by
  induction l using List.reverseRecOn with
  | nil =>
    ext z
    simp [Circuit.unitary, act_one, zeroKet, ket, Pi.single_apply, funext_iff]
  | append_singleton ws w ih =>
    have hnd_ws : ws.Nodup := (List.nodup_append.mp hnd).1
    have hw_not_mem : w ∉ ws := by
      intro hw
      exact (List.nodup_append.mp hnd).2.2 w hw w (List.mem_singleton.mpr rfl) rfl
    rw [List.map_append, List.map_singleton, circuit_unitary_append, act_mul, ih hnd_ws]
    ext z
    rw [act_hadamard_single]
    simp only [WithLp.ofLp_toLp, List.length_append, List.length_singleton, List.mem_append,
      List.mem_singleton, not_or]
    by_cases hrest : ∀ i : Fin m, i ∉ ws ∧ i ≠ w → z i = false
    · have h0 : ∀ i : Fin m, i ∉ ws → Function.update z w false i = false := by
        intro i hi
        by_cases hiw : i = w
        · subst hiw; simp
        · simp [Function.update_of_ne hiw, hrest i ⟨hi, hiw⟩]
      have h1 : ¬ ∀ i : Fin m, i ∉ ws → Function.update z w true i = false := by
        intro h; have := h w hw_not_mem; simp at this
      rw [if_pos h0, if_neg h1, if_pos hrest, mul_zero, add_zero]
      push_cast; rw [pow_succ']
    · have h0 : ¬ ∀ i : Fin m, i ∉ ws → Function.update z w false i = false := by
        intro h; apply hrest; intro i ⟨hi, hiw⟩
        have := h i hi; rwa [Function.update_of_ne hiw] at this
      have h1 : ¬ ∀ i : Fin m, i ∉ ws → Function.update z w true i = false := by
        intro h; have := h w hw_not_mem; simp at this
      rw [if_neg h0, if_neg h1, if_neg hrest]; ring

lemma act_hadamardLayer_zeroKet (m : ℕ) :
    act (hadamardLayer m).unitary (zeroKet m) = plusM m := by
  rw [hadamardLayer, act_hadamardList_zeroKet (List.finRange m) (List.nodup_finRange m)]
  ext z; simp [plusM, List.mem_finRange]

lemma act_star_hadamardLayer_zeroKet (m : ℕ) :
    act (star (hadamardLayer m).unitary) (zeroKet m) = plusM m := by
  have hgen : ∀ l : List (Fin m),
      star (Circuit.unitary (l.map hadamardApp)) = Circuit.unitary (l.reverse.map hadamardApp) := by
    intro l
    induction l with
    | nil => simp [Circuit.unitary]
    | cons w ws ih =>
      simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_singleton,
        Circuit.unitary, List.reverse_append, List.reverse_singleton, List.prod_append,
        List.prod_singleton, star_mul, List.map_nil, List.reverse_nil, List.prod_nil, one_mul] at ih ⊢
      rw [ih, embedOp_star]
      congr 1
      change embedOp (star (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))) (emb1 w) =
        embedOp (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (emb1 w)
      congr 1
      ext y z
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact congrFun (congrFun star_hadamard (y 0)) (z 0)
  rw [hadamardLayer, hgen, act_hadamardList_zeroKet _ ((List.nodup_reverse).mpr (List.nodup_finRange m))]
  ext z; simp [plusM, List.mem_finRange]

lemma act_gateT_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (Circuit.unitary [gateTApp w]) (ket z) =
      (if z w then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket z := by
  have h1 : ∀ y : Qubits n, act (Circuit.unitary [gateTApp w]) (ket z) y =
      (Circuit.unitary [gateTApp w]) y z := by
    intro y; simp [act, ket]
  ext y
  rw [h1]
  simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    gateTApp, embedOp, Matrix.of_apply, Gate.ofMatrix1, Matrix.submatrix_apply, Function.comp_apply,
    gateT, Matrix.diagonal_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket, PiLp.single_apply]
  have hemb : emb1 w 0 = w := rfl
  by_cases hyz : y = z
  · subst hyz; simp [hemb]
  · rw [if_neg hyz, mul_zero]
    split_ifs with h1 h2
    · exfalso; apply hyz; funext a
      rw [hemb] at h2
      by_cases haw : a = w
      · subst haw; exact h2
      · exact h1 a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    · exfalso; apply hyz; funext a
      rw [hemb] at h2
      by_cases haw : a = w
      · subst haw; exact h2
      · exact h1 a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    · rfl
    · rfl

lemma act_gateT_pow_ket {n : ℕ} (w : Fin n) (m : ℕ) (z : Qubits n) :
    act (Circuit.unitary (List.replicate m (gateTApp w))) (ket z) =
      (if z w then (Complex.exp (Complex.I * Real.pi / 4)) ^ m else 1) • ket z := by
  induction m with
  | zero => simp [Circuit.unitary, act_one]
  | succ k ih =>
    rw [List.replicate_succ, show gateTApp w :: List.replicate k (gateTApp w) =
      [gateTApp w] ++ List.replicate k (gateTApp w) from rfl,
      circuit_unitary_append, act_mul, act_gateT_ket, act_vsmul, ih, smul_smul]
    cases z w <;> simp [pow_succ']

noncomputable def phaseNegICircuit (r : ℕ) : Circuit CliffordT r :=
  (if h1 : 1 ≤ r then List.replicate 6 (gateTApp ⟨r - 1, by omega⟩) else []) ++
  (if h2 : 2 ≤ r then List.replicate 4 (gateTApp ⟨r - 2, by omega⟩) else [])

lemma phaseNegICircuit_size (r : ℕ) : (phaseNegICircuit r).size ≤ 10 := by
  unfold phaseNegICircuit
  rw [circuit_size_append]
  split_ifs <;> simp [Circuit.size]

lemma exp_I_pi_div_4_pow_6 : (Complex.exp (Complex.I * Real.pi / 4)) ^ 6 = -Complex.I := by
  rw [← Complex.exp_nat_mul]
  rw [show ((6 : ℕ) : ℂ) * (Complex.I * ↑Real.pi / 4) =
      ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I]
  have hcos : Complex.cos ((3 * Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two]; simp
  have hsin : Complex.sin ((3 * Real.pi / 2 : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_sin, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]; simp
  rw [hcos, hsin]; ring

lemma exp_I_pi_div_4_pow_4 : (Complex.exp (Complex.I * Real.pi / 4)) ^ 4 = -1 := by
  rw [← Complex.exp_nat_mul]
  rw [show ((4 : ℕ) : ℂ) * (Complex.I * ↑Real.pi / 4) = (Real.pi : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

lemma act_phaseNegICircuit_ket {r : ℕ} (k : ℕ) (hk : k < 2 ^ r) :
    act (phaseNegICircuit r).unitary (ket (natToBits r k)) =
      ((-Complex.I) ^ k) • ket (natToBits r k) := by
  have hbn : bitsToNat (natToBits r k) = k := by
    have h1 : bitsToNat (natToBits r k) = k % 2 ^ r := by
      have := bitsEquivFin_apply (natToBits r k)
      simpa [natToBits] using this.symm
    rwa [Nat.mod_eq_of_lt hk] at h1
  unfold phaseNegICircuit
  rw [circuit_unitary_append, act_mul]
  by_cases h1 : 1 ≤ r
  · by_cases h2 : 2 ≤ r
    · simp only [h1, h2, ↓reduceDIte]
      rw [act_gateT_pow_ket, act_vsmul, act_gateT_pow_ket, smul_smul,
        exp_I_pi_div_4_pow_6, exp_I_pi_div_4_pow_4]
      congr 1
      set b := natToBits r k
      have hdecomp : bitsToNat b =
          (if b ⟨r - 1, by omega⟩ then 1 else 0) +
          2 * (if b ⟨r - 2, by omega⟩ then 1 else 0) +
          4 * ∑ i ∈ Finset.univ.filter (fun i : Fin r => (i : ℕ) < r - 2),
            if b i then 2 ^ (r - 3 - (i : ℕ)) else 0 := by
        unfold bitsToNat
        have hpart : (Finset.univ : Finset (Fin r)) =
            {⟨r - 1, by omega⟩} ∪ ({⟨r - 2, by omega⟩} ∪
              Finset.univ.filter (fun i : Fin r => (i : ℕ) < r - 2)) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_filter, true_and, true_iff, Fin.ext_iff]; have := i.2; omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton, Finset.sum_singleton]
        · have h1pow : r - 1 - (r - 1) = 0 := by omega
          have h2pow : r - 1 - (r - 2) = 1 := by omega
          rw [h1pow, h2pow, pow_zero, pow_one, Finset.mul_sum]
          have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin r => (i : ℕ) < r - 2),
              (if b i then 2 ^ (r - 1 - (i : ℕ)) else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin r => (i : ℕ) < r - 2),
                4 * (if b i then 2 ^ (r - 3 - (i : ℕ)) else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mem_filter] at hi
            split_ifs
            · have heq : r - 1 - (i : ℕ) = (r - 3 - (i : ℕ)) + 2 := by omega
              rw [heq, pow_add]; ring
            · simp
          rw [hrest]; split_ifs <;> ring
        · simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · simp only [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_filter, Fin.ext_iff, Finset.mem_univ, true_and]; omega
      rw [← hbn, hdecomp]
      have hi4 : (-Complex.I) ^ 4 = 1 := by
        have : (-Complex.I) ^ 2 = -1 := by simp [pow_two]
        calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [this]
          _ = 1 := by norm_num
      rw [pow_add, pow_add, pow_mul (-Complex.I) 4, hi4, one_pow, mul_one]
      cases b ⟨r - 1, by omega⟩ <;> cases b ⟨r - 2, by omega⟩ <;> simp [pow_two]
    · have hr1 : r = 1 := by omega
      subst hr1
      simp only [le_refl, ↓reduceDIte, show ¬ (2 ≤ 1) by omega]
      rw [show Circuit.unitary ([] : Circuit CliffordT 1) = 1 by simp [Circuit.unitary],
        act_one, act_gateT_pow_ket, exp_I_pi_div_4_pow_6]
      congr 1
      have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · have hb : natToBits 1 0 0 = false := by
          by_contra h
          have ht : natToBits 1 0 0 = true := by cases h' : natToBits 1 0 0 <;> simp_all
          dsimp [bitsToNat] at hbn; rw [Fin.sum_univ_one] at hbn; simp [ht] at hbn
        simp [hb]
      · have hb : natToBits 1 1 0 = true := by
          by_contra h
          have hf : natToBits 1 1 0 = false := by cases h' : natToBits 1 1 0 <;> simp_all
          dsimp [bitsToNat] at hbn; rw [Fin.sum_univ_one] at hbn; simp [hf] at hbn
        simp [hb]
  · have hr0 : r = 0 := by omega
    subst hr0
    have hk0 : k = 0 := by omega
    subst hk0
    simp [Circuit.unitary, act_one]

/-! ### Part 4: General tensor-factor action and assembly of `theorem_10` -/

noncomputable def tensorWith {total k rest : ℕ}
    (e : Qubits total ≃ Qubits k × Qubits rest)
    (v₁ : EuclideanSpace ℂ (Qubits k)) (v₂ : EuclideanSpace ℂ (Qubits rest)) :
    EuclideanSpace ℂ (Qubits total) :=
  WithLp.toLp 2 fun z => v₁ (e z).1 * v₂ (e z).2

lemma norm_tensorWith {total k rest : ℕ}
    (e : Qubits total ≃ Qubits k × Qubits rest)
    (v₁ : EuclideanSpace ℂ (Qubits k)) (v₂ : EuclideanSpace ℂ (Qubits rest)) :
    ‖tensorWith e v₁ v₂‖ = ‖v₁‖ * ‖v₂‖ := by
  have hsq : ‖tensorWith e v₁ v₂‖ ^ 2 = (‖v₁‖ * ‖v₂‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [tensorWith, WithLp.ofLp_toLp, Equiv.apply_symm_apply, norm_mul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith [norm_nonneg (tensorWith e v₁ v₂), mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂)]

lemma inner_tensorWith {total k rest : ℕ}
    (e : Qubits total ≃ Qubits k × Qubits rest)
    (u₁ v₁ : EuclideanSpace ℂ (Qubits k)) (u₂ v₂ : EuclideanSpace ℂ (Qubits rest)) :
    @inner ℂ _ _ (tensorWith e u₁ u₂) (tensorWith e v₁ v₂) =
      @inner ℂ _ _ u₁ v₁ * @inner ℂ _ _ u₂ v₂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    tensorWith, WithLp.ofLp_toLp]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, star_mul']
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma act_embedOp_tensorWith {total k rest : ℕ}
    (w : Fin k ↪ Fin total)
    (e : Qubits total ≃ Qubits k × Qubits rest)
    (he_fst : ∀ z : Qubits total, (e z).1 = z ∘ w)
    (he_snd : ∀ y z : Qubits total, (e y).2 = (e z).2 ↔ ∀ a : Fin total, a ∉ Set.range w → y a = z a)
    (M : Matrix (Qubits k) (Qubits k) ℂ)
    (v₁ : EuclideanSpace ℂ (Qubits k)) (v₂ : EuclideanSpace ℂ (Qubits rest)) :
    act (embedOp M w) (tensorWith e v₁ v₂) = tensorWith e (act M v₁) v₂ := by
  ext z
  simp only [act, embedOp, tensorWith, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_toLp]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ x : Qubits k, ∀ y : Qubits rest,
      (if ∀ a : Fin total, a ∉ Set.range w → z a = e.symm (x, y) a then
        M (z ∘ w) (e.symm (x, y) ∘ w) else 0) * (v₁ (e (e.symm (x, y))).1 * v₂ (e (e.symm (x, y))).2) =
      if y = (e z).2 then M (e z).1 x * v₁ x * v₂ (e z).2 else 0 := by
    intro x y
    rw [Equiv.apply_symm_apply]
    have hiff : (∀ a : Fin total, a ∉ Set.range w → z a = e.symm (x, y) a) ↔ (e z).2 = y := by
      have := he_snd z (e.symm (x, y))
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    by_cases hy : y = (e z).2
    · subst hy
      rw [if_pos (hiff.mpr rfl), if_pos rfl, ← he_fst z, ← he_fst (e.symm (x, (e z).2)),
        Equiv.apply_symm_apply]
      ring
    · have hnot : ¬ (e z).2 = y := fun h => hy h.symm
      rw [if_neg (mt hiff.mp hnot), if_neg hy, zero_mul]
  simp_rw [hinner]
  have hsum : ∀ x : Qubits k, ∑ y : Qubits rest,
      (if y = (e z).2 then M (e z).1 x * v₁ x * v₂ (e z).2 else 0) =
      M (e z).1 x * v₁ x * v₂ (e z).2 := by
    intro x; rw [Finset.sum_ite_eq' Finset.univ]; simp
  simp_rw [hsum, ← Finset.sum_mul]

/-- The 5-register tensor product on `n + (r + B' + M + b)` wires:
`data (n) | kReg (r) | gReg (B') | mReg (M) | bReg (b)`. -/
noncomputable def tensor5 {n r B' M b : ℕ}
    (v_n : EuclideanSpace ℂ (Qubits n))
    (v_r : EuclideanSpace ℂ (Qubits r))
    (v_B' : EuclideanSpace ℂ (Qubits B'))
    (v_M : EuclideanSpace ℂ (Qubits M))
    (v_b : EuclideanSpace ℂ (Qubits b)) :
    EuclideanSpace ℂ (Qubits (n + (r + B' + M + b))) :=
  WithLp.toLp 2 fun z =>
    v_n (fun i => z ⟨i.1, by omega⟩) *
    v_r (fun i => z ⟨n + i.1, by omega⟩) *
    v_B' (fun i => z ⟨n + r + i.1, by omega⟩) *
    v_M (fun i => z ⟨n + r + B' + i.1, by omega⟩) *
    v_b (fun i => z ⟨n + r + B' + M + i.1, by omega⟩)

/-- Convenience 4-register tensor product grouping `(r + B')` together for `PREP`. -/
noncomputable def tensorPrep {n r B' M b : ℕ}
    (v_n : EuclideanSpace ℂ (Qubits n))
    (v_P : EuclideanSpace ℂ (Qubits (r + B')))
    (v_M : EuclideanSpace ℂ (Qubits M))
    (v_b : EuclideanSpace ℂ (Qubits b)) :
    EuclideanSpace ℂ (Qubits (n + (r + B' + M + b))) :=
  WithLp.toLp 2 fun z =>
    v_n (fun i => z ⟨i.1, by omega⟩) *
    v_P (fun i => z ⟨n + i.1, by omega⟩) *
    v_M (fun i => z ⟨n + r + B' + i.1, by omega⟩) *
    v_b (fun i => z ⟨n + r + B' + M + i.1, by omega⟩)

lemma tensorPrep_kTensor {n r B' M b : ℕ} (k : ℕ)
    (v_n : EuclideanSpace ℂ (Qubits n))
    (v_B' : EuclideanSpace ℂ (Qubits B'))
    (v_M : EuclideanSpace ℂ (Qubits M))
    (v_b : EuclideanSpace ℂ (Qubits b)) :
    tensorPrep (r := r) (B' := B') v_n (kTensor r k v_B') v_M v_b =
      tensor5 v_n (ket (natToBits r k)) v_B' v_M v_b := by
  ext z
  simp only [tensorPrep, tensor5, kTensor, ket, Pi.single_apply, WithLp.ofLp_toLp]
  have h1 : (fun i : Fin r => z ⟨n + (Fin.castAdd B' i).1, by omega⟩) =
      (fun i : Fin r => z ⟨n + i.1, by omega⟩) := rfl
  have h2 : (fun i : Fin B' => z ⟨n + (Fin.natAdd r i).1, by omega⟩) =
      (fun i : Fin B' => z ⟨n + r + i.1, by omega⟩) := by
    funext i; congr 1; ext; simp; omega
  rw [h1, h2]
  by_cases h : (fun i : Fin r => z ⟨n + i.1, by omega⟩) = natToBits r k
  · simp [h]
  · have h' : ¬ natToBits r k = (fun i : Fin r => z ⟨n + i.1, by omega⟩) := fun e => h e.symm
    simp [h, h']

lemma projZero_eq_inner_tensorPrep {n r B' M b : ℕ}
    (ψ : EuclideanSpace ℂ (Qubits (n + (r + B' + M + b)))) (x : Qubits n) :
    projZero ψ x =
      @inner ℂ _ _ (tensorPrep (r := r) (B' := B') (ket x) (zeroKet (r + B')) (zeroKet M) (zeroKet b)) ψ := by
  simp only [projZero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    tensorPrep, ket, zeroKet, PiLp.single_apply, WithLp.ofLp_toLp]
  let z₀ : Qubits (n + (r + B' + M + b)) := Fin.append x (fun _ => false)
  rw [Finset.sum_eq_single z₀]
  · have hx : (fun i : Fin n => z₀ ⟨i.1, by omega⟩) = x := by
      funext i; exact Fin.append_left x (fun _ => false) i
    have hP : (fun i : Fin (r + B') => z₀ ⟨n + i.1, by omega⟩) = (fun _ => false) := by
      funext i
      have : (⟨n + i.1, by omega⟩ : Fin (n + (r + B' + M + b))) =
          Fin.natAdd n ⟨i.1, by omega⟩ := Fin.ext rfl
      dsimp only [z₀]; rw [this, Fin.append_right]
    have hM : (fun i : Fin M => z₀ ⟨n + r + B' + i.1, by omega⟩) = (fun _ => false) := by
      funext i
      have : (⟨n + r + B' + i.1, by omega⟩ : Fin (n + (r + B' + M + b))) =
          Fin.natAdd n ⟨r + B' + i.1, by omega⟩ := Fin.ext (by simp; omega)
      dsimp only [z₀]; rw [this, Fin.append_right]
    have hb : (fun i : Fin b => z₀ ⟨n + r + B' + M + i.1, by omega⟩) = (fun _ => false) := by
      funext i
      have : (⟨n + r + B' + M + i.1, by omega⟩ : Fin (n + (r + B' + M + b))) =
          Fin.natAdd n ⟨r + B' + M + i.1, by omega⟩ := Fin.ext (by simp; omega)
      dsimp only [z₀]; rw [this, Fin.append_right]
    simp [hx, hP, hM, hb]
    rfl
  · intro z _ hne
    suffices h0 : (if (fun i : Fin n => z ⟨i.1, by omega⟩) = x then (1 : ℂ) else 0) *
        (if (fun i : Fin (r + B') => z ⟨n + i.1, by omega⟩) = (fun _ => false) then 1 else 0) *
        (if (fun i : Fin M => z ⟨n + r + B' + i.1, by omega⟩) = (fun _ => false) then 1 else 0) *
        (if (fun i : Fin b => z ⟨n + r + B' + M + i.1, by omega⟩) = (fun _ => false) then 1 else 0) = 0 by
      rw [h0, star_zero, mul_zero]
    by_contra hnz
    apply hne
    funext i
    dsimp only [z₀]
    by_cases h1 : i.1 < n
    · have hEq : (fun j : Fin n => z ⟨j.1, by omega⟩) = x := by
        by_contra hc; apply hnz; simp [hc]
      have := congrFun hEq ⟨i.1, h1⟩
      have hi : i = Fin.castAdd (r + B' + M + b) ⟨i.1, h1⟩ := Fin.ext rfl
      rw [hi, Fin.append_left]
      exact this
    · have hi : i = Fin.natAdd n ⟨i.1 - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi, Fin.append_right]
      by_cases h2 : i.1 < n + (r + B')
      · have hEq : (fun j : Fin (r + B') => z ⟨n + j.1, by omega⟩) = (fun _ => false) := by
          by_contra hc; apply hnz; simp [hc]
        have := congrFun hEq ⟨i.1 - n, by omega⟩
        have hidx : (⟨n + (i.1 - n), by omega⟩ : Fin (n + (r + B' + M + b))) =
            Fin.natAdd n ⟨i.1 - n, by omega⟩ := Fin.ext (by simp)
        rwa [hidx] at this
      · by_cases h3 : i.1 < n + r + B' + M
        · have hEq : (fun j : Fin M => z ⟨n + r + B' + j.1, by omega⟩) = (fun _ => false) := by
            by_contra hc; apply hnz; simp [hc]
          have := congrFun hEq ⟨i.1 - (n + r + B'), by omega⟩
          have hidx : (⟨n + r + B' + (i.1 - (n + r + B')), by omega⟩ : Fin (n + (r + B' + M + b))) =
              Fin.natAdd n ⟨i.1 - n, by omega⟩ := Fin.ext (by simp; omega)
          rwa [hidx] at this
        · have hEq : (fun j : Fin b => z ⟨n + r + B' + M + j.1, by omega⟩) = (fun _ => false) := by
            by_contra hc; apply hnz; simp [hc]
          have := congrFun hEq ⟨i.1 - (n + r + B' + M), by omega⟩
          have hidx : (⟨n + r + B' + M + (i.1 - (n + r + B' + M)), by omega⟩ : Fin (n + (r + B' + M + b))) =
              Fin.natAdd n ⟨i.1 - n, by omega⟩ := Fin.ext (by simp; omega)
          rwa [hidx] at this
  · intro h; exact absurd (Finset.mem_univ z₀) h

noncomputable def projAnc {n r B' M b : ℕ}
    (v_P : EuclideanSpace ℂ (Qubits (r + B')))
    (ψ : EuclideanSpace ℂ (Qubits (n + (r + B' + M + b)))) :
    EuclideanSpace ℂ (Qubits n) :=
  WithLp.toLp 2 fun x =>
    @inner ℂ _ _ (tensorPrep (r := r) (B' := B') (ket x) v_P (plusM M) (zeroKet b)) ψ

lemma projAnc_sub_left {n r B' M b : ℕ}
    (u_P v_P : EuclideanSpace ℂ (Qubits (r + B')))
    (ψ : EuclideanSpace ℂ (Qubits (n + (r + B' + M + b)))) :
    projAnc u_P ψ - projAnc v_P ψ = projAnc (u_P - v_P) ψ := by
  ext x
  simp only [projAnc, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp, ← inner_sub_left]
  congr 1
  ext z
  simp [tensorPrep, sub_mul, mul_sub]

lemma projAnc_sub_right {n r B' M b : ℕ}
    (v_P : EuclideanSpace ℂ (Qubits (r + B')))
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Qubits (n + (r + B' + M + b)))) :
    projAnc v_P ψ₁ - projAnc v_P ψ₂ = projAnc v_P (ψ₁ - ψ₂) := by
  ext x
  simp only [projAnc, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp, ← inner_sub_right]

lemma norm_projAnc_le {n r B' M b : ℕ}
    (v_P : EuclideanSpace ℂ (Qubits (r + B')))
    (ψ : EuclideanSpace ℂ (Qubits (n + (r + B' + M + b)))) :
    ‖projAnc v_P ψ‖ ≤ ‖v_P‖ * ‖ψ‖ := by
  -- Use Cauchy-Schwarz on the ancilla register for each x : Qubits n
  have hsq : ‖projAnc v_P ψ‖ ^ 2 ≤ (‖v_P‖ * ‖ψ‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    let a := r + B' + M + b
    let e : Qubits (n + a) ≃ Qubits n × Qubits a :=
      { toFun := fun z => (fun i => z (Fin.castAdd a i), fun i => z (Fin.natAdd n i))
        invFun := fun p => Fin.append p.1 p.2
        left_inv := fun z => by
          funext i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
        right_inv := fun ⟨x, y⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right] }
    let w : EuclideanSpace ℂ (Qubits a) :=
      WithLp.toLp 2 fun y =>
        v_P (fun i => y ⟨i.1, by omega⟩) *
        plusM M (fun i => y ⟨r + B' + i.1, by omega⟩) *
        zeroKet b (fun i => y ⟨r + B' + M + i.1, by omega⟩)
    have hw_norm_sq : ‖w‖ ^ 2 = ‖v_P‖ ^ 2 := by
      let eA : Qubits a ≃ Qubits (r + B') × Qubits M × Qubits b :=
        { toFun := fun y => (fun i => y ⟨i.1, by omega⟩, fun i => y ⟨r + B' + i.1, by omega⟩,
            fun i => y ⟨r + B' + M + i.1, by omega⟩)
          invFun := fun p i =>
            if h1 : i.1 < r + B' then p.1 ⟨i.1, h1⟩
            else if h2 : i.1 < r + B' + M then p.2.1 ⟨i.1 - (r + B'), by omega⟩
            else p.2.2 ⟨i.1 - (r + B' + M), by omega⟩
          left_inv := fun y => by
            funext i; dsimp; split_ifs with h1 h2
            · rfl
            · congr 1; ext; dsimp; omega
            · congr 1; ext; dsimp; omega
          right_inv := fun ⟨p1, p2, p3⟩ => by
            ext i
            · simp [i.2]
            · have h1 : ¬ r + B' + i.1 < r + B' := by omega
              have h2 : r + B' + i.1 < r + B' + M := by omega
              simp [h1, h2]
            · have h1 : ¬ r + B' + M + i.1 < r + B' := by omega
              have h2 : ¬ r + B' + M + i.1 < r + B' + M := by omega
              simp [h1, h2] }
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eA.symm, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ p1 p2 p3,
          ‖w (eA.symm (p1, p2, p3))‖ ^ 2 = ‖v_P p1‖ ^ 2 * ‖plusM M p2‖ ^ 2 * ‖zeroKet b p3‖ ^ 2 := by
        intro p1 p2 p3
        have he1 : (fun i : Fin (r + B') => eA.symm (p1, p2, p3) ⟨i.1, by omega⟩) = p1 := by
          funext i; exact congrFun (congrArg Prod.fst (eA.apply_symm_apply (p1, p2, p3))) i
        have he2 : (fun i : Fin M => eA.symm (p1, p2, p3) ⟨r + B' + i.1, by omega⟩) = p2 := by
          funext i; exact congrFun (congrArg (fun q => q.2.1) (eA.apply_symm_apply (p1, p2, p3))) i
        have he3 : (fun i : Fin b => eA.symm (p1, p2, p3) ⟨r + B' + M + i.1, by omega⟩) = p3 := by
          funext i; exact congrFun (congrArg (fun q => q.2.2) (eA.apply_symm_apply (p1, p2, p3))) i
        simp only [w, WithLp.ofLp_toLp, he1, he2, he3, norm_mul, mul_pow]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
        norm_plusM, show ‖zeroKet b‖ = 1 by simp [zeroKet, ket]]
      ring
    have hcoord : ∀ x : Qubits n,
        ‖projAnc v_P ψ x‖ ^ 2 ≤ ‖v_P‖ ^ 2 * ∑ y : Qubits a, ‖ψ (Fin.append x y)‖ ^ 2 := by
      intro x
      let ψ_x : EuclideanSpace ℂ (Qubits a) := WithLp.toLp 2 fun y => ψ (Fin.append x y)
      have hinner_eq : projAnc v_P ψ x = @inner ℂ _ _ w ψ_x := by
        simp only [projAnc, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
          tensorPrep, ket, PiLp.single_apply, WithLp.ofLp_toLp, w, ψ_x]
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        have hzero : ∀ x' : Qubits n, x' ≠ x →
            ∑ y : Qubits a, ψ (e.symm (x', y)) *
              star ((if (fun i : Fin n => e.symm (x', y) ⟨i.1, by omega⟩) = x then (1 : ℂ) else 0) *
                v_P (fun i => e.symm (x', y) ⟨n + i.1, by omega⟩) *
                plusM M (fun i => e.symm (x', y) ⟨n + r + B' + i.1, by omega⟩) *
                zeroKet b (fun i => e.symm (x', y) ⟨n + r + B' + M + i.1, by omega⟩)) = 0 := by
          intro x' hx'
          apply Finset.sum_eq_zero; intro y _
          have hf : (fun i : Fin n => e.symm (x', y) ⟨i.1, by omega⟩) = x' := by
            funext i; exact Fin.append_left x' y i
          rw [hf, if_neg hx']; simp
        rw [Finset.sum_eq_single x (fun x' _ hx' => hzero x' hx') (fun h => absurd (Finset.mem_univ x) h)]
        apply Finset.sum_congr rfl; intro y _
        have hf : (fun i : Fin n => e.symm (x, y) ⟨i.1, by omega⟩) = x := by
          funext i; exact Fin.append_left x y i
        have hP : (fun i : Fin (r + B') => e.symm (x, y) ⟨n + i.1, by omega⟩) = (fun i => y ⟨i.1, by omega⟩) := by
          funext i
          have : (⟨n + i.1, by omega⟩ : Fin (n + a)) = Fin.natAdd n ⟨i.1, by omega⟩ := Fin.ext rfl
          change Fin.append x y ⟨n + i.1, by omega⟩ = _
          rw [this, Fin.append_right]
        have hM : (fun i : Fin M => e.symm (x, y) ⟨n + r + B' + i.1, by omega⟩) = (fun i => y ⟨r + B' + i.1, by omega⟩) := by
          funext i
          have : (⟨n + r + B' + i.1, by omega⟩ : Fin (n + a)) = Fin.natAdd n ⟨r + B' + i.1, by omega⟩ := Fin.ext (by simp; omega)
          change Fin.append x y ⟨n + r + B' + i.1, by omega⟩ = _
          rw [this, Fin.append_right]
        have hb : (fun i : Fin b => e.symm (x, y) ⟨n + r + B' + M + i.1, by omega⟩) = (fun i => y ⟨r + B' + M + i.1, by omega⟩) := by
          funext i
          have : (⟨n + r + B' + M + i.1, by omega⟩ : Fin (n + a)) = Fin.natAdd n ⟨r + B' + M + i.1, by omega⟩ := Fin.ext (by simp; omega)
          change Fin.append x y ⟨n + r + B' + M + i.1, by omega⟩ = _
          rw [this, Fin.append_right]
        rw [hf, if_pos rfl, one_mul, hP, hM, hb]
        rfl
      rw [hinner_eq]
      have hcs := @norm_inner_le_norm ℂ _ _ _ _ w ψ_x
      have hcs_sq : ‖@inner ℂ _ _ w ψ_x‖ ^ 2 ≤ (‖w‖ * ‖ψ_x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
      have hψx : ‖ψ_x‖ ^ 2 = ∑ y : Qubits a, ‖ψ (Fin.append x y)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [mul_pow, hw_norm_sq, hψx] at hcs_sq
      exact hcs_sq
    calc ∑ x : Qubits n, ‖projAnc v_P ψ x‖ ^ 2
        ≤ ∑ x : Qubits n, ‖v_P‖ ^ 2 * ∑ y : Qubits a, ‖ψ (Fin.append x y)‖ ^ 2 :=
          Finset.sum_le_sum (fun x _ => hcoord x)
      _ = ‖v_P‖ ^ 2 * ∑ x : Qubits n, ∑ y : Qubits a, ‖ψ (Fin.append x y)‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ‖v_P‖ ^ 2 * ‖ψ‖ ^ 2 := by
          congr 1
          rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
          rfl
  nlinarith [norm_nonneg (projAnc v_P ψ), mul_nonneg (norm_nonneg v_P) (norm_nonneg ψ)]

lemma norm_le_of_coord_le {n : ℕ} (v : EuclideanSpace ℂ (Qubits n)) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x : Qubits n, ‖v x‖ ≤ ε * (Real.sqrt 2)⁻¹ ^ n) :
    ‖v‖ ≤ ε := by
  have hsq : ‖v‖ ^ 2 ≤ ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ x : Qubits n, ‖v x‖ ^ 2 ≤ ε ^ 2 * ((1 : ℝ) / 2) ^ n := by
      intro x
      have := pow_le_pow_left₀ (norm_nonneg _) (h x) 2
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul] at this
      simpa [inv_pow] using this
    calc ∑ x : Qubits n, ‖v x‖ ^ 2
        ≤ ∑ _x : Qubits n, ε ^ 2 * ((1 : ℝ) / 2) ^ n := Finset.sum_le_sum (fun x _ => h1 x)
      _ = (2 ^ n : ℝ) * (ε ^ 2 * ((1 : ℝ) / 2) ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
      _ = ε ^ 2 * ((2 : ℝ) * ((1 : ℝ) / 2)) ^ n := by rw [mul_pow]; ring
      _ = ε ^ 2 := by norm_num
  nlinarith [norm_nonneg v]

open scoped Classical in
lemma act_embedOp_mul_factor {total k : ℕ} (w : Fin k ↪ Fin total)
    (M : Matrix (Qubits k) (Qubits k) ℂ)
    (v₁ : EuclideanSpace ℂ (Qubits k)) (f : Qubits total → ℂ)
    (hf : ∀ y z : Qubits total, (∀ a : Fin total, a ∉ Set.range w → y a = z a) → f y = f z) :
    act (embedOp M w) (WithLp.toLp 2 fun z => v₁ (z ∘ w) * f z) =
      WithLp.toLp 2 fun z => (act M v₁) (z ∘ w) * f z := by
  ext z
  simp only [act, embedOp, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_toLp]
  let lift : Qubits k → Qubits total := fun u a =>
    if ha : a ∈ Set.range w then u (Classical.choose ha) else z a
  have hlift_comp : ∀ u : Qubits k, lift u ∘ w = u := by
    intro u; funext i
    have hi : w i ∈ Set.range w := ⟨i, rfl⟩
    simp only [Function.comp_apply, lift, hi, ↓reduceDIte]
    exact congrArg u (w.injective (Classical.choose_spec hi))
  have hlift_off : ∀ u : Qubits k, ∀ a : Fin total, a ∉ Set.range w → z a = lift u a := by
    intro u a ha; dsimp [lift]; rw [dif_neg ha]
  have hlift_inj : Function.Injective lift := by
    intro u₁ u₂ hu
    have := congrArg (fun g => g ∘ w) hu
    simpa [hlift_comp] using this
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h), Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [if_pos (hlift_off u), hlift_comp u, hf (lift u) z (fun a ha => (hlift_off u a ha).symm)]
    ring
  · intro x _ hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
    by_cases hx1 : ∀ a : Fin total, a ∉ Set.range w → z a = x a
    · exfalso; apply hx (x ∘ w); funext a
      by_cases ha : a ∈ Set.range w
      · simp only [lift, ha, ↓reduceDIte, Function.comp_apply]; rw [Classical.choose_spec ha]
      · simp only [lift, ha, ↓reduceDIte]; exact hx1 a ha
    · rw [if_neg hx1, zero_mul]

end Theorem10Helper

open Theorem10Helper

set_option maxHeartbeats 1200000 in
/-- Theorem 10 (heralded approximate state preparation), p.11: reduction on
`lemma_11`, `lemma_12`, and `lemma_13`. -/
theorem solution :
    ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∃ (a : ℕ) (W : Circuit CliffordT (n + a)),
        (a : ℝ) ≤ C * n ∧ (W.size : ℝ) ≤ C * n ∧
        (0.01 : ℝ) ≤ ‖gammaC c n‖ ∧
        ‖projZero (act W.unitary (zeroKet (n + a))) - gammaC c n • gradExp n‖ ≤
          ((1 : ℝ) / 2) ^ (2 * n) := by
  obtain ⟨c₀_prep, h_prep⟩ := ConstOverheadCompile.Main.Supplement.lemma_12
  refine ⟨max c₀_prep 250, fun c hc => ?_⟩
  have hc_prep : c₀_prep ≤ c := le_trans (le_max_left _ _) hc
  have hc_250 : 250 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨C_prep, hPrep⟩ := h_prep c hc_prep
  -- Choose M = κ * n where κ = 4 * (⌈c⌉₊ + 1) + 60
  let κ_nat : ℕ := 4 * (⌈c⌉₊ + 1) + 60
  have hκ_ge_1 : (1 : ℝ) ≤ (κ_nat : ℝ) := by
    have : 1 ≤ κ_nat := by omega
    exact_mod_cast this
  obtain ⟨C_sel, hSel⟩ := ConstOverheadCompile.Main.Supplement.lemma_13 (κ_nat : ℝ) hκ_ge_1
  -- Overall linear constant C
  let C : ℝ := max 0 C_prep * 8 + (max 0 C_sel + 3) * (κ_nat : ℝ) + 12
  refine ⟨C, fun n hn => ?_⟩
  set K := taylorK c n with hK_def
  set r := kWidth K with hr_def
  let M : ℕ := κ_nat * n
  have hM_ge_1 : 1 ≤ M := by
    have : 1 ≤ κ_nat := by omega
    exact Nat.mul_le_mul this hn
  have hM_ge_60n : 60 * n ≤ M := by
    dsimp only [M, κ_nat]
    nlinarith
  have hK_le : K ≤ (⌈c⌉₊ + 1) * n := by
    have hlog_ge_1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num
    have hdiv_le : c * (n : ℝ) / Real.logb 2 ((n : ℝ) + 2) ≤ (⌈c⌉₊ : ℝ) * (n : ℝ) := by
      calc c * (n : ℝ) / Real.logb 2 ((n : ℝ) + 2)
          ≤ c * (n : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog_ge_1
        _ = c * (n : ℝ) := div_one _
        _ ≤ (⌈c⌉₊ : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg n)
    have hceil : K ≤ ⌈(⌈c⌉₊ : ℝ) * (n : ℝ)⌉₊ := Nat.ceil_mono hdiv_le
    have hceil_eq : ⌈(⌈c⌉₊ : ℝ) * (n : ℝ)⌉₊ = ⌈c⌉₊ * n := by
      rw [← Nat.cast_mul, Nat.ceil_natCast]
    rw [hceil_eq] at hceil
    nlinarith
  have h4K_le_M : 4 * K ≤ M := by
    dsimp only [M, κ_nat]; nlinarith
  have hn_le_κM : (n : ℝ) ≤ (κ_nat : ℝ) * (M : ℝ) := by
    have : n ≤ κ_nat * M := by
      calc n = 1 * n := (one_mul n).symm
        _ ≤ κ_nat * M := Nat.mul_le_mul (by omega) (by dsimp only [M, κ_nat]; nlinarith)
    exact_mod_cast this
  have hM_le_κn : (M : ℝ) ≤ (κ_nat : ℝ) * (n : ℝ) := by
    dsimp only [M]; push_cast; rfl
  -- Invoke `lemma_12` and `lemma_13`
  obtain ⟨B', U_prep, g, hB'_size, hU_prep_size, hg_norm, hPrep_err⟩ := hPrep n hn
  obtain ⟨b, U_sel, hU_sel_size, hb_size, hSel_act⟩ := hSel n M K hn hn_le_κM hM_le_κn h4K_le_M
  let a : ℕ := r + B' + M + b
  -- Wire embeddings into `Fin (n + a)`
  let embData : Fin n ↪ Fin (n + a) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let embPrep : Fin (r + B') ↪ Fin (n + a) :=
    ⟨fun i => ⟨n + i.1, by omega⟩, fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let embK : Fin r ↪ Fin (n + a) :=
    ⟨fun i => ⟨n + i.1, by omega⟩, fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let embM : Fin M ↪ Fin (n + a) :=
    ⟨fun i => ⟨n + r + B' + i.1, by omega⟩, fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let embSelFun : Fin (r + M + n + b) → Fin (n + a) := fun i =>
    if h1 : i.1 < r then ⟨n + i.1, by omega⟩
    else if h2 : i.1 < r + M then ⟨n + r + B' + (i.1 - r), by omega⟩
    else if h3 : i.1 < r + M + n then ⟨i.1 - (r + M), by omega⟩
    else ⟨n + r + B' + M + (i.1 - (r + M + n)), by omega⟩
  let embSel : Fin (r + M + n + b) ↪ Fin (n + a) :=
    ⟨embSelFun,
     fun i j h => by
      have hv := congrArg Fin.val h
      dsimp only [embSelFun] at hv
      have hi := i.2; have hj := j.2
      split_ifs at hv <;> simp only [Fin.val_mk] at hv <;> exact Fin.ext (by omega)⟩
  -- Build the LCU circuit W on `n + a` wires
  let W : Circuit CliffordT (n + a) :=
    embedCircuit embData (hadamardLayer n) ++
    embedCircuit embM (hadamardLayer M) ++
    embedCircuit embPrep U_prep ++
    embedCircuit embK (phaseNegICircuit r) ++
    embedCircuit embSel U_sel ++
    embedCircuit embM (hadamardLayer M) ++
    embedCircuit embPrep (adjointCircuit U_prep)
  refine ⟨a, W, ?_, ?_, norm_gammaC_ge c n, ?_⟩
  · -- Ancilla bound `a ≤ C * n`
    have h1 : ((r + B' : ℕ) : ℝ) ≤ max 0 C_prep * n :=
      le_trans hB'_size (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))
    have h2 : (b : ℝ) ≤ max 0 C_sel * (M : ℝ) :=
      le_trans hb_size (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg M))
    have hM_cast : (M : ℝ) = (κ_nat : ℝ) * (n : ℝ) := by dsimp only [M]; push_cast; rfl
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hCprep0 : (0 : ℝ) ≤ max 0 C_prep := le_max_left _ _
    have hCsel0 : (0 : ℝ) ≤ max 0 C_sel := le_max_left _ _
    dsimp only [a, C]
    push_cast at h1 ⊢
    rw [hM_cast] at h2 ⊢
    nlinarith
  · -- Gate count bound `W.size ≤ C * n`
    dsimp only [W]
    simp only [circuit_size_append, embedCircuit_size, hadamardLayer_size]
    have h1 : (U_prep.size : ℝ) ≤ max 0 C_prep * n :=
      le_trans hU_prep_size (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))
    have h2 : (U_sel.size : ℝ) ≤ max 0 C_sel * (M : ℝ) :=
      le_trans hU_sel_size (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg M))
    have h3 : ((adjointCircuit U_prep).size : ℝ) ≤ 7 * (U_prep.size : ℝ) := by
      exact_mod_cast adjointCircuit_size U_prep
    have h4 : ((phaseNegICircuit r).size : ℝ) ≤ 10 := by
      exact_mod_cast phaseNegICircuit_size r
    have hM_cast : (M : ℝ) = (κ_nat : ℝ) * (n : ℝ) := by dsimp only [M]; push_cast; rfl
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hCprep0 : (0 : ℝ) ≤ max 0 C_prep := le_max_left _ _
    have hCsel0 : (0 : ℝ) ≤ max 0 C_sel := le_max_left _ _
    dsimp only [C]
    push_cast
    rw [hM_cast] at h2 ⊢
    nlinarith
  · -- Main approximation bound `‖projZero (act W.unitary (zeroKet (n + a))) - gammaC c n • gradExp n‖ ≤ (1/2)^(2n)`
    -- Action of embedded operators on `tensorPrep` / `tensor5` via `act_embedOp_mul_factor`
    have hActData : ∀ (A : Matrix (Qubits n) (Qubits n) ℂ) v_n v_P v_M v_b,
        act (embedOp A embData) (tensorPrep (r := r) (B' := B') v_n v_P v_M v_b) =
          tensorPrep (r := r) (B' := B') (act A v_n) v_P v_M v_b := by
      intro A v_n v_P v_M v_b
      let f : Qubits (n + a) → ℂ := fun z =>
        v_P (fun i => z ⟨n + i.1, by omega⟩) * v_M (fun i => z ⟨n + r + B' + i.1, by omega⟩) *
        v_b (fun i => z ⟨n + r + B' + M + i.1, by omega⟩)
      have ht : ∀ u : EuclideanSpace ℂ (Qubits n),
          tensorPrep (r := r) (B' := B') u v_P v_M v_b = WithLp.toLp 2 fun z => u (z ∘ embData) * f z := by
        intro u; ext z
        have heq : (z ∘ embData) = (fun i : Fin n => z ⟨i.1, by omega⟩) := rfl
        simp only [tensorPrep, f, WithLp.ofLp_toLp, heq]; ring
      rw [ht, ht]
      refine act_embedOp_mul_factor embData A v_n f fun y z h => ?_
      dsimp only [f]
      have h1 : (fun i : Fin (r + B') => y ⟨n + i.1, by omega⟩) = (fun i => z ⟨n + i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : j.1 = n + i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      have h2 : (fun i : Fin M => y ⟨n + r + B' + i.1, by omega⟩) = (fun i => z ⟨n + r + B' + i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : j.1 = n + r + B' + i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      have h3 : (fun i : Fin b => y ⟨n + r + B' + M + i.1, by omega⟩) = (fun i => z ⟨n + r + B' + M + i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : j.1 = n + r + B' + M + i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      rw [h1, h2, h3]
    have hActPrep : ∀ (A : Matrix (Qubits (r + B')) (Qubits (r + B')) ℂ) v_n v_P v_M v_b,
        act (embedOp A embPrep) (tensorPrep (r := r) (B' := B') v_n v_P v_M v_b) =
          tensorPrep (r := r) (B' := B') v_n (act A v_P) v_M v_b := by
      intro A v_n v_P v_M v_b
      let f : Qubits (n + a) → ℂ := fun z =>
        v_n (fun i => z ⟨i.1, by omega⟩) * v_M (fun i => z ⟨n + r + B' + i.1, by omega⟩) *
        v_b (fun i => z ⟨n + r + B' + M + i.1, by omega⟩)
      have ht : ∀ u : EuclideanSpace ℂ (Qubits (r + B')),
          tensorPrep (r := r) (B' := B') v_n u v_M v_b = WithLp.toLp 2 fun z => u (z ∘ embPrep) * f z := by
        intro u; ext z
        have heq : (z ∘ embPrep) = (fun i : Fin (r + B') => z ⟨n + i.1, by omega⟩) := rfl
        simp only [tensorPrep, f, WithLp.ofLp_toLp, heq]; ring
      rw [ht, ht]
      refine act_embedOp_mul_factor embPrep A v_P f fun y z h => ?_
      dsimp only [f]
      have h1 : (fun i : Fin n => y ⟨i.1, by omega⟩) = (fun i => z ⟨i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : n + j.1 = i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      have h2 : (fun i : Fin M => y ⟨n + r + B' + i.1, by omega⟩) = (fun i => z ⟨n + r + B' + i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : n + j.1 = n + r + B' + i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      have h3 : (fun i : Fin b => y ⟨n + r + B' + M + i.1, by omega⟩) = (fun i => z ⟨n + r + B' + M + i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : n + j.1 = n + r + B' + M + i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      rw [h1, h2, h3]
    have hActM : ∀ (A : Matrix (Qubits M) (Qubits M) ℂ) v_n v_P v_M v_b,
        act (embedOp A embM) (tensorPrep (r := r) (B' := B') v_n v_P v_M v_b) =
          tensorPrep (r := r) (B' := B') v_n v_P (act A v_M) v_b := by
      intro A v_n v_P v_M v_b
      let f : Qubits (n + a) → ℂ := fun z =>
        v_n (fun i => z ⟨i.1, by omega⟩) * v_P (fun i => z ⟨n + i.1, by omega⟩) *
        v_b (fun i => z ⟨n + r + B' + M + i.1, by omega⟩)
      have ht : ∀ u : EuclideanSpace ℂ (Qubits M),
          tensorPrep (r := r) (B' := B') v_n v_P u v_b = WithLp.toLp 2 fun z => u (z ∘ embM) * f z := by
        intro u; ext z
        have heq : (z ∘ embM) = (fun i : Fin M => z ⟨n + r + B' + i.1, by omega⟩) := rfl
        simp only [tensorPrep, f, WithLp.ofLp_toLp, heq]; ring
      rw [ht, ht]
      refine act_embedOp_mul_factor embM A v_M f fun y z h => ?_
      dsimp only [f]
      have h1 : (fun i : Fin n => y ⟨i.1, by omega⟩) = (fun i => z ⟨i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : n + r + B' + j.1 = i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      have h2 : (fun i : Fin (r + B') => y ⟨n + i.1, by omega⟩) = (fun i => z ⟨n + i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : n + r + B' + j.1 = n + i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      have h3 : (fun i : Fin b => y ⟨n + r + B' + M + i.1, by omega⟩) = (fun i => z ⟨n + r + B' + M + i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : n + r + B' + j.1 = n + r + B' + M + i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      rw [h1, h2, h3]
    have hActK : ∀ (A : Matrix (Qubits r) (Qubits r) ℂ) v_n v_r v_B' v_M v_b,
        act (embedOp A embK) (tensor5 v_n v_r v_B' v_M v_b) =
          tensor5 v_n (act A v_r) v_B' v_M v_b := by
      intro A v_n v_r v_B' v_M v_b
      let f : Qubits (n + a) → ℂ := fun z =>
        v_n (fun i => z ⟨i.1, by omega⟩) * v_B' (fun i => z ⟨n + r + i.1, by omega⟩) *
        v_M (fun i => z ⟨n + r + B' + i.1, by omega⟩) * v_b (fun i => z ⟨n + r + B' + M + i.1, by omega⟩)
      have ht : ∀ u : EuclideanSpace ℂ (Qubits r),
          tensor5 v_n u v_B' v_M v_b = WithLp.toLp 2 fun z => u (z ∘ embK) * f z := by
        intro u; ext z
        have heq : (z ∘ embK) = (fun i : Fin r => z ⟨n + i.1, by omega⟩) := rfl
        simp only [tensor5, f, WithLp.ofLp_toLp, heq]; ring
      rw [ht, ht]
      refine act_embedOp_mul_factor embK A v_r f fun y z h => ?_
      dsimp only [f]
      have h1 : (fun i : Fin n => y ⟨i.1, by omega⟩) = (fun i => z ⟨i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : n + j.1 = i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      have h2 : (fun i : Fin B' => y ⟨n + r + i.1, by omega⟩) = (fun i => z ⟨n + r + i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : n + j.1 = n + r + i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      have h3 : (fun i : Fin M => y ⟨n + r + B' + i.1, by omega⟩) = (fun i => z ⟨n + r + B' + i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : n + j.1 = n + r + B' + i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      have h4 : (fun i : Fin b => y ⟨n + r + B' + M + i.1, by omega⟩) = (fun i => z ⟨n + r + B' + M + i.1, by omega⟩) :=
        funext fun i => h _ (by rintro ⟨j, hj⟩; have hv : n + j.1 = n + r + B' + M + i.1 := congrArg Fin.val hj; have := i.2; have := j.2; omega)
      rw [h1, h2, h3, h4]
    have hActSel : ∀ (k : ℕ) (hk : k ≤ K) (ℓ : Fin k → ℕ+) (hℓ : tupleLen ℓ ≤ M)
        (ϕ : EuclideanSpace ℂ (Qubits n)) (v_B' : EuclideanSpace ℂ (Qubits B')),
        act (embedOp U_sel.unitary embSel)
          (tensor5 ϕ (ket (natToBits r k)) v_B' (tuplePlusVec M ℓ) (zeroKet b)) =
        tensor5 (act (selProd n ℓ) ϕ) (ket (natToBits r k)) v_B' (tuplePlusVec M ℓ) (zeroKet b) := by
      intro k hk ℓ hℓ ϕ v_B'
      let f : Qubits (n + a) → ℂ := fun z => v_B' (fun i => z ⟨n + r + i.1, by omega⟩)
      have ht : ∀ (ψ : EuclideanSpace ℂ (Qubits n)),
          tensor5 ψ (ket (natToBits r k)) v_B' (tuplePlusVec M ℓ) (zeroKet b) =
          WithLp.toLp 2 fun z => selectState r M n b k ℓ ψ (z ∘ embSel) * f z := by
        intro ψ; ext z
        simp only [tensor5, f, selectState, ket, zeroKet, PiLp.single_apply, WithLp.ofLp_toLp, Function.comp_apply]
        have h1 : (fun i : Fin r => z (embSel (Fin.castAdd b (Fin.castAdd n (Fin.castAdd M i))))) =
            (fun i : Fin r => z ⟨n + i.1, by omega⟩) := by
          funext i; apply congrArg z; apply Fin.ext
          change (embSelFun (Fin.castAdd b (Fin.castAdd n (Fin.castAdd M i)))).val = n + i.1
          dsimp only [embSelFun]; simp only [Fin.val_castAdd]
          have hi := i.2; split_ifs <;> simp only [Fin.val_mk] <;> omega
        have h2 : (fun i : Fin M => z (embSel (Fin.castAdd b (Fin.castAdd n (Fin.natAdd r i))))) =
            (fun i : Fin M => z ⟨n + r + B' + i.1, by omega⟩) := by
          funext i; apply congrArg z; apply Fin.ext
          change (embSelFun (Fin.castAdd b (Fin.castAdd n (Fin.natAdd r i)))).val = n + r + B' + i.1
          dsimp only [embSelFun]; simp only [Fin.val_castAdd, Fin.val_natAdd]
          have hi := i.2; split_ifs <;> simp only [Fin.val_mk] <;> omega
        have h3 : (fun i : Fin n => z (embSel (Fin.castAdd b (Fin.natAdd (r + M) i)))) =
            (fun i : Fin n => z ⟨i.1, by omega⟩) := by
          funext i; apply congrArg z; apply Fin.ext
          change (embSelFun (Fin.castAdd b (Fin.natAdd (r + M) i))).val = i.1
          dsimp only [embSelFun]; simp only [Fin.val_castAdd, Fin.val_natAdd]
          have hi := i.2; split_ifs <;> simp only [Fin.val_mk] <;> omega
        have h4 : ∀ i : Fin b, z (embSel (Fin.natAdd (r + M + n) i)) =
            z ⟨n + r + B' + M + i.1, by omega⟩ := by
          intro i; apply congrArg z; apply Fin.ext
          change (embSelFun (Fin.natAdd (r + M + n) i)).val = n + r + B' + M + i.1
          dsimp only [embSelFun]; simp only [Fin.val_natAdd]
          have hi := i.2; split_ifs <;> simp only [Fin.val_mk] <;> omega
        simp only [h1, h2, h3, h4]
        by_cases hkr : (fun i : Fin r => z ⟨n + i.1, by omega⟩) = natToBits r k
        · by_cases hbz : (fun i : Fin b => z ⟨n + r + B' + M + i.1, by omega⟩) = (fun _ : Fin b => false)
          · have hbz' : ∀ i : Fin b, z ⟨n + r + B' + M + i.1, by omega⟩ = false := fun i => congrFun hbz i
            simp [hkr, hbz, hbz']; ring
          · have hbz' : ¬ ∀ i : Fin b, z ⟨n + r + B' + M + i.1, by omega⟩ = false := fun h => hbz (funext h)
            simp [hkr, hbz, hbz']
        · simp [hkr]
      rw [ht ϕ, ht (act (selProd n ℓ) ϕ)]
      rw [act_embedOp_mul_factor embSel U_sel.unitary (selectState r M n b k ℓ ϕ) f fun y z h => ?_]
      · rw [hSel_act k hk ℓ hℓ ϕ]
      · dsimp only [f]
        apply congrArg v_B'
        funext i
        exact h _ (by
          rintro ⟨j, hj⟩
          have hv : (embSelFun j).val = n + r + i.1 := congrArg Fin.val hj
          dsimp only [embSelFun] at hv
          have hi := i.2; have hj2 := j.2
          split_ifs at hv <;> simp only [Fin.val_mk] at hv <;> omega)
    -- Now assemble the 6-step triangle inequality!
    let P_real : EuclideanSpace ℂ (Qubits (r + B')) := act U_prep.unitary (zeroKet (r + B'))
    let P_ideal : EuclideanSpace ℂ (Qubits (r + B')) :=
      ∑ k : Fin (K + 1), ((Real.sqrt (alphaK K k) : ℝ) : ℂ) • kTensor r k (g k)
    let U_mid : Matrix (Qubits (n + a)) (Qubits (n + a)) ℂ :=
      embedOp U_sel.unitary embSel * embedOp (phaseNegICircuit r).unitary embK
    have hU_mid_unitary : U_mid ∈ Matrix.unitaryGroup (Qubits (n + a)) ℂ :=
      Submonoid.mul_mem _
        (embedOp_mem_unitaryGroup (cliffordT_circuit_unitary U_sel) embSel)
        (embedOp_mem_unitaryGroup (cliffordT_circuit_unitary (phaseNegICircuit r)) embK)
    have hP_real_norm : ‖P_real‖ = 1 := by
      rw [QAlgorithms.act_norm_of_mem_unitaryGroup (cliffordT_circuit_unitary U_prep)]
      simp [zeroKet, ket]
    have hsum_alpha : ∑ k : Fin (K + 1), alphaK K k = 1 := by
      unfold alphaK
      rw [Fin.sum_univ_eq_sum_range (fun k => Real.pi ^ k / (lambdaK K * (k.factorial : ℝ))) (K + 1)]
      have hdiv : ∀ k : ℕ, Real.pi ^ k / (lambdaK K * (k.factorial : ℝ)) =
          (Real.pi ^ k / (k.factorial : ℝ)) / lambdaK K := fun k => by ring
      simp_rw [hdiv, ← Finset.sum_div]
      exact div_self (ne_of_gt (lambdaK_pos K))
    have halpha_nonneg : ∀ k : Fin (K + 1), 0 ≤ alphaK K k := by
      intro k; unfold alphaK; have := lambdaK_pos K; positivity
    have hk_lt_2r : ∀ k : Fin (K + 1), (k : ℕ) < 2 ^ r := by
      intro k
      have h1 : K + 1 ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) (K + 1)
      omega
    have hnatToBits_inj : ∀ k₁ k₂ : Fin (K + 1), natToBits r k₁ = natToBits r k₂ → k₁ = k₂ := by
      intro k₁ k₂ h
      have heq := congrArg (bitsEquivFin r) h
      simp only [natToBits, Equiv.apply_symm_apply] at heq
      have hmod : (k₁ : ℕ) % 2 ^ r = (k₂ : ℕ) % 2 ^ r := congrArg Fin.val heq
      rw [Nat.mod_eq_of_lt (hk_lt_2r k₁), Nat.mod_eq_of_lt (hk_lt_2r k₂)] at hmod
      exact Fin.ext hmod
    have hP_ideal_norm : ‖P_ideal‖ = 1 := by
      have hsq : ‖P_ideal‖ ^ 2 = 1 := by
        have hinner : @inner ℂ _ _ P_ideal P_ideal = 1 := by
          simp only [P_ideal, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
          have horth : ∀ k₁ k₂ : Fin (K + 1),
              @inner ℂ _ _ (kTensor r k₁ (g k₁)) (kTensor r k₂ (g k₂)) = if k₁ = k₂ then 1 else 0 := by
            intro k₁ k₂
            let ePB : Qubits (r + B') ≃ Qubits r × Qubits B' :=
              { toFun := fun z => (fun i => z (Fin.castAdd B' i), fun i => z (Fin.natAdd r i))
                invFun := fun p => Fin.append p.1 p.2
                left_inv := fun z => by
                  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
                right_inv := fun ⟨x, y⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right] }
            have hkt : ∀ k : Fin (K + 1), kTensor r k (g k) = tensorWith ePB (ket (natToBits r k)) (g k) := by
              intro k; ext z; simp only [kTensor, tensorWith, ePB, ket, PiLp.single_apply, WithLp.ofLp_toLp]
              by_cases h : (fun i : Fin r => z (Fin.castAdd B' i)) = natToBits r k
              · simp [h]
              · simp [h]
            rw [hkt k₁, hkt k₂, inner_tensorWith]
            by_cases h : k₁ = k₂
            · subst h; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hg_norm]
              simp [ket]
            · rw [if_neg h]
              have hne : natToBits r k₁ ≠ natToBits r k₂ := fun heq => h (hnatToBits_inj k₁ k₂ heq)
              have hk0 : @inner ℂ _ _ (ket (natToBits r k₁)) (ket (natToBits r k₂)) = 0 := by
                simp [ket, EuclideanSpace.inner_single_left, hne]
              rw [hk0, zero_mul]
          simp_rw [horth]
          trans (∑ k : Fin (K + 1), ((alphaK K k : ℝ) : ℂ))
          · apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_eq_single k]
            · simp only [↓reduceIte, mul_one, Complex.conj_ofReal]
              norm_cast; exact Real.mul_self_sqrt (halpha_nonneg k)
            · intro j _ hjk; simp [hjk]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          · rw [← Complex.ofReal_sum, hsum_alpha, Complex.ofReal_one]
        rw [inner_self_eq_norm_sq_to_K] at hinner
        exact Complex.ofReal_inj.mp (by simpa using hinner)
      nlinarith [norm_nonneg P_ideal]
    -- Show `projZero (act W.unitary (zeroKet (n + a))) = projAnc P_real (act U_mid (tensorPrep (plusM n) P_real (plusM M) (zeroKet b)))`
    have hW_proj : projZero (act W.unitary (zeroKet (n + a))) =
        projAnc P_real (act U_mid (tensorPrep (r := r) (B' := B') (plusM n) P_real (plusM M) (zeroKet b))) := by
      have hzero : zeroKet (n + a) = tensorPrep (r := r) (B' := B') (zeroKet n) (zeroKet (r + B')) (zeroKet M) (zeroKet b) := by
        ext z; simp only [zeroKet, ket, tensorPrep, PiLp.single_apply, WithLp.ofLp_toLp]
        by_cases hz : z = (fun _ => false)
        · subst hz; simp
        · rw [if_neg hz]
          by_contra hnz
          apply hz; funext i
          by_cases h1 : i.1 < n
          · have hEq : (fun j : Fin n => z ⟨j.1, by omega⟩) = (fun _ => false) := by
              by_contra hc; apply hnz; simp [hc]
            exact congrFun hEq ⟨i.1, h1⟩
          · by_cases h2 : i.1 < n + (r + B')
            · have hEq : (fun j : Fin (r + B') => z ⟨n + j.1, by omega⟩) = (fun _ => false) := by
                by_contra hc; apply hnz; simp [hc]
              have := congrFun hEq ⟨i.1 - n, by omega⟩
              have hidx : (⟨n + (i.1 - n), by omega⟩ : Fin (n + a)) = i := Fin.ext (by simp; omega)
              rwa [hidx] at this
            · by_cases h3 : i.1 < n + r + B' + M
              · have hEq : (fun j : Fin M => z ⟨n + r + B' + j.1, by omega⟩) = (fun _ => false) := by
                  by_contra hc; apply hnz; simp [hc]
                have := congrFun hEq ⟨i.1 - (n + r + B'), by omega⟩
                have hidx : (⟨n + r + B' + (i.1 - (n + r + B')), by omega⟩ : Fin (n + a)) = i := Fin.ext (by simp; omega)
                rwa [hidx] at this
              · have hEq : (fun j : Fin b => z ⟨n + r + B' + M + j.1, by omega⟩) = (fun _ => false) := by
                  by_contra hc; apply hnz; simp [hc]
                have := congrFun hEq ⟨i.1 - (n + r + B' + M), by omega⟩
                have hidx : (⟨n + r + B' + M + (i.1 - (n + r + B' + M)), by omega⟩ : Fin (n + a)) = i := Fin.ext (by simp; omega)
                rwa [hidx] at this
      ext x
      rw [projZero_eq_inner_tensorPrep]
      dsimp only [W, projAnc]
      simp only [WithLp.ofLp_toLp, circuit_unitary_append, embedCircuit_unitary, adjointCircuit_unitary,
        act_mul, hzero]
      rw [hActData, act_hadamardLayer_zeroKet, hActM, act_hadamardLayer_zeroKet, hActPrep]
      rw [← star_star (embedOp (star U_prep.unitary) embPrep), ← inner_act_left,
        embedOp_star, star_star, hActPrep]
      rw [← star_star (embedOp (hadamardLayer M).unitary embM), ← inner_act_left,
        embedOp_star, hActM, act_star_hadamardLayer_zeroKet]
      rw [← act_mul]
    -- Step A: `P_real` → `P_ideal` on bra side
    let Ψ_real := tensorPrep (r := r) (B' := B') (plusM n) P_real (plusM M) (zeroKet b)
    let Ψ_plus := tensorPrep (r := r) (B' := B') (plusM n) P_ideal (plusM M) (zeroKet b)
    let Ψ_phi : EuclideanSpace ℂ (Qubits (n + a)) :=
      ∑ k : Fin (K + 1), ((Real.sqrt (alphaK K k) : ℝ) : ℂ) •
        tensor5 (plusM n) (ket (natToBits r k)) (g k) (phiState k M) (zeroKet b)
    have hnorm_tensorPrep : ∀ (v_n : EuclideanSpace ℂ (Qubits n)) (v_P : EuclideanSpace ℂ (Qubits (r + B')))
        (v_M : EuclideanSpace ℂ (Qubits M)) (v_b : EuclideanSpace ℂ (Qubits b)),
        ‖tensorPrep (r := r) (B' := B') v_n v_P v_M v_b‖ = ‖v_n‖ * ‖v_P‖ * ‖v_M‖ * ‖v_b‖ := by
      intro v_n v_P v_M v_b
      let e4 : Qubits (n + a) ≃ Qubits n × Qubits (r + B') × Qubits M × Qubits b :=
        { toFun := fun z => (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨n + i.1, by omega⟩,
            fun i => z ⟨n + r + B' + i.1, by omega⟩, fun i => z ⟨n + r + B' + M + i.1, by omega⟩)
          invFun := fun p i =>
            if h1 : i.1 < n then p.1 ⟨i.1, h1⟩
            else if h2 : i.1 < n + (r + B') then p.2.1 ⟨i.1 - n, by omega⟩
            else if h3 : i.1 < n + r + B' + M then p.2.2.1 ⟨i.1 - (n + r + B'), by omega⟩
            else p.2.2.2 ⟨i.1 - (n + r + B' + M), by omega⟩
          left_inv := fun z => by
            funext i; dsimp; split_ifs with h1 h2 h3
            · rfl
            · congr 1; ext; dsimp; omega
            · congr 1; ext; dsimp; omega
            · congr 1; ext; dsimp; omega
          right_inv := fun ⟨p1, p2, p3, p4⟩ => by
            ext i
            · simp [i.2]
            · dsimp; have hi := i.2; split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)
            · dsimp; have hi := i.2; split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)
            · dsimp; have hi := i.2; split_ifs <;> first | omega | (congr 1; ext; dsimp; omega) }
      have hsq : ‖tensorPrep (r := r) (B' := B') v_n v_P v_M v_b‖ ^ 2 = (‖v_n‖ * ‖v_P‖ * ‖v_M‖ * ‖v_b‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e4.symm, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hterm : ∀ p1 p2 p3 p4,
            ‖tensorPrep (r := r) (B' := B') v_n v_P v_M v_b (e4.symm (p1, p2, p3, p4))‖ ^ 2 =
              ‖v_n p1‖ ^ 2 * ‖v_P p2‖ ^ 2 * ‖v_M p3‖ ^ 2 * ‖v_b p4‖ ^ 2 := by
          intro p1 p2 p3 p4
          have h1 : (fun i : Fin n => e4.symm (p1, p2, p3, p4) ⟨i.1, by omega⟩) = p1 := by
            funext i; exact congrFun (congrArg Prod.fst (e4.apply_symm_apply (p1, p2, p3, p4))) i
          have h2 : (fun i : Fin (r + B') => e4.symm (p1, p2, p3, p4) ⟨n + i.1, by omega⟩) = p2 := by
            funext i; exact congrFun (congrArg (fun q => q.2.1) (e4.apply_symm_apply (p1, p2, p3, p4))) i
          have h3 : (fun i : Fin M => e4.symm (p1, p2, p3, p4) ⟨n + r + B' + i.1, by omega⟩) = p3 := by
            funext i; exact congrFun (congrArg (fun q => q.2.2.1) (e4.apply_symm_apply (p1, p2, p3, p4))) i
          have h4 : (fun i : Fin b => e4.symm (p1, p2, p3, p4) ⟨n + r + B' + M + i.1, by omega⟩) = p4 := by
            funext i; exact congrFun (congrArg (fun q => q.2.2.2) (e4.apply_symm_apply (p1, p2, p3, p4))) i
          simp only [tensorPrep, WithLp.ofLp_toLp, h1, h2, h3, h4, norm_mul, mul_pow]
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
        ring
      have hnn : 0 ≤ ‖v_n‖ * ‖v_P‖ * ‖v_M‖ * ‖v_b‖ := by positivity
      nlinarith [norm_nonneg (tensorPrep (r := r) (B' := B') v_n v_P v_M v_b), hnn]
    have hErrA : ‖projAnc P_real (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_real)‖ ≤ ((1 : ℝ) / 2) ^ (4 * n) := by
      rw [projAnc_sub_left]
      calc ‖projAnc (P_real - P_ideal) (act U_mid Ψ_real)‖
          ≤ ‖P_real - P_ideal‖ * ‖act U_mid Ψ_real‖ := norm_projAnc_le _ _
        _ = ‖P_real - P_ideal‖ * 1 := by
            rw [QAlgorithms.act_norm_of_mem_unitaryGroup hU_mid_unitary, hnorm_tensorPrep,
              norm_plusM, hP_real_norm, norm_plusM, show ‖zeroKet b‖ = 1 by simp [zeroKet, ket]]; ring
        _ ≤ ((1 : ℝ) / 2) ^ (4 * n) := by rw [mul_one]; exact hPrep_err
    have hErrB : ‖projAnc P_ideal (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_plus)‖ ≤ ((1 : ℝ) / 2) ^ (4 * n) := by
      rw [projAnc_sub_right, ← act_vsub]
      have hsub : Ψ_real - Ψ_plus = tensorPrep (r := r) (B' := B') (plusM n) (P_real - P_ideal) (plusM M) (zeroKet b) := by
        ext z; simp [Ψ_real, Ψ_plus, tensorPrep]; ring
      calc ‖projAnc P_ideal (act U_mid (Ψ_real - Ψ_plus))‖
          ≤ ‖P_ideal‖ * ‖act U_mid (Ψ_real - Ψ_plus)‖ := norm_projAnc_le _ _
        _ = 1 * ‖P_real - P_ideal‖ := by
            rw [hP_ideal_norm, QAlgorithms.act_norm_of_mem_unitaryGroup hU_mid_unitary, hsub, hnorm_tensorPrep,
              norm_plusM, norm_plusM, show ‖zeroKet b‖ = 1 by simp [zeroKet, ket]]; ring
        _ ≤ ((1 : ℝ) / 2) ^ (4 * n) := by rw [one_mul]; exact hPrep_err
    -- Step C: `Ψ_plus` → `Ψ_phi`
    have h2M_le : (2 : ℝ) ^ (-(M : ℝ) / 12) ≤ ((1 : ℝ) / 2) ^ (5 * n) := by
      rw [show ((1 : ℝ) / 2) ^ (5 * n) = (2 : ℝ) ^ (-((5 * n : ℕ) : ℝ)) by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (60 * n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_60n
      push_cast; linarith
    have hErrC : ‖projAnc P_ideal (act U_mid Ψ_plus) - projAnc P_ideal (act U_mid Ψ_phi)‖ ≤ ((1 : ℝ) / 2) ^ (5 * n) := by
      rw [projAnc_sub_right, ← act_vsub]
      have hsub : Ψ_plus - Ψ_phi = ∑ k : Fin (K + 1), ((Real.sqrt (alphaK K k) : ℝ) : ℂ) •
          tensor5 (plusM n) (ket (natToBits r k)) (g k) (plusM M - phiState k M) (zeroKet b) := by
        have hΨp : Ψ_plus = ∑ k : Fin (K + 1), ((Real.sqrt (alphaK K k) : ℝ) : ℂ) •
            tensor5 (plusM n) (ket (natToBits r k)) (g k) (plusM M) (zeroKet b) := by
          ext z
          simp only [Ψ_plus, P_ideal, tensorPrep, tensor5, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          have := congrArg (fun v => v z) (tensorPrep_kTensor (r := r) (B' := B') k (plusM n) (g k) (plusM M) (zeroKet b))
          simp only [tensorPrep, tensor5, WithLp.ofLp_toLp] at this
          linear_combination ((Real.sqrt (alphaK K k) : ℝ) : ℂ) * this
        rw [hΨp, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _
        rw [← smul_sub]
        congr 1; ext z; simp [tensor5]; ring
      have hnorm_sub : ‖Ψ_plus - Ψ_phi‖ ≤ (2 : ℝ) ^ (-(M : ℝ) / 12) := by
        have hsq : ‖Ψ_plus - Ψ_phi‖ ^ 2 ≤ ((2 : ℝ) ^ (-(M : ℝ) / 12)) ^ 2 := by
          have hinner : @inner ℂ _ _ (Ψ_plus - Ψ_phi) (Ψ_plus - Ψ_phi) =
              ((∑ k : Fin (K + 1), alphaK K k * ‖plusM M - phiState k M‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsub, inner_sum]
            simp only [sum_inner, inner_smul_left, inner_smul_right]
            have horth5 : ∀ k₁ k₂ : Fin (K + 1),
                @inner ℂ _ _ (tensor5 (plusM n) (ket (natToBits r k₁)) (g k₁) (plusM M - phiState k₁ M) (zeroKet b))
                  (tensor5 (plusM n) (ket (natToBits r k₂)) (g k₂) (plusM M - phiState k₂ M) (zeroKet b)) =
                if k₁ = k₂ then ((‖plusM M - phiState k₁ M‖ ^ 2 : ℝ) : ℂ) else 0 := by
              intro k₁ k₂
              rw [← tensorPrep_kTensor, ← tensorPrep_kTensor]
              by_cases h : k₁ = k₂
              · subst h; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hnorm_tensorPrep]
                have hkt : ‖kTensor r k₁ (g k₁)‖ = 1 := by
                  have h1 : ‖kTensor r k₁ (g k₁)‖ ^ 2 = 1 := by
                    let ePB : Qubits (r + B') ≃ Qubits r × Qubits B' :=
                      { toFun := fun z => (fun i => z (Fin.castAdd B' i), fun i => z (Fin.natAdd r i))
                        invFun := fun p => Fin.append p.1 p.2
                        left_inv := fun z => by
                          funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
                        right_inv := fun ⟨x, y⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right] }
                    have heq : kTensor r k₁ (g k₁) = tensorWith ePB (ket (natToBits r k₁)) (g k₁) := by
                      ext z; simp only [kTensor, tensorWith, ePB, ket, PiLp.single_apply, WithLp.ofLp_toLp]
                      by_cases h : (fun i : Fin r => z (Fin.castAdd B' i)) = natToBits r k₁
                      · simp [h]
                      · simp [h]
                    rw [heq, norm_tensorWith, hg_norm]; simp [ket]
                  nlinarith [norm_nonneg (kTensor r k₁ (g k₁))]
                rw [norm_plusM, hkt, show ‖zeroKet b‖ = 1 by simp [zeroKet, ket]]
                simp
              · rw [if_neg h]
                have hne : natToBits r k₁ ≠ natToBits r k₂ := fun heq => h (hnatToBits_inj k₁ k₂ heq)
                simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
                  tensorPrep, kTensor, WithLp.ofLp_toLp]
                apply Finset.sum_eq_zero; intro z _
                by_cases hz : (fun i : Fin r => z ⟨n + (Fin.castAdd B' i).1, by omega⟩) = natToBits r k₁
                · have hz2 : (fun i : Fin r => z ⟨n + (Fin.castAdd B' i).1, by omega⟩) ≠ natToBits r k₂ := by
                    rw [hz]; exact hne
                  rw [if_neg hz2]; simp
                · rw [if_neg hz]; simp
            simp_rw [horth5]
            push_cast
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_eq_single k]
            · simp only [↓reduceIte, Complex.conj_ofReal]
              norm_cast; rw [← mul_assoc, Real.mul_self_sqrt (halpha_nonneg k)]
            · intro j _ hjk; simp [hjk]
            · intro hk; exact absurd (Finset.mem_univ k) hk
          rw [inner_self_eq_norm_sq_to_K] at hinner
          have hre : ‖Ψ_plus - Ψ_phi‖ ^ 2 = ∑ k : Fin (K + 1), alphaK K k * ‖plusM M - phiState k M‖ ^ 2 :=
            Complex.ofReal_inj.mp (by simpa using hinner)
          rw [hre]
          calc ∑ k : Fin (K + 1), alphaK K k * ‖plusM M - phiState k M‖ ^ 2
              ≤ ∑ k : Fin (K + 1), alphaK K k * ((2 : ℝ) ^ (-(M : ℝ) / 12)) ^ 2 := by
                apply Finset.sum_le_sum; intro k _
                apply mul_le_mul_of_nonneg_left _ (halpha_nonneg k)
                exact pow_le_pow_left₀ (norm_nonneg _)
                  (ConstOverheadCompile.Main.Supplement.lemma_11 M k hM_ge_1 (by omega)) 2
            _ = (∑ k : Fin (K + 1), alphaK K k) * ((2 : ℝ) ^ (-(M : ℝ) / 12)) ^ 2 := by rw [← Finset.sum_mul]
            _ = ((2 : ℝ) ^ (-(M : ℝ) / 12)) ^ 2 := by rw [hsum_alpha, one_mul]
        nlinarith [norm_nonneg (Ψ_plus - Ψ_phi), Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(M : ℝ) / 12)]
      calc ‖projAnc P_ideal (act U_mid (Ψ_plus - Ψ_phi))‖
          ≤ ‖P_ideal‖ * ‖act U_mid (Ψ_plus - Ψ_phi)‖ := norm_projAnc_le _ _
        _ = ‖Ψ_plus - Ψ_phi‖ := by rw [hP_ideal_norm, one_mul, QAlgorithms.act_norm_of_mem_unitaryGroup hU_mid_unitary]
        _ ≤ ((1 : ℝ) / 2) ^ (5 * n) := le_trans hnorm_sub h2M_le
    -- Step D: Exact evaluation of `projAnc P_ideal (act U_mid Ψ_phi)`
    let v_trunc : EuclideanSpace ℂ (Qubits n) :=
      WithLp.toLp 2 fun x =>
        (∑ k : Fin (K + 1), ((alphaK K k : ℝ) : ℂ) * (-Complex.I) ^ (k : ℕ) * ((truncSelEig n M k x : ℝ) : ℂ)) *
          ((((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ)
    have hEvalD : projAnc P_ideal (act U_mid Ψ_phi) = v_trunc := by
      -- First compute `act U_mid Ψ_phi` on each basis string `x`
      have hplus_eq : plusM n = ∑ x : Qubits n, ((((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ) • ket x := by
        ext y; simp [plusM, ket, Pi.single_apply]
      have hU_mid_k : ∀ (k : Fin (K + 1)) (x : Qubits n),
          @inner ℂ _ _ (tensor5 (ket x) (ket (natToBits r k)) (g k) (plusM M) (zeroKet b))
            (act U_mid (tensor5 (ket x) (ket (natToBits r k)) (g k) (phiState k M) (zeroKet b))) =
          (-Complex.I) ^ (k : ℕ) * ((truncSelEig n M k x : ℝ) : ℂ) := by
        intro k x
        dsimp only [U_mid]
        rw [act_mul, hActK, act_phaseNegICircuit_ket k (hk_lt_2r k)]
        rw [show tensor5 (ket x) ((-Complex.I) ^ (k : ℕ) • ket (natToBits r k)) (g k) (phiState k M) (zeroKet b) =
            (-Complex.I) ^ (k : ℕ) • tensor5 (ket x) (ket (natToBits r k)) (g k) (phiState k M) (zeroKet b) by
            ext z; simp [tensor5]; ring]
        rw [act_vsmul, inner_smul_right]
        congr 1
        unfold phiState truncSelEig
        by_cases hk0 : (k : ℕ) = 0
        · simp only [hk0, ↓reduceIte, Complex.ofReal_one]
          have htpl : plusM M = tuplePlusVec M (Fin.elim0 : Fin 0 → ℕ+) := by
            ext z; simp [plusM, tuplePlusVec, tupleLen]
          rw [htpl, hActSel 0 (Nat.zero_le K) Fin.elim0 (by simp [tupleLen]), act_selProd_ket]
          simp only [Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_smul]
          rw [← htpl, inner_self_eq_norm_sq_to_K, ← tensorPrep_kTensor, hnorm_tensorPrep]
          have hkt : ‖kTensor r 0 (g k)‖ = 1 := by
            have h1 : ‖kTensor r 0 (g k)‖ ^ 2 = 1 := by
              let ePB : Qubits (r + B') ≃ Qubits r × Qubits B' :=
                { toFun := fun z => (fun i => z (Fin.castAdd B' i), fun i => z (Fin.natAdd r i))
                  invFun := fun p => Fin.append p.1 p.2
                  left_inv := fun z => by
                    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
                  right_inv := fun ⟨x, y⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right] }
              have heq : kTensor r 0 (g k) = tensorWith ePB (ket (natToBits r 0)) (g k) := by
                ext z; simp only [kTensor, tensorWith, ePB, ket, Pi.single_apply, WithLp.ofLp_toLp]
                by_cases h : (fun i : Fin r => z (Fin.castAdd B' i)) = natToBits r 0
                · simp [h]
                · have h' : ¬ natToBits r 0 = (fun i : Fin r => z (Fin.castAdd B' i)) := fun e => h e.symm
                  simp [h, h']
              rw [heq, norm_tensorWith, hg_norm]; simp [ket]
            nlinarith [norm_nonneg (kTensor r 0 (g k))]
          rw [hkt, norm_plusM, show ‖ket x‖ = 1 by simp [ket], show ‖zeroKet b‖ = 1 by simp [zeroKet, ket]]
          simp
        · simp only [hk0, ↓reduceIte]
          have hlin : tensor5 (ket x) (ket (natToBits r k)) (g k)
              (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin M => tupleLen (succTuple f) ≤ M),
                ((((Real.sqrt 2)⁻¹) ^ tupleLen (succTuple f) : ℝ) : ℂ) • tuplePlusVec M (succTuple f)) (zeroKet b) =
              ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin M => tupleLen (succTuple f) ≤ M),
                ((((Real.sqrt 2)⁻¹) ^ tupleLen (succTuple f) : ℝ) : ℂ) •
                  tensor5 (ket x) (ket (natToBits r k)) (g k) (tuplePlusVec M (succTuple f)) (zeroKet b) := by
            ext z; simp [tensor5, Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro f _; ring
          rw [hlin, act_sum, inner_sum]
          push_cast
          apply Finset.sum_congr rfl; intro f hf
          rw [Finset.mem_filter] at hf
          rw [act_vsmul, hActSel k (Nat.lt_succ_iff.mp k.2) (succTuple f) hf.2, act_selProd_ket]
          rw [show tensor5 (((∏ j : Fin k, selEig n (succTuple f j) x : ℝ) : ℂ) • ket x)
                (ket (natToBits r k)) (g k) (tuplePlusVec M (succTuple f)) (zeroKet b) =
              ((∏ j : Fin k, selEig n (succTuple f j) x : ℝ) : ℂ) •
                tensor5 (ket x) (ket (natToBits r k)) (g k) (tuplePlusVec M (succTuple f)) (zeroKet b) by
              ext z; simp [tensor5]; ring]
          rw [inner_smul_right, inner_smul_right]
          have hinner_t : @inner ℂ _ _ (tensor5 (ket x) (ket (natToBits r k)) (g k) (plusM M) (zeroKet b))
              (tensor5 (ket x) (ket (natToBits r k)) (g k) (tuplePlusVec M (succTuple f)) (zeroKet b)) =
              ((((Real.sqrt 2)⁻¹) ^ tupleLen (succTuple f) : ℝ) : ℂ) := by
            let eM : Qubits (n + a) ≃ Qubits M × Qubits (n + r + B' + b) :=
              { toFun := fun z => (fun i => z ⟨n + r + B' + i.1, by omega⟩,
                  fun i => if h : i.1 < n + r + B' then z ⟨i.1, by omega⟩
                    else z ⟨n + r + B' + M + (i.1 - (n + r + B')), by omega⟩)
                invFun := fun p i =>
                  if h1 : i.1 < n + r + B' then p.2 ⟨i.1, by omega⟩
                  else if h2 : i.1 < n + r + B' + M then p.1 ⟨i.1 - (n + r + B'), by omega⟩
                  else p.2 ⟨i.1 - M, by omega⟩
                left_inv := fun z => by
                  funext i; dsimp; have hi := i.2; split_ifs <;> first | rfl | (congr 1; ext; dsimp; omega)
                right_inv := fun ⟨p1, p2⟩ => by
                  ext i
                  · dsimp; have hi := i.2; split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp; omega)
                  · dsimp; have hi := i.2; split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp; omega) }
            let v_rest : EuclideanSpace ℂ (Qubits (n + r + B' + b)) := WithLp.toLp 2 fun y =>
              ket x (fun i => y ⟨i.1, by omega⟩) * kTensor r k (g k) (fun i => y ⟨n + i.1, by omega⟩) *
              zeroKet b (fun i => y ⟨n + r + B' + i.1, by omega⟩)
            have ht : ∀ u : EuclideanSpace ℂ (Qubits M),
                tensor5 (ket x) (ket (natToBits r k)) (g k) u (zeroKet b) = tensorWith eM u v_rest := by
              intro u; rw [← tensorPrep_kTensor]; ext z
              simp only [tensorPrep, tensorWith, eM, Equiv.coe_fn_mk, v_rest, WithLp.ofLp_toLp]
              have h1 : (fun i : Fin n => if h : i.1 < n + r + B' then z ⟨i.1, by omega⟩ else z ⟨n + r + B' + M + (i.1 - (n + r + B')), by omega⟩) =
                  (fun i : Fin n => z ⟨i.1, by omega⟩) := by funext i; have hi := i.2; rw [dif_pos (by omega)]
              have h2 : (fun i : Fin (r + B') => if h : n + i.1 < n + r + B' then z ⟨n + i.1, by omega⟩ else z ⟨n + r + B' + M + (n + i.1 - (n + r + B')), by omega⟩) =
                  (fun i : Fin (r + B') => z ⟨n + i.1, by omega⟩) := by funext i; have hi := i.2; rw [dif_pos (by omega)]
              have h3 : (fun i : Fin b => if h : n + r + B' + i.1 < n + r + B' then z ⟨n + r + B' + i.1, by omega⟩ else z ⟨n + r + B' + M + (n + r + B' + i.1 - (n + r + B')), by omega⟩) =
                  (fun i : Fin b => z ⟨n + r + B' + M + i.1, by omega⟩) := by
                funext i; have hi := i.2; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
              rw [h1, h2, h3]; ring
            rw [ht, ht, inner_tensorWith, inner_plusM_tuplePlusVec M (succTuple f) hf.2]
            have hvr : @inner ℂ _ _ v_rest v_rest = 1 := by
              have h1 : ‖tensorWith eM (plusM M) v_rest‖ = 1 := by
                rw [← ht, ← tensorPrep_kTensor, hnorm_tensorPrep]
                have hkt : ‖kTensor r k (g k)‖ = 1 := by
                  have h2 : ‖kTensor r k (g k)‖ ^ 2 = 1 := by
                    let ePB : Qubits (r + B') ≃ Qubits r × Qubits B' :=
                      { toFun := fun z => (fun i => z (Fin.castAdd B' i), fun i => z (Fin.natAdd r i))
                        invFun := fun p => Fin.append p.1 p.2
                        left_inv := fun z => by
                          funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
                        right_inv := fun ⟨x, y⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right] }
                    have heq : kTensor r k (g k) = tensorWith ePB (ket (natToBits r k)) (g k) := by
                      ext z; simp only [kTensor, tensorWith, ePB, ket, PiLp.single_apply, WithLp.ofLp_toLp]
                      by_cases h : (fun i : Fin r => z (Fin.castAdd B' i)) = natToBits r k
                      · simp [h]
                      · simp [h]
                    rw [heq, norm_tensorWith, hg_norm]; simp [ket]
                  nlinarith [norm_nonneg (kTensor r k (g k))]
                rw [hkt, norm_plusM, show ‖ket x‖ = 1 by simp [ket], show ‖zeroKet b‖ = 1 by simp [zeroKet, ket]]; ring
              rw [norm_tensorWith, norm_plusM, one_mul] at h1
              rw [inner_self_eq_norm_sq_to_K, h1]; simp
            rw [hvr, mul_one]
          rw [hinner_t]
          have hsq2 : (((Real.sqrt 2 : ℂ)⁻¹) ^ tupleLen (succTuple f)) *
              (((Real.sqrt 2)⁻¹ ^ tupleLen (succTuple f) : ℝ) : ℂ) =
              (((1 : ℝ) / 2 : ℂ) ^ tupleLen (succTuple f)) := by
            push_cast; rw [← mul_pow]; congr 1
            have : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
              norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
            simpa using this
          calc (((Real.sqrt 2 : ℂ)⁻¹) ^ tupleLen (succTuple f)) *
                (((∏ j : Fin k, selEig n (succTuple f j) x : ℝ) : ℂ) *
                (((Real.sqrt 2)⁻¹ ^ tupleLen (succTuple f) : ℝ) : ℂ))
              = ((((Real.sqrt 2 : ℂ)⁻¹) ^ tupleLen (succTuple f)) *
                  (((Real.sqrt 2)⁻¹ ^ tupleLen (succTuple f) : ℝ) : ℂ)) *
                ((∏ j : Fin k, selEig n (succTuple f j) x : ℝ) : ℂ) := by ring
            _ = (((1 : ℝ) / 2 : ℂ) ^ tupleLen (succTuple f)) *
                ((∏ j : Fin k, selEig n (succTuple f j) x : ℝ) : ℂ) := by rw [hsq2]
            _ = ((1 / 2 : ℂ) ^ tupleLen (succTuple f)) *
                ∏ j : Fin k, ((selEig n (succTuple f j) x : ℝ) : ℂ) := by push_cast; rfl
      -- Also orthogonality for `(k₁, x₁) ≠ (k₂, x₂)`
      have hU_mid_orth : ∀ (k₁ k₂ : Fin (K + 1)) (x₁ x₂ : Qubits n), (k₁ ≠ k₂ ∨ x₁ ≠ x₂) →
          @inner ℂ _ _ (tensor5 (ket x₁) (ket (natToBits r k₁)) (g k₁) (plusM M) (zeroKet b))
            (act U_mid (tensor5 (ket x₂) (ket (natToBits r k₂)) (g k₂) (phiState k₂ M) (zeroKet b))) = 0 := by
        intro k₁ k₂ x₁ x₂ hne
        dsimp only [U_mid]
        rw [act_mul, hActK, act_phaseNegICircuit_ket k₂ (hk_lt_2r k₂)]
        rw [show tensor5 (ket x₂) ((-Complex.I) ^ (k₂ : ℕ) • ket (natToBits r k₂)) (g k₂) (phiState k₂ M) (zeroKet b) =
            (-Complex.I) ^ (k₂ : ℕ) • tensor5 (ket x₂) (ket (natToBits r k₂)) (g k₂) (phiState k₂ M) (zeroKet b) by
            ext z; simp [tensor5]; ring]
        rw [act_vsmul, inner_smul_right]
        suffices h0 : @inner ℂ _ _ (tensor5 (ket x₁) (ket (natToBits r k₁)) (g k₁) (plusM M) (zeroKet b))
            (act (embedOp U_sel.unitary embSel) (tensor5 (ket x₂) (ket (natToBits r k₂)) (g k₂) (phiState k₂ M) (zeroKet b))) = 0 by
          rw [h0, mul_zero]
        have hzero_t : ∀ (ℓ : Fin k₂ → ℕ+) (hℓ : tupleLen ℓ ≤ M),
            @inner ℂ _ _ (tensor5 (ket x₁) (ket (natToBits r k₁)) (g k₁) (plusM M) (zeroKet b))
              (act (embedOp U_sel.unitary embSel) (tensor5 (ket x₂) (ket (natToBits r k₂)) (g k₂) (tuplePlusVec M ℓ) (zeroKet b))) = 0 := by
          intro ℓ hℓ
          rw [hActSel k₂ (Nat.lt_succ_iff.mp k₂.2) ℓ hℓ, act_selProd_ket]
          rw [show tensor5 (((∏ j : Fin k₂, selEig n (ℓ j) x₂ : ℝ) : ℂ) • ket x₂)
                (ket (natToBits r k₂)) (g k₂) (tuplePlusVec M ℓ) (zeroKet b) =
              ((∏ j : Fin k₂, selEig n (ℓ j) x₂ : ℝ) : ℂ) •
                tensor5 (ket x₂) (ket (natToBits r k₂)) (g k₂) (tuplePlusVec M ℓ) (zeroKet b) by
              ext z; simp [tensor5]; ring]
          rw [inner_smul_right]
          suffices h00 : @inner ℂ _ _ (tensor5 (ket x₁) (ket (natToBits r k₁)) (g k₁) (plusM M) (zeroKet b))
              (tensor5 (ket x₂) (ket (natToBits r k₂)) (g k₂) (tuplePlusVec M ℓ) (zeroKet b)) = 0 by
            rw [h00, mul_zero]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
            tensor5, ket, PiLp.single_apply, WithLp.ofLp_toLp]
          apply Finset.sum_eq_zero; intro z _
          rcases hne with hk | hx
          · have hnb : natToBits r k₁ ≠ natToBits r k₂ := fun h => hk (hnatToBits_inj k₁ k₂ h)
            by_cases hz : (fun i : Fin r => z ⟨n + i.1, by omega⟩) = natToBits r k₁
            · have hz2 : (fun i : Fin r => z ⟨n + i.1, by omega⟩) ≠ natToBits r k₂ := by rw [hz]; exact hnb
              simp [hz2]
            · simp [hz]
          · by_cases hz : (fun i : Fin n => z ⟨i.1, by omega⟩) = x₁
            · have hz2 : (fun i : Fin n => z ⟨i.1, by omega⟩) ≠ x₂ := by rw [hz]; exact hx
              simp [hz2]
            · simp [hz]
        unfold phiState
        split_ifs with hk20
        · have hk2 : k₂ = ⟨0, Nat.succ_pos K⟩ := Fin.ext hk20
          subst hk2
          have htpl : plusM M = tuplePlusVec M (Fin.elim0 : Fin 0 → ℕ+) := by
            ext z; simp [plusM, tuplePlusVec, tupleLen]
          rw [show tensor5 (ket x₂) (ket (natToBits r (⟨0, Nat.succ_pos K⟩ : Fin (K + 1)))) (g ⟨0, Nat.succ_pos K⟩) (plusM M) (zeroKet b) =
              tensor5 (ket x₂) (ket (natToBits r (⟨0, Nat.succ_pos K⟩ : Fin (K + 1)))) (g ⟨0, Nat.succ_pos K⟩) (tuplePlusVec M Fin.elim0) (zeroKet b) by
            rw [htpl]]
          exact hzero_t Fin.elim0 (by simp [tupleLen])
        · have hlin : tensor5 (ket x₂) (ket (natToBits r k₂)) (g k₂)
              (∑ f ∈ Finset.univ.filter (fun f : Fin k₂ → Fin M => tupleLen (succTuple f) ≤ M),
                ((((Real.sqrt 2)⁻¹) ^ tupleLen (succTuple f) : ℝ) : ℂ) • tuplePlusVec M (succTuple f)) (zeroKet b) =
              ∑ f ∈ Finset.univ.filter (fun f : Fin k₂ → Fin M => tupleLen (succTuple f) ≤ M),
                ((((Real.sqrt 2)⁻¹) ^ tupleLen (succTuple f) : ℝ) : ℂ) •
                  tensor5 (ket x₂) (ket (natToBits r k₂)) (g k₂) (tuplePlusVec M (succTuple f)) (zeroKet b) := by
            ext z; simp [tensor5, Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro f _; ring
          rw [hlin, act_sum, inner_sum]
          apply Finset.sum_eq_zero; intro f hf
          rw [Finset.mem_filter] at hf
          rw [act_vsmul, inner_smul_right, hzero_t (succTuple f) hf.2, mul_zero]
      ext x
      simp only [projAnc, v_trunc, WithLp.ofLp_toLp]
      have hbra : tensorPrep (r := r) (B' := B') (ket x) P_ideal (plusM M) (zeroKet b) =
          ∑ k₁ : Fin (K + 1), ((Real.sqrt (alphaK K k₁) : ℝ) : ℂ) •
            tensor5 (ket x) (ket (natToBits r k₁)) (g k₁) (plusM M) (zeroKet b) := by
        ext z
        simp only [P_ideal, tensorPrep, tensor5, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k₁ _
        have := congrArg (fun v => v z) (tensorPrep_kTensor (r := r) (B' := B') k₁ (ket x) (g k₁) (plusM M) (zeroKet b))
        simp only [tensorPrep, tensor5, WithLp.ofLp_toLp] at this
        linear_combination ((Real.sqrt (alphaK K k₁) : ℝ) : ℂ) * this
      have hket : Ψ_phi = ∑ k₂ : Fin (K + 1), ∑ x₂ : Qubits n,
          (((Real.sqrt (alphaK K k₂) : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ)) •
            tensor5 (ket x₂) (ket (natToBits r k₂)) (g k₂) (phiState k₂ M) (zeroKet b) := by
        ext z
        simp only [Ψ_phi, hplus_eq, tensor5, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k₂ _
        apply Finset.sum_congr rfl; intro x₂ _
        ring
      rw [hbra, hket, act_sum, sum_inner, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k₁ _
      rw [inner_sum, Finset.sum_eq_single k₁]
      · rw [act_sum, inner_sum, Finset.sum_eq_single x]
        · rw [act_vsmul, inner_smul_left, inner_smul_right, hU_mid_k k₁ x]
          simp only [Complex.conj_ofReal]
          have hsq : ((Real.sqrt (alphaK K k₁) : ℝ) : ℂ) * ((Real.sqrt (alphaK K k₁) : ℝ) : ℂ) =
              ((alphaK K k₁ : ℝ) : ℂ) := by
            norm_cast; exact Real.mul_self_sqrt (halpha_nonneg k₁)
          linear_combination
            ((((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ) * (-Complex.I) ^ (k₁ : ℕ) * ((truncSelEig n M k₁ x : ℝ) : ℂ) * hsq
        · intro x₂ _ hx2
          rw [act_vsmul, inner_smul_left, inner_smul_right, hU_mid_orth k₁ k₁ x x₂ (Or.inr hx2.symm)]
          ring
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro k₂ _ hk2
        rw [act_sum, inner_sum]
        apply Finset.sum_eq_zero; intro x₂ _
        rw [act_vsmul, inner_smul_left, inner_smul_right, hU_mid_orth k₁ k₂ x x₂ (Or.inl hk2.symm)]
        ring
      · intro hk1; exact absurd (Finset.mem_univ k₁) hk1
    -- Step E: `v_trunc` → `v_taylor`
    let v_taylor : EuclideanSpace ℂ (Qubits n) :=
      WithLp.toLp 2 fun x =>
        (∑ k : Fin (K + 1), ((alphaK K k : ℝ) : ℂ) * (-Complex.I) ^ (k : ℕ) * ((hTilde n x ^ (k : ℕ) : ℝ) : ℂ)) *
          ((((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ)
    have hErrE : ‖v_trunc - v_taylor‖ ≤ ((1 : ℝ) / 2) ^ (5 * n) := by
      apply norm_le_of_coord_le _ _ (by positivity)
      intro x
      simp only [v_trunc, v_taylor, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp, ← sub_mul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ ^ n)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ k : Fin (K + 1),
              (((alphaK K k : ℝ) : ℂ) * (-Complex.I) ^ (k : ℕ) * ((truncSelEig n M k x : ℝ) : ℂ) -
               ((alphaK K k : ℝ) : ℂ) * (-Complex.I) ^ (k : ℕ) * ((hTilde n x ^ (k : ℕ) : ℝ) : ℂ))‖
          ≤ ∑ k : Fin (K + 1),
              ‖((alphaK K k : ℝ) : ℂ) * (-Complex.I) ^ (k : ℕ) * ((truncSelEig n M k x - hTilde n x ^ (k : ℕ) : ℝ) : ℂ)‖ := by
            refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
            congr 1; push_cast; ring
        _ ≤ ∑ k : Fin (K + 1), alphaK K k * (2 : ℝ) ^ (-(M : ℝ) / 12) := by
            apply Finset.sum_le_sum; intro k _
            rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
              Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (halpha_nonneg k),
              Real.norm_eq_abs, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (phiState_eig_approx n M k hM_ge_1 (by omega) x) (halpha_nonneg k)
        _ = (2 : ℝ) ^ (-(M : ℝ) / 12) := by rw [← Finset.sum_mul, hsum_alpha, one_mul]
        _ ≤ ((1 : ℝ) / 2) ^ (5 * n) := h2M_le
    -- Step F: `v_taylor` → `gammaC c n • gradExp n`
    have hErrF : ‖v_taylor - gammaC c n • gradExp n‖ ≤ ((1 : ℝ) / 2) ^ (5 * n) := by
      obtain ⟨hK6, htail_le⟩ := taylorK_tail_le hc_250 hn
      apply norm_le_of_coord_le _ _ (by positivity)
      intro x
      simp only [v_taylor, gradExp, gammaC, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      let z : ℂ := -((Real.pi * hTilde n x : ℝ) : ℂ) * Complex.I
      have hz_norm : ‖z‖ ≤ 4 := by
        dsimp only [z]
        rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hpi_ht : Real.pi * hTilde n x = gradHamEig n x + Real.pi * ((1 : ℝ) / 2) ^ n := by
          unfold hTilde; exact mul_div_cancel₀ _ (ne_of_gt Real.pi_pos)
        rw [hpi_ht]
        exact le_trans (abs_gradHamEig_add_le_pi n x) (le_of_lt (lt_trans Real.pi_lt_d2 (by norm_num)))
      have hexp_eq : Complex.exp (-((Real.pi * ((1 : ℝ) / 2) ^ n : ℝ) : ℂ) * Complex.I) / ((lambdaK K : ℝ) : ℂ) *
          (Complex.exp (-((gradHamEig n x : ℝ) : ℂ) * Complex.I) * ((((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ)) =
          (Complex.exp z / ((lambdaK K : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ) := by
        rw [show Complex.exp (-((Real.pi * ((1 : ℝ) / 2) ^ n : ℝ) : ℂ) * Complex.I) / ((lambdaK K : ℝ) : ℂ) *
            (Complex.exp (-((gradHamEig n x : ℝ) : ℂ) * Complex.I) * ((((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ)) =
            ((Complex.exp (-((Real.pi * ((1 : ℝ) / 2) ^ n : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((gradHamEig n x : ℝ) : ℂ) * Complex.I)) / ((lambdaK K : ℝ) : ℂ)) *
              ((((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ) by ring]
        congr 2
        rw [← Complex.exp_add]
        congr 1
        dsimp only [z, hTilde]
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
        push_cast; field_simp [hpi_ne]; ring
      have hsum_eq : (∑ k : Fin (K + 1), ((alphaK K k : ℝ) : ℂ) * (-Complex.I) ^ (k : ℕ) * ((hTilde n x ^ (k : ℕ) : ℝ) : ℂ)) =
          (∑ k ∈ Finset.range (K + 1), z ^ k / (k.factorial : ℂ)) / ((lambdaK K : ℝ) : ℂ) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ((alphaK K k : ℝ) : ℂ) * (-Complex.I) ^ k * ((hTilde n x ^ k : ℝ) : ℂ)) (K + 1),
          Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _
        unfold alphaK
        dsimp only [z]
        rw [show -((Real.pi * hTilde n x : ℝ) : ℂ) * Complex.I =
            (Real.pi : ℂ) * (hTilde n x : ℂ) * (-Complex.I) by push_cast; ring]
        rw [mul_pow, mul_pow]
        push_cast; ring
      rw [hexp_eq, hsum_eq, ← sub_mul, norm_mul, ← sub_div, norm_div,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (lambdaK_pos K)),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ ^ n)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [norm_sub_rev]
      calc ‖Complex.exp z - ∑ k ∈ Finset.range (K + 1), z ^ k / (k.factorial : ℂ)‖ / lambdaK K
          ≤ ‖Complex.exp z - ∑ k ∈ Finset.range (K + 1), z ^ k / (k.factorial : ℂ)‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one (lambdaK_ge_one K)
        _ = ‖Complex.exp z - ∑ k ∈ Finset.range (K + 1), z ^ k / (k.factorial : ℂ)‖ := div_one _
        _ ≤ 2 * (12 / ((K + 1 : ℕ) : ℝ)) ^ (K + 1) := complex_exp_taylor_tail hz_norm hK6
        _ ≤ ((1 : ℝ) / 2) ^ (5 * n) := htail_le
    -- Combine Steps A, B, C, D, E, F
    rw [hW_proj]
    have htri : ‖projAnc P_real (act U_mid Ψ_real) - gammaC c n • gradExp n‖ ≤
        ‖projAnc P_real (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_real)‖ +
        ‖projAnc P_ideal (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_plus)‖ +
        ‖projAnc P_ideal (act U_mid Ψ_plus) - projAnc P_ideal (act U_mid Ψ_phi)‖ +
        ‖v_trunc - v_taylor‖ +
        ‖v_taylor - gammaC c n • gradExp n‖ := by
      have h1 := norm_sub_le (projAnc P_real (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_real))
        (gammaC c n • gradExp n - projAnc P_ideal (act U_mid Ψ_real))
      have hsub1 : projAnc P_real (act U_mid Ψ_real) - gammaC c n • gradExp n =
          (projAnc P_real (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_real)) +
          ((projAnc P_ideal (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_plus)) +
          ((projAnc P_ideal (act U_mid Ψ_plus) - projAnc P_ideal (act U_mid Ψ_phi)) +
          ((v_trunc - v_taylor) + (v_taylor - gammaC c n • gradExp n)))) := by
        rw [← hEvalD]; abel
      rw [hsub1]
      calc ‖(projAnc P_real (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_real)) +
              ((projAnc P_ideal (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_plus)) +
              ((projAnc P_ideal (act U_mid Ψ_plus) - projAnc P_ideal (act U_mid Ψ_phi)) +
              ((v_trunc - v_taylor) + (v_taylor - gammaC c n • gradExp n))))‖
          ≤ ‖projAnc P_real (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_real)‖ +
            ‖(projAnc P_ideal (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_plus)) +
              ((projAnc P_ideal (act U_mid Ψ_plus) - projAnc P_ideal (act U_mid Ψ_phi)) +
              ((v_trunc - v_taylor) + (v_taylor - gammaC c n • gradExp n)))‖ := norm_add_le _ _
        _ ≤ ‖projAnc P_real (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_real)‖ +
            (‖projAnc P_ideal (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_plus)‖ +
            (‖projAnc P_ideal (act U_mid Ψ_plus) - projAnc P_ideal (act U_mid Ψ_phi)‖ +
            (‖v_trunc - v_taylor‖ + ‖v_taylor - gammaC c n • gradExp n‖))) := by
            gcongr
            calc ‖(projAnc P_ideal (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_plus)) +
                    ((projAnc P_ideal (act U_mid Ψ_plus) - projAnc P_ideal (act U_mid Ψ_phi)) +
                    ((v_trunc - v_taylor) + (v_taylor - gammaC c n • gradExp n)))‖
                ≤ ‖projAnc P_ideal (act U_mid Ψ_real) - projAnc P_ideal (act U_mid Ψ_plus)‖ +
                  ‖(projAnc P_ideal (act U_mid Ψ_plus) - projAnc P_ideal (act U_mid Ψ_phi)) +
                    ((v_trunc - v_taylor) + (v_taylor - gammaC c n • gradExp n))‖ := norm_add_le _ _
              _ ≤ _ := by
                gcongr
                calc ‖(projAnc P_ideal (act U_mid Ψ_plus) - projAnc P_ideal (act U_mid Ψ_phi)) +
                        ((v_trunc - v_taylor) + (v_taylor - gammaC c n • gradExp n))‖
                    ≤ ‖projAnc P_ideal (act U_mid Ψ_plus) - projAnc P_ideal (act U_mid Ψ_phi)‖ +
                      ‖(v_trunc - v_taylor) + (v_taylor - gammaC c n • gradExp n)‖ := norm_add_le _ _
                  _ ≤ _ := by gcongr; exact norm_add_le _ _
        _ = _ := by ring
    have hfinal : 2 * ((1 : ℝ) / 2) ^ (4 * n) + 3 * ((1 : ℝ) / 2) ^ (5 * n) ≤ ((1 : ℝ) / 2) ^ (2 * n) := by
      have h4 : ((1 : ℝ) / 2) ^ (4 * n) = ((1 : ℝ) / 2) ^ (2 * n) * ((1 : ℝ) / 2) ^ (2 * n) := by
        rw [← pow_add, show 2 * n + 2 * n = 4 * n by omega]
      have h5 : ((1 : ℝ) / 2) ^ (5 * n) = ((1 : ℝ) / 2) ^ (2 * n) * ((1 : ℝ) / 2) ^ (3 * n) := by
        rw [← pow_add, show 2 * n + 3 * n = 5 * n by omega]
      have h2n : ((1 : ℝ) / 2) ^ (2 * n) ≤ ((1 : ℝ) / 2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3n : ((1 : ℝ) / 2) ^ (3 * n) ≤ ((1 : ℝ) / 2) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (2 * n) := by positivity
      rw [h4, h5]
      nlinarith
    linarith

