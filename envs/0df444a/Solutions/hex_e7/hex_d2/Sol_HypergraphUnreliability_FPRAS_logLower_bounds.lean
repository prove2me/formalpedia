-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.logLower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:13:47.722812+00:00
-- url     : https://prove2.me/submissions/85ce809f-d268-4210-ac7e-c553e7f72cad

import Mathlib
import Definitions.hex_5c.hex_69.Def_HypergraphUnreliability_FPRAS_RationalApprox

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.LogLowerAux

open HypergraphUnreliability.FPRAS

lemma series_bounds (x : ℚ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) (J : ℕ) :
    0 ≤ ((logSeries J x : ℚ) : ℝ) ∧ ((logSeries J x : ℚ) : ℝ) ≤ Real.log x ∧
      Real.log x - ((logSeries J x : ℚ) : ℝ) ≤ (3 / 4) * (1 / 9 : ℝ) ^ J := by
  set z : ℝ := ((x : ℝ) - 1) / ((x : ℝ) + 1) with hz
  have hxr1 : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hxr2 : (x : ℝ) ≤ 2 := by exact_mod_cast hx2
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz3 : z ≤ 1 / 3 := by
    rw [hz, div_le_iff₀ (by linarith)]; linarith
  have hzabs : |z| < 1 := by rw [abs_of_nonneg hz0]; linarith
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * z ^ (2 * k + 1) with hf
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one hzabs
  have hlog : Real.log (1 + z) - Real.log (1 - z) = Real.log x := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    rw [hz]; field_simp; ring
  rw [hlog] at hsum
  have hf0 : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; positivity
  have hcast : ((logSeries J x : ℚ) : ℝ) = ∑ i ∈ Finset.range J, f i := by
    unfold logSeries
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hf, hz]
    ring
  rw [hcast]
  refine ⟨Finset.sum_nonneg (fun i _ => hf0 i), sum_le_hasSum _ (fun i _ => hf0 i) hsum, ?_⟩
  have htail := (hasSum_nat_add_iff' J).mpr hsum
  have hgeo : HasSum (fun k : ℕ => 2 * (1 / 3 : ℝ) ^ (2 * J + 1) * (1 / 9 : ℝ) ^ k)
      (2 * (1 / 3 : ℝ) ^ (2 * J + 1) * (1 - 1 / 9)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle := hasSum_le (fun k => ?_) htail hgeo
  · calc Real.log x - ∑ i ∈ Finset.range J, f i ≤ 2 * (1 / 3 : ℝ) ^ (2 * J + 1) * (1 - 1 / 9)⁻¹ := hle
      _ = (3 / 4) * (1 / 9 : ℝ) ^ J := by
        rw [pow_succ, pow_mul]; norm_num; ring
  · show (2:ℝ) * (1 / (2 * ((k + J : ℕ) : ℝ) + 1)) * z ^ (2 * (k + J) + 1) ≤ _
    have h1 : z ^ (2 * (k + J) + 1) ≤ (1 / 3 : ℝ) ^ (2 * (k + J) + 1) := pow_le_pow_left₀ hz0 hz3 _
    have h2 : (1 / 3 : ℝ) ^ (2 * (k + J) + 1) = (1 / 3 : ℝ) ^ (2 * J + 1) * (1 / 9 : ℝ) ^ k := by
      rw [show 2 * (k + J) + 1 = (2 * J + 1) + 2 * k by ring, pow_add, pow_mul]; norm_num
    have h3 : (1 / (2 * ((k + J : ℕ) : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (k + J) : (0 : ℝ) ≤ _)]
    have h4 : 0 ≤ z ^ (2 * (k + J) + 1) := pow_nonneg hz0 _
    push_cast at h3 ⊢
    calc 2 * (1 / (2 * ((k : ℝ) + J) + 1)) * z ^ (2 * (k + J) + 1)
        ≤ 2 * 1 * z ^ (2 * (k + J) + 1) := by gcongr
      _ ≤ 2 * 1 * ((1 / 3 : ℝ) ^ (2 * J + 1) * (1 / 9 : ℝ) ^ k) := by rw [← h2]; gcongr
      _ = 2 * (1 / 3 : ℝ) ^ (2 * J + 1) * (1 / 9 : ℝ) ^ k := by ring

end HypergraphUnreliability.FPRAS.LogLowerAux

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.LogLowerAux in
theorem solution (A B : ℕ) (η : ℚ) (hA : 0 < A) (hAB : A < B) (hη : 0 < η) :
    0 ≤ ((logLower A B η : ℚ) : ℝ) ∧ ((logLower A B η : ℚ) : ℝ) ≤ Real.log ((B : ℝ) / A) ∧
      Real.log ((B : ℝ) / A) < ((Nat.size B + 1 : ℕ) : ℝ) ∧
      Real.log ((B : ℝ) / A) - ((logLower A B η : ℚ) : ℝ) ≤ (η : ℝ) := by
  set n0 := B / A with hn0
  set j := Nat.log 2 n0 with hj
  have hn0pos : 0 < n0 := Nat.div_pos hAB.le hA
  have hpow1 : 2 ^ j ≤ n0 := Nat.pow_log_le_self 2 hn0pos.ne'
  have hpow2 : n0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n0
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hB1 : n0 * A ≤ B := Nat.div_mul_le_self B A
  have hB2 : B < (n0 + 1) * A := by
    have := Nat.lt_div_mul_add (a := B) hA
    rw [← hn0] at this; linarith
  -- y = B / (2^j A) ∈ [1, 2)
  set y : ℚ := (B : ℚ) / (2 ^ j * A) with hy
  have hAq : (0 : ℚ) < A := by exact_mod_cast hA
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity), one_mul]
    have : ((2 ^ j * A : ℕ) : ℚ) ≤ B := by exact_mod_cast (Nat.mul_le_mul_right A hpow1).trans hB1
    push_cast at this; exact this
  have hy2 : y < 2 := by
    rw [hy, div_lt_iff₀ (by positivity)]
    have h1 : n0 + 1 ≤ 2 ^ (j + 1) := hpow2
    have : ((B : ℕ) : ℚ) < (((2 ^ (j + 1)) * A : ℕ) : ℚ) := by
      exact_mod_cast lt_of_lt_of_le hB2 (Nat.mul_le_mul_right A h1)
    push_cast at this; rw [pow_succ] at this; linarith
  -- J
  set S := {J : ℕ | 1 ≤ J ∧ 3 * ((j : ℚ) + 1) / 9 ^ J ≤ η} with hS
  have hSne : S.Nonempty := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (3 * ((j : ℚ) + 1) / η) (by norm_num : (1 : ℚ) < 9)
    refine ⟨J + 1, by omega, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hJ
    have : (9 : ℚ) ^ J ≤ 9 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  set J := sInf S with hJdef
  have hJS : J ∈ S := Nat.sInf_mem hSne
  have hJη : 3 * ((j : ℚ) + 1) / 9 ^ J ≤ η := hJS.2
  have hLL : logLower A B η = (j : ℚ) * logSeries J 2 + logSeries J y := rfl
  obtain ⟨a0, a1, a2⟩ := series_bounds 2 (by norm_num) le_rfl J
  obtain ⟨b0, b1, b2⟩ := series_bounds y hy1 hy2.le J
  have hBA : (B : ℝ) / A = 2 ^ j * (y : ℝ) := by
    rw [hy]; push_cast; field_simp
  have hyr : (0 : ℝ) < y := by exact_mod_cast (lt_of_lt_of_le one_pos hy1)
  have hlogBA : Real.log ((B : ℝ) / A) = j * Real.log 2 + Real.log y := by
    rw [hBA, Real.log_mul (by positivity) hyr.ne', Real.log_pow]
  have hcast2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
  rw [hcast2] at a1 a2
  have hjr : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [hLL]
  push_cast
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · rw [hlogBA]; nlinarith
  · -- log(B/A) ≤ log B < size B · log 2 < size B + 1
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hAB)
    have h1 : Real.log ((B : ℝ) / A) ≤ Real.log B := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hAr]
      have : (1 : ℝ) ≤ A := by exact_mod_cast hA
      nlinarith
    have h2 : (B : ℝ) < 2 ^ Nat.size B := by exact_mod_cast Nat.lt_size_self B
    have h3 : Real.log B < Nat.size B * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_lt_log hBpos h2
    have h4 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have h5 : (0 : ℝ) ≤ Nat.size B := Nat.cast_nonneg _
    nlinarith
  · rw [hlogBA]
    have hη' : (3 * ((j : ℝ) + 1) / 9 ^ J) ≤ (η : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hJη
      push_cast at h; exact h
    have h9 : (1 / 9 : ℝ) ^ J = 1 / 9 ^ J := by rw [one_div_pow]
    rw [h9] at a2 b2
    have hpos : (0 : ℝ) < 9 ^ J := by positivity
    have key : (j : ℝ) * (Real.log 2 - ((logSeries J 2 : ℚ) : ℝ)) ≤ j * (3 / 4 * (1 / 9 ^ J)) :=
      mul_le_mul_of_nonneg_left a2 hjr
    have : 3 * ((j : ℝ) + 1) / 9 ^ J = 3 * ((j : ℝ) + 1) * (1 / 9 ^ J) := by ring
    rw [this] at hη'
    have hinv : (0 : ℝ) ≤ 1 / 9 ^ J := by positivity
    nlinarith
