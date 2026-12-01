-- Prove2me | solution 1 for CPDNetworks.Unknown.dyadic_mu_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:20:43.462097+00:00
-- url     : https://prove2.me/submissions/dcf86230-264a-4b3d-a040-95c120544013

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Definitions.hex_17.hex_1d.Def_CPDNetworks_Unknown_Setting

open scoped Matrix
open HighDimProb.RandomMatrices

namespace CPDNetworks.Unknown.DyadicAux

/-- `(1/√3) √T q(τ/T) = √(τ(T-τ)/(3T))`. -/
lemma lhs_eq (T τ : ℝ) (hT : 0 < T) :
    1 / Real.sqrt 3 * Real.sqrt T * CPDNetworks.Lower.q (τ / T) =
      Real.sqrt (τ * (T - τ) / (3 * T)) := by
  unfold CPDNetworks.Lower.q
  rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- Case `t ≤ τ`. -/
lemma le_mu_of_le (T τ t : ℕ) (ht0 : 1 ≤ t) (htτ : t ≤ τ) (hτT : τ < T)
    (hcore : (τ : ℝ) * (T - t) ≤ 3 * t * (T - τ)) :
    Real.sqrt ((τ : ℝ) * (T - τ) / (3 * T)) ≤ CPDNetworks.Known.mu T τ t := by
  unfold CPDNetworks.Known.mu
  have h1 : ¬ (τ + 1 ≤ t) := by omega
  simp only [h1, if_false, htτ, if_true, zero_add]
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have htT : (t : ℝ) < T := by exact_mod_cast (by omega : t < T)
  have hτT' : (τ : ℝ) < T := by exact_mod_cast hτT
  have ht0' : (1 : ℝ) ≤ t := by exact_mod_cast ht0
  have hc : 0 ≤ ((T : ℝ) - τ) / ((T : ℝ) - t) := div_nonneg (by linarith) (by linarith)
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (by
    apply div_nonneg (mul_nonneg (by linarith) (by linarith)) hT.le)]
  apply Real.sqrt_le_sqrt
  have hTt : (0 : ℝ) < T - t := by linarith
  have e : (t : ℝ) * (T - t) / T * (((T : ℝ) - τ) / ((T : ℝ) - t)) ^ 2 =
      t * (T - τ) ^ 2 / (T * (T - t)) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have hTτ : (0 : ℝ) ≤ T - τ := by linarith
  have := mul_le_mul_of_nonneg_left hcore (mul_nonneg hTτ hT.le)
  nlinarith [this]

/-- Case `τ < t`. -/
lemma le_mu_of_gt (T τ t : ℕ) (hτ : 1 ≤ τ) (hτt : τ < t) (htT : t < T)
    (hcore : (t : ℝ) * (T - τ) ≤ 3 * τ * (T - t)) :
    Real.sqrt ((τ : ℝ) * (T - τ) / (3 * T)) ≤ CPDNetworks.Known.mu T τ t := by
  unfold CPDNetworks.Known.mu
  have h1 : τ + 1 ≤ t := by omega
  have h2 : ¬ (t ≤ τ) := by omega
  simp only [h1, if_true, h2, if_false, add_zero]
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have htT' : (t : ℝ) < T := by exact_mod_cast htT
  have hτt' : (τ : ℝ) < t := by exact_mod_cast hτt
  have hτ' : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have ht0 : (0 : ℝ) < t := by linarith
  have hc : 0 ≤ (τ : ℝ) / t := div_nonneg (by linarith) ht0.le
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (by
    apply div_nonneg (mul_nonneg (by linarith) (by linarith)) hT.le)]
  apply Real.sqrt_le_sqrt
  have hTt : (0 : ℝ) < T - t := by linarith
  have e : (t : ℝ) * (T - t) / T * ((τ : ℝ) / t) ^ 2 = (T - t) * τ ^ 2 / (T * t) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hcore (mul_nonneg (by linarith : (0:ℝ) ≤ τ) hT.le)
  nlinarith [this]

lemma exists_pow (a : ℕ) (ha : 1 ≤ a) :
    2 ^ Nat.log 2 a ≤ a ∧ a < 2 * 2 ^ Nat.log 2 a := by
  refine ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) a
  rw [pow_succ] at this
  linarith

end CPDNetworks.Unknown.DyadicAux

open CPDNetworks.Unknown CPDNetworks.Unknown.DyadicAux in
theorem solution (T τ : ℕ) (hτ : 1 ≤ τ) (hτT : τ < T) :
    ∃ t ∈ dyadicGrid T, 1 / Real.sqrt 3 * Real.sqrt T * CPDNetworks.Lower.q ((τ : ℝ) / T) ≤
      CPDNetworks.Known.mu T τ t := by
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  rw [lhs_eq _ _ hT]
  rcases le_or_gt (2 * τ) T with hcase | hcase
  · -- left half: t = 2^k ≤ τ < 2^(k+1)
    obtain ⟨h1, h2⟩ := exists_pow τ hτ
    set k := Nat.log 2 τ
    refine ⟨2 ^ k, ?_, ?_⟩
    · unfold dyadicGrid
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      have : k ≤ Nat.log 2 (T / 2) := Nat.log_mono_right (by omega)
      omega
    · apply le_mu_of_le T τ (2 ^ k) (Nat.one_le_two_pow) h1 hτT
      have e1 : (τ : ℝ) < 2 * (2 ^ k : ℕ) := by exact_mod_cast h2
      have e2 : (2 * τ : ℝ) ≤ T := by exact_mod_cast hcase
      have e3 : ((2 ^ k : ℕ) : ℝ) ≤ τ := by exact_mod_cast h1
      have e4 : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by positivity
      nlinarith
  · -- right half: t = T - 2^k with 2^k ≤ T - τ < 2^(k+1)
    obtain ⟨h1, h2⟩ := exists_pow (T - τ) (by omega)
    set k := Nat.log 2 (T - τ)
    refine ⟨T - 2 ^ k, ?_, ?_⟩
    · unfold dyadicGrid
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      have : k ≤ Nat.log 2 (T / 2) := Nat.log_mono_right (by omega)
      omega
    · have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · -- t = τ
        have ht : T - 2 ^ k = τ := by omega
        rw [ht]
        apply le_mu_of_le T τ τ hτ le_rfl hτT
        have : (0 : ℝ) ≤ τ := by positivity
        have : (τ : ℝ) ≤ T := by exact_mod_cast hτT.le
        nlinarith
      · apply le_mu_of_gt T τ (T - 2 ^ k) hτ (by omega) (by omega)
        have e0 : ((T - 2 ^ k : ℕ) : ℝ) = T - ((2 ^ k : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        have e0' : ((T - τ : ℕ) : ℝ) = T - τ := by rw [Nat.cast_sub (by omega)]
        have e1 : ((T - τ : ℕ) : ℝ) < 2 * (2 ^ k : ℕ) := by exact_mod_cast h2
        have e2 : (T : ℝ) < 2 * τ := by exact_mod_cast hcase
        have e3 : ((2 ^ k : ℕ) : ℝ) ≤ ((T - τ : ℕ) : ℝ) := by exact_mod_cast h1
        rw [e0'] at e1 e3
        rw [e0]
        set s : ℝ := ((2 ^ k : ℕ) : ℝ)
        have e4 : (0 : ℝ) ≤ s := by positivity
        have : (τ : ℝ) ≤ T := by exact_mod_cast hτT.le
        nlinarith
