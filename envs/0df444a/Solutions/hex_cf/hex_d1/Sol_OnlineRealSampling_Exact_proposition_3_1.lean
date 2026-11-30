-- Prove2me | solution 1 for OnlineRealSampling.Exact.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:52:06.124344+00:00
-- url     : https://prove2.me/submissions/66851739-5d7a-483d-9b4f-ffd9f1e0541d

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F5P31

lemma ad_small (w : ℕ) (a b : ℤ) (k : ℕ) (h : bitLen b ≤ k + 1) :
    (approxDivision w a b k).val = (a, b) ∧ (approxDivision w a b k).led.time = 1 := by
  simp [approxDivision, bitLengthZ, bigOp, h, bind, pure, Ledger.add, Ledger.zero]

lemma ad_big (w : ℕ) (a b : ℤ) (k : ℕ) (h : ¬ bitLen b ≤ k + 1) :
    (approxDivision w a b k).val =
      (Int.fdiv a (2 ^ (bitLen b - (k+1))), Int.fdiv b (2 ^ (bitLen b - (k+1)))) ∧
    (approxDivision w a b k).led.time = 1 + ((limbs w (Int.fdiv b (2 ^ (bitLen b - (k+1)))) + 1) +
       (limbs w (Int.fdiv a (2 ^ (bitLen b - (k+1)))) + 1)) := by
  simp [approxDivision, bitLengthZ, bigOp, h, bind, pure, Ledger.add, Ledger.zero, shrZ]

lemma fdiv_nat (a s : ℕ) : Int.fdiv (a:ℤ) (2^s) = ((a / 2^s : ℕ) : ℤ) := by
  have : ((2:ℤ)^s) = ((2^s : ℕ) : ℤ) := by push_cast; rfl
  rw [this, Int.fdiv_eq_ediv]; push_cast; rfl

lemma limbs_le (w : ℕ) (n m : ℕ) (h : n < 2 ^ m) : limbs w (n : ℤ) ≤ m + 1 := by
  unfold limbs bitLen
  have : Nat.size n ≤ m := Nat.size_le.2 h
  simp only [Int.natAbs_natCast]
  have := Nat.div_le_self (Nat.size n) w
  omega

/-- the real error estimate -/
lemma err (a b s a' b' : ℕ) (ha : a' = a / 2^s) (hb : b' = b / 2^s) (hab : a ≤ b) (hb0 : 0 < b') :
    |(a : ℝ) / b - (a' : ℝ) / b'| < 1 / b' := by
  have hpos : (0:ℝ) < 2^s := by positivity
  obtain ⟨ra, hra, hA⟩ : ∃ ra : ℕ, ra < 2^s ∧ a = 2^s * a' + ra :=
    ⟨a % 2^s, Nat.mod_lt _ (by positivity), by rw [ha]; exact (Nat.div_add_mod a (2^s)).symm⟩
  obtain ⟨rb, hrb, hB⟩ : ∃ rb : ℕ, rb < 2^s ∧ b = 2^s * b' + rb :=
    ⟨b % 2^s, Nat.mod_lt _ (by positivity), by rw [hb]; exact (Nat.div_add_mod b (2^s)).symm⟩
  have ha'b' : a' ≤ b' := by rw [ha, hb]; exact Nat.div_le_div_right hab
  have hbpos : (0:ℝ) < b := by
    have : 0 < b := by rw [hB]; positivity
    exact_mod_cast this
  have hb'pos : (0:ℝ) < b' := by exact_mod_cast hb0
  have hAr : (a:ℝ) = 2^s * a' + ra := by rw [hA]; push_cast; ring
  have hBr : (b:ℝ) = 2^s * b' + rb := by rw [hB]; push_cast; ring
  have hra' : (ra:ℝ) < 2^s := by exact_mod_cast hra
  have hrb' : (rb:ℝ) < 2^s := by exact_mod_cast hrb
  have hab' : (a':ℝ) ≤ b' := by exact_mod_cast ha'b'
  have key : (a:ℝ) / b - (a' : ℝ) / b' = ((ra:ℝ) * b' - a' * rb) / (b * b') := by
    field_simp; rw [hAr, hBr]; ring
  rw [key, abs_div, abs_of_pos (by positivity : (0:ℝ) < b * b'), div_lt_div_iff₀ (by positivity) hb'pos]
  have h1 : |(ra:ℝ) * b' - a' * rb| < 2^s * b' := by
    rw [abs_lt]; constructor
    · have : (a':ℝ) * rb < 2^s * b' := by
        calc (a':ℝ) * rb ≤ b' * rb := by gcongr
          _ < b' * 2^s := by gcongr
          _ = _ := by ring
      have : (0:ℝ) ≤ ra * b' := by positivity
      linarith
    · have : (ra:ℝ) * b' < 2^s * b' := by gcongr
      have : (0:ℝ) ≤ a' * rb := by positivity
      linarith
  have h0 : (0:ℝ) ≤ rb := by positivity
  have h2 : (2:ℝ)^s * b' ≤ b := by rw [hBr]; linarith
  calc |(ra:ℝ) * b' - a' * rb| * b' < (2^s * b') * b' := by gcongr
    _ ≤ 1 * (b * b') := by rw [one_mul]; exact mul_le_mul_of_nonneg_right h2 hb'pos.le

end F5P31

open F5P31 in
theorem solution :
    ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ a b k : ℕ, 0 < b → a ≤ b → 1 ≤ k →
      |(a : ℝ) / b - ((approxDivision w a b k).val.1 : ℝ) / (approxDivision w a b k).val.2|
          < 1 / 2 ^ k ∧
        0 ≤ (approxDivision w a b k).val.1 ∧
        (approxDivision w a b k).val.1 ≤ (approxDivision w a b k).val.2 ∧
        (approxDivision w a b k).val.2 < 2 ^ (k + 1) ∧
        0 < (approxDivision w a b k).val.2 ∧
        ((approxDivision w a b k).led.time : ℝ) ≤ K * k := by
  refine ⟨9, fun w _ a b k hb hab hk => ?_⟩
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  by_cases h : bitLen (b:ℤ) ≤ k + 1
  · obtain ⟨hv, ht⟩ := ad_small w a b k h
    rw [hv, ht]; dsimp only
    have hbl : b < 2 ^ (k+1) := by
      have : Nat.size b ≤ k + 1 := by simpa [bitLen] using h
      exact Nat.size_le.1 this
    refine ⟨by simp, by positivity, by exact_mod_cast hab, by exact_mod_cast hbl, by exact_mod_cast hb, ?_⟩
    push_cast; linarith
  · obtain ⟨hv, ht⟩ := ad_big w a b k h
    rw [hv, ht]
    set n := bitLen (b:ℤ) with hn
    have hn' : n = Nat.size b := by simp [hn, bitLen]
    set s := n - (k+1) with hs
    rw [fdiv_nat a s, fdiv_nat b s]; dsimp only
    have hbn : b < 2 ^ n := by rw [hn']; exact Nat.lt_size_self b
    have hbn1 : 2 ^ (n-1) ≤ b := by
      rw [hn']; apply Nat.lt_size.1; rw [← hn']; omega
    have hb'lo : 2 ^ k ≤ b / 2 ^ s := by
      rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
      calc 2 ^ (k + s) = 2 ^ (n-1) := by congr 1; omega
        _ ≤ b := hbn1
    have hb'hi : b / 2 ^ s < 2 ^ (k+1) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      calc b < 2 ^ n := hbn
        _ = 2 ^ (k + 1 + s) := by congr 1; omega
    have hab' : a / 2^s ≤ b / 2^s := Nat.div_le_div_right hab
    have hb0 : 0 < b / 2^s := lt_of_lt_of_le (by positivity) hb'lo
    refine ⟨?_, by positivity, by exact_mod_cast hab', by exact_mod_cast hb'hi, by exact_mod_cast hb0, ?_⟩
    · simp only [Int.cast_natCast]
      have he := err a b s (a / 2^s) (b / 2^s) rfl rfl hab hb0
      have hb'lo' : (2:ℝ)^k ≤ ((b / 2^s : ℕ) : ℝ) := by exact_mod_cast hb'lo
      calc _ < 1 / ((b / 2^s : ℕ) : ℝ) := by exact_mod_cast he
        _ ≤ 1 / 2^k := by gcongr
    · have l1 := limbs_le w (b / 2^s) (k+1) hb'hi
      have l2 := limbs_le w (a / 2^s) (k+1) (lt_of_le_of_lt hab' hb'hi)
      have : 1 + (limbs w ((b / 2^s : ℕ):ℤ) + 1 + (limbs w ((a / 2^s : ℕ):ℤ) + 1)) ≤ 9 * k := by omega
      exact_mod_cast this
