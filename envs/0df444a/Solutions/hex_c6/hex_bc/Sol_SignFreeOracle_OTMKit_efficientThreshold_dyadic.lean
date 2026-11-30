-- Prove2me | solution 1 for SignFreeOracle.OTMKit.efficientThreshold_dyadic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:15:43.019456+00:00
-- url     : https://prove2.me/submissions/c9d10afd-6bfb-4e78-abac-4eac2140a8fc

import Definitions.hex_0f.hex_d7.Def_SignFreeOracle_Separation_StoqMA
import Theorems.hex_b8.hex_4b.Thm_SignFreeOracle_OTMKit_otm_of_poly

set_option autoImplicit false

namespace TKDyadic

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem sum_testBit (T N : ℕ) (h : N < 2 ^ T) :
    ∑ j ∈ Finset.range T, (if N.testBit j then (2:ℝ) ^ j else 0) = N := by
  induction T generalizing N with
  | zero => simp at h; subst h; simp
  | succ T ih =>
    rw [Finset.sum_range_succ']
    have h2 : N / 2 < 2 ^ T := by rw [pow_succ] at h; omega
    have e1 : ∑ j ∈ Finset.range T, (if N.testBit (j + 1) then (2:ℝ) ^ (j + 1) else 0) =
        2 * ∑ j ∈ Finset.range T, (if (N / 2).testBit j then (2:ℝ) ^ j else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Nat.testBit_div_two]
      split_ifs <;> ring
    rw [e1, ih (N / 2) h2, Nat.testBit_zero]
    have hN : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N 2).symm
    rw [hN]
    rcases Nat.mod_two_eq_zero_or_one N with h0 | h0 <;> simp [h0]

/-- The mantissa: `T` bits of `N`, most significant first. -/
def bitsMSB (T N : ℕ) : List Bool := (List.range T).map (fun i => N.testBit (T - 1 - i))

theorem dyadic_bits (E N : ℕ) (h : N < 2 ^ (2 * E)) :
    dyadic (false :: bitsMSB (2 * E) N) = (N : ℝ) / 2 ^ E := by
  unfold dyadic
  rw [List.headD_cons, List.tail_cons]
  simp only [Bool.false_eq_true, if_false, one_mul]
  have hl : (bitsMSB (2 * E) N).length = 2 * E := by simp [bitsMSB]
  rw [hl]
  have hE : ((2 * E : ℕ) : ℤ) / 2 = E := by push_cast; omega
  rw [hE]
  have hterm : ∀ i ∈ Finset.range (2 * E),
      (if (bitsMSB (2 * E) N).getD i false then (2:ℝ) ^ ((E : ℤ) - i - 1) else 0) =
      (fun j : ℕ => if N.testBit j then (2:ℝ) ^ ((j : ℤ) - E) else 0) (2 * E - 1 - i) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have hg : (bitsMSB (2 * E) N).getD i false = N.testBit (2 * E - 1 - i) := by
      simp [bitsMSB, List.getD_eq_getElem?_getD, hi]
    rw [hg]
    have : ((2 * E - 1 - i : ℕ) : ℤ) - E = (E : ℤ) - i - 1 := by omega
    simp only [this]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_reflect
    (fun j : ℕ => if N.testBit j then (2:ℝ) ^ ((j : ℤ) - E) else 0) (2 * E)]
  have hsplit : ∀ j ∈ Finset.range (2 * E),
      (if N.testBit j then (2:ℝ) ^ ((j : ℤ) - E) else 0) =
      (if N.testBit j then (2:ℝ) ^ j else 0) / 2 ^ E := by
    intro j _
    split_ifs
    · rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    · simp
  rw [Finset.sum_congr rfl hsplit, ← Finset.sum_div, sum_testBit _ _ h]

theorem tup_length (n k : ℕ) :
    (tup [List.replicate n true, List.replicate k true]).length = 2 * (n + k) + 4 := by
  simp [tup, List.length_flatMap]
  ring

end TKDyadic

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation in
theorem solution (a b : ℕ) :
    EfficientThreshold (fun _ => (a : ℝ) / 2 ^ b) := by
  classical
  let E := a + b
  let N := a * 2 ^ a
  let s0 : Str := false :: TKDyadic.bitsMSB (2 * E) N
  have hN : N < 2 ^ (2 * E) := by
    have h1 : a < 2 ^ a := Nat.lt_two_pow_self
    have : 2 ^ (2 * E) = 2 ^ a * 2 ^ a * 2 ^ (2 * b) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]
    have h3 : 1 ≤ 2 ^ (2 * b) := Nat.one_le_two_pow
    have h4 : a * 2 ^ a < 2 ^ a * 2 ^ a := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    calc a * 2 ^ a < 2 ^ a * 2 ^ a := h4
      _ = 2 ^ a * 2 ^ a * 1 := by ring
      _ ≤ 2 ^ a * 2 ^ a * 2 ^ (2 * b) := Nat.mul_le_mul_left _ h3
  have hval : dyadic s0 = (a : ℝ) / 2 ^ b := by
    rw [TKDyadic.dyadic_bits E N hN]
    simp only [N, E, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
  have hP : OAI.RationalHitting.StackLanguage.Poly
      (fun w : OAI.RationalHitting.StackLanguage.BitWord =>
        (⟨(fun _ : Str => s0) w.val⟩ : OAI.RationalHitting.StackLanguage.BitWord)) :=
    ⟨OAI.RationalHitting.StackLanguage.Procedure.const _ _ _⟩
  obtain ⟨M, p, h⟩ := SignFreeOracle.OTMKit.otm_of_poly (fun _ : Str => s0) hP
  refine ⟨M, p.comp (2 * Polynomial.X + 4), fun n k => ?_⟩
  have hev : (p.comp (2 * Polynomial.X + 4)).eval (n + k) =
      p.eval (tup [List.replicate n true, List.replicate k true]).length := by
    rw [TKDyadic.tup_length, Polynomial.eval_comp]
    simp
  rw [hev]
  obtain ⟨h1, h2⟩ := h (fun _ => false) (tup [List.replicate n true, List.replicate k true])
  refine ⟨h1, ?_⟩
  rw [h2, hval, sub_self, abs_zero]
  positivity
