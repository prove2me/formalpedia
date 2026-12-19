-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_lehmer_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:45:48.140419+00:00
-- url     : https://prove2.me/submissions/225fcf54-511e-4376-857e-b1165a3a2ef5

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
import Theorems.hex_ae.hex_cc.Thm_PriorAgnosticAgg_RegGen_harmonic_arith_sandwich

universe u

namespace PriorAgnosticAgg
namespace Lehmer

/-- Lehmer means are nondecreasing in the exponent. -/
lemma mono {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hpq : p ≤ q) :
    (a ^ p + b ^ p) / (a ^ (p - 1) + b ^ (p - 1)) ≤ (a ^ q + b ^ q) / (a ^ (q - 1) + b ^ (q - 1)) := by
  have hr : 0 ≤ q - p := by linarith
  have ea1 : a ^ p = a ^ (p - 1) * a := by
    rw [← Real.rpow_add_one ha.ne']; congr 1; ring
  have eb1 : b ^ p = b ^ (p - 1) * b := by
    rw [← Real.rpow_add_one hb.ne']; congr 1; ring
  have ea2 : a ^ q = a ^ (p - 1) * a * a ^ (q - p) := by
    rw [← Real.rpow_add_one ha.ne', ← Real.rpow_add ha]; congr 1; ring
  have eb2 : b ^ q = b ^ (p - 1) * b * b ^ (q - p) := by
    rw [← Real.rpow_add_one hb.ne', ← Real.rpow_add hb]; congr 1; ring
  have ea3 : a ^ (q - 1) = a ^ (p - 1) * a ^ (q - p) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  have eb3 : b ^ (q - 1) = b ^ (p - 1) * b ^ (q - p) := by
    rw [← Real.rpow_add hb]; congr 1; ring
  rw [ea1, eb1, ea2, eb2, ea3, eb3]
  set A1 := a ^ (p - 1) with hA1
  set B1 := b ^ (p - 1) with hB1
  set Ar := a ^ (q - p) with hAr
  set Br := b ^ (q - p) with hBr
  have hA1p : 0 < A1 := Real.rpow_pos_of_pos ha _
  have hB1p : 0 < B1 := Real.rpow_pos_of_pos hb _
  have hArp : 0 < Ar := Real.rpow_pos_of_pos ha _
  have hBrp : 0 < Br := Real.rpow_pos_of_pos hb _
  have hprod : 0 ≤ (a - b) * (Ar - Br) := by
    rcases le_total a b with h | h
    · have : Ar ≤ Br := Real.rpow_le_rpow ha.le h hr
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : Br ≤ Ar := Real.rpow_le_rpow hb.le h hr
      exact mul_nonneg (by linarith) (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hA1p.le hB1p.le) hprod]

lemma diag {x p : ℝ} (hx : 0 < x) : (x ^ p + x ^ p) / (x ^ (p - 1) + x ^ (p - 1)) = x := by
  rw [Real.rpow_sub_one hx.ne']
  have : 0 < x ^ p := Real.rpow_pos_of_pos hx _
  field_simp

lemma at_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ (0:ℝ) + b ^ (0:ℝ)) / (a ^ ((0:ℝ) - 1) + b ^ ((0:ℝ) - 1)) = 2 * a * b / (a + b) := by
  rw [show (0:ℝ) - 1 = -1 by norm_num, Real.rpow_zero, Real.rpow_zero, Real.rpow_neg_one,
    Real.rpow_neg_one]
  field_simp
  ring

lemma at_one {a b : ℝ} :
    (a ^ (1:ℝ) + b ^ (1:ℝ)) / (a ^ ((1:ℝ) - 1) + b ^ ((1:ℝ) - 1)) = (a + b) / 2 := by
  rw [show (1:ℝ) - 1 = 0 by norm_num, Real.rpow_zero, Real.rpow_zero, Real.rpow_one, Real.rpow_one]
  norm_num

lemma at_neg_one :
    ((1/3:ℝ) ^ (-1:ℝ) + (2/3:ℝ) ^ (-1:ℝ)) / ((1/3:ℝ) ^ ((-1:ℝ) - 1) + (2/3:ℝ) ^ ((-1:ℝ) - 1))
      = 2 / 5 := by
  have e : (-1:ℝ) - 1 = -((2:ℕ):ℝ) := by norm_num
  rw [Real.rpow_neg_one, Real.rpow_neg_one, e, Real.rpow_neg (by norm_num),
    Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  norm_num

/-- coordination parity structure with an empty `HH` cell -/
lemma gt_of_vals (f : ℝ → ℝ → ℝ) (h1 : f (2/3) (2/3) = 2/3) (h2 : f (2/3) 0 = 2/3)
    (h3 : f 0 (2/3) = 2/3) : ((1 / 4 : ℝ) : EReal) < RegGen.{u} f := by
  have h := (RegGen_parity_ge.{u} f (1/2) (1/4) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)).2.2.2
  rw [show (1/2:ℝ) / (1/4 + 1/2) = 2/3 by norm_num, show (0:ℝ) / (1/4 + 0) = 0 by norm_num,
    h1, h2, h3] at h
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) h
  norm_num

/-- anti-coordination parity structure `(4,2,1)/9` -/
lemma gt_of_vals_anti (f : ℝ → ℝ → ℝ) (h1 : f (1/3) (1/3) = 1/3) (h2 : f (2/3) (2/3) = 2/3)
    (h3 : f (1/3) (2/3) ≤ 41/100) (h4 : f (2/3) (1/3) ≤ 41/100) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} f := by
  have h := (RegGen_parity_ge.{u} f (4/9) (2/9) (1/9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.1
  rw [show (2/9:ℝ) / (4/9 + 2/9) = 1/3 by norm_num, show (2/9:ℝ) / (1/9 + 2/9) = 2/3 by norm_num,
    h1, h2] at h
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) h
  have s1 : (59/100 : ℝ) ^ 2 ≤ (1 - f (1/3) (2/3)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have s2 : (59/100 : ℝ) ^ 2 ≤ (1 - f (2/3) (1/3)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith [s1, s2]

end Lehmer

/-- **Lehmer means on general structures.** With `L_p(x₁,x₂) = (x₁^p + x₂^p)/(x₁^{p-1} + x₂^{p-1})`
on `(0,1]²` and its continuous boundary values: minimax for `0 ≤ p ≤ 1`, not minimax for `p > 1` and
for `p ≤ -1`. -/
theorem RegGen_lehmer_mean_aux (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    (0 ≤ p → p ≤ 1 → RegGen.{u} L = ((1 / 4 : ℝ) : EReal)) ∧
    (1 < p → ((1 / 4 : ℝ) : EReal) < RegGen.{u} L) ∧
    (p ≤ -1 → ((1 / 4 : ℝ) : EReal) < RegGen.{u} L) := by
  intro L
  refine ⟨fun hp0 hp1 => ?_, fun hp => ?_, fun hp => ?_⟩
  · have hnp : ¬ 1 < p := not_lt.2 hp1
    refine RegGen_harmonic_arith_sandwich.{u}.1 L ?_ ?_
    · have hS : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd)
      have hM : Measurable fun z : ℝ × ℝ =>
          (z.1 ^ p + z.2 ^ p) / (z.1 ^ (p - 1) + z.2 ^ (p - 1)) := by fun_prop
      have hE : Measurable fun z : ℝ × ℝ =>
          if 1 < p then max z.1 z.2 else if p = 1 then (z.1 + z.2) / 2 else 0 := by
        by_cases h1 : 1 < p
        · simp only [if_pos h1]; fun_prop
        · simp only [if_neg h1]
          by_cases h2 : p = 1
          · simp only [if_pos h2]; fun_prop
          · simp only [if_neg h2]; fun_prop
      exact Measurable.ite hS hM hE
    · intro a ha b hb
      show 2 * a * b / (a + b) ≤ L a b ∧ L a b ≤ (a + b) / 2
      by_cases hpos : 0 < a ∧ 0 < b
      · have hL : L a b = (a ^ p + b ^ p) / (a ^ (p - 1) + b ^ (p - 1)) := by
          show (if 0 < a ∧ 0 < b then _ else _) = _; rw [if_pos hpos]
        rw [hL]
        constructor
        · rw [← Lehmer.at_zero hpos.1 hpos.2]; exact Lehmer.mono hpos.1 hpos.2 hp0
        · rw [← Lehmer.at_one (a := a) (b := b)]; exact Lehmer.mono hpos.1 hpos.2 hp1
      · have hab : a * b = 0 := by
          rcases not_and_or.1 hpos with h' | h'
          · rw [show a = 0 by linarith [ha.1, not_lt.1 h'], zero_mul]
          · rw [show b = 0 by linarith [hb.1, not_lt.1 h'], mul_zero]
        have hH : 2 * a * b / (a + b) = 0 := by rw [mul_assoc, hab, mul_zero, zero_div]
        have hL : L a b = if p = 1 then (a + b) / 2 else 0 := by
          show (if 0 < a ∧ 0 < b then _ else _) = _; rw [if_neg hpos, if_neg hnp]
        rw [hH, hL]
        split_ifs <;> constructor <;> linarith [ha.1, hb.1]
  · have hp0 : (0:ℝ) < 2/3 := by norm_num
    apply Lehmer.gt_of_vals
    · show (if 0 < (2/3:ℝ) ∧ 0 < (2/3:ℝ) then _ else _) = _
      rw [if_pos ⟨hp0, hp0⟩, Lehmer.diag hp0]
    · show (if 0 < (2/3:ℝ) ∧ 0 < (0:ℝ) then _ else _) = _
      rw [if_neg (by norm_num), if_pos hp]; norm_num
    · show (if 0 < (0:ℝ) ∧ 0 < (2/3:ℝ) then _ else _) = _
      rw [if_neg (by norm_num), if_pos hp]; norm_num
  · have h13 : (0:ℝ) < 1/3 := by norm_num
    have h23 : (0:ℝ) < 2/3 := by norm_num
    apply Lehmer.gt_of_vals_anti
    · show (if 0 < (1/3:ℝ) ∧ 0 < (1/3:ℝ) then _ else _) = _
      rw [if_pos ⟨h13, h13⟩, Lehmer.diag h13]
    · show (if 0 < (2/3:ℝ) ∧ 0 < (2/3:ℝ) then _ else _) = _
      rw [if_pos ⟨h23, h23⟩, Lehmer.diag h23]
    · show (if 0 < (1/3:ℝ) ∧ 0 < (2/3:ℝ) then _ else _) ≤ _
      rw [if_pos ⟨h13, h23⟩]
      have := Lehmer.mono h13 h23 hp
      rw [Lehmer.at_neg_one] at this
      linarith
    · show (if 0 < (2/3:ℝ) ∧ 0 < (1/3:ℝ) then _ else _) ≤ _
      rw [if_pos ⟨h23, h13⟩]
      have := Lehmer.mono h23 h13 hp
      have e : ((2/3:ℝ) ^ (-1:ℝ) + (1/3:ℝ) ^ (-1:ℝ)) / ((2/3:ℝ) ^ ((-1:ℝ) - 1) + (1/3:ℝ) ^ ((-1:ℝ) - 1))
          = 2 / 5 := by rw [add_comm, add_comm ((2/3:ℝ) ^ _)]; exact Lehmer.at_neg_one
      rw [e] at this
      linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    (0 ≤ p → p ≤ 1 → RegGen.{u} L = ((1 / 4 : ℝ) : EReal)) ∧
    (1 < p → ((1 / 4 : ℝ) : EReal) < RegGen.{u} L) ∧
    (p ≤ -1 → ((1 / 4 : ℝ) : EReal) < RegGen.{u} L) :=
  RegGen_lehmer_mean_aux.{u} p
