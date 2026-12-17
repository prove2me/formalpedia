-- Prove2me | solution 1 for Gadjev2026Hardy.hardy_strict
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T04:56:14.978753+00:00
-- url     : https://prove2.me/submissions/ccdbe5f2-baba-4ebe-921e-9a21079e86df

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

open Finset Real Filter

namespace P2MHardy

open Gadjev2026Hardy

/-- Hölder conjugacy of `p` and `q = p/(p-1)`. -/
lemma hpq {p : ℝ} (hp : 1 < p) : p.HolderConjugate (conjExp p) :=
  (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl

lemma q_gt {p : ℝ} (hp : 1 < p) : 1 < conjExp p := (hpq hp).symm.lt

lemma q_mul {p : ℝ} (hp : 1 < p) : (p - 1) * conjExp p = p := by
  have : p - 1 ≠ 0 := by linarith
  unfold conjExp
  field_simp

lemma p_div_q {p : ℝ} (hp : 1 < p) : p / conjExp p = p - 1 := by
  have h0 : conjExp p ≠ 0 := by have := q_gt hp; linarith
  rw [div_eq_iff h0]
  linarith [q_mul hp]

lemma inv_q {p : ℝ} (hp : 1 < p) : 1 / conjExp p = (p - 1) / p := by
  have h0 : conjExp p ≠ 0 := by have := q_gt hp; linarith
  have h1 : p ≠ 0 := by linarith
  unfold conjExp
  field_simp

/-- Young's inequality in the form `x y^(p-1) ≤ x^p/p + y^p/q`. -/
lemma young1 {p : ℝ} (hp : 1 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ^ (p - 1) ≤ x ^ p / p + y ^ p / conjExp p := by
  have h := Real.young_inequality_of_nonneg (a := x) (b := y ^ (p - 1)) hx
    (Real.rpow_nonneg hy _) (hpq hp)
  have e : (y ^ (p - 1)) ^ conjExp p = y ^ p := by
    rw [← Real.rpow_mul hy, q_mul hp]
  rw [e] at h
  exact h

/-- Weighted Young inequality. -/
lemma young_w {p : ℝ} (hp : 1 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ^ (p - 1) ≤ conjExp p ^ (p - 1) * x ^ p / p + y ^ p / conjExp p ^ 2 := by
  have hq := q_gt hp
  have hq0 : 0 < conjExp p := by linarith
  set q := conjExp p with hqdef
  set l : ℝ := q ^ (1 / q) with hl
  have hl0 : 0 < l := Real.rpow_pos_of_pos hq0 _
  have h := Real.young_inequality_of_nonneg (a := l * x) (b := y ^ (p - 1) / l)
    (by positivity) (div_nonneg (Real.rpow_nonneg hy _) hl0.le) (hpq hp)
  have e1 : (l * x) * (y ^ (p - 1) / l) = x * y ^ (p - 1) := by
    field_simp
  have e2 : (l * x) ^ p = q ^ (p - 1) * x ^ p := by
    rw [Real.mul_rpow hl0.le hx, hl, ← Real.rpow_mul hq0.le]
    congr 2
    have := p_div_q hp
    rw [← this]; ring
  have e3 : (y ^ (p - 1) / l) ^ q = y ^ p / q := by
    rw [Real.div_rpow (Real.rpow_nonneg hy _) hl0.le, ← Real.rpow_mul hy, q_mul hp, hl,
      ← Real.rpow_mul hq0.le]
    have : 1 / q * q = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [e1, e2, e3] at h
  calc x * y ^ (p - 1) ≤ q ^ (p - 1) * x ^ p / p + y ^ p / q / q := h
    _ = q ^ (p - 1) * x ^ p / p + y ^ p / q ^ 2 := by ring

/-- The averages. -/
noncomputable def A (a : ℕ → ℝ) (k : ℕ) : ℝ := (1 / (k : ℝ)) * ∑ j ∈ Icc 1 k, a j

lemma A_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (k : ℕ) : 0 ≤ A a k := by
  unfold A
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => ha j))

lemma nA {a : ℕ → ℝ} (k : ℕ) : (k : ℝ) * A a k = ∑ j ∈ Icc 1 k, a j := by
  unfold A
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (k : ℝ) ≠ 0 := by positivity
    field_simp

lemma step_a {a : ℕ → ℝ} (n : ℕ) :
    a (n + 1) = ((n : ℝ) + 1) * A a (n + 1) - (n : ℝ) * A a n := by
  have h1 := nA (a := a) (n + 1)
  have h2 := nA (a := a) n
  rw [Finset.sum_Icc_succ_top (by omega)] at h1
  push_cast at h1
  linarith

lemma rpow_self_mul {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) : x * x ^ (p - 1) = x ^ p := by
  have : x ^ p = x ^ (1 + (p - 1)) := by ring_nf
  rw [this, Real.rpow_add' hx (by linarith), Real.rpow_one]

/-- The telescoping lower bound. -/
lemma key {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    ((p - 1) / p) * ∑ k ∈ Icc 1 n, (A a k) ^ p + ((n : ℝ) / p) * (A a n) ^ p ≤
      ∑ k ∈ Icc 1 n, a k * (A a k) ^ (p - 1) := by
  have hq := q_gt hp
  have hp0 : 0 < p := by linarith
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hAn := A_nonneg ha n
    have hAn1 := A_nonneg ha (n + 1)
    have y := young1 hp hAn hAn1
    have hinv := inv_q hp
    have hy' : A a n * A a (n + 1) ^ (p - 1) ≤
        A a n ^ p / p + (p - 1) / p * A a (n + 1) ^ p := by
      have : A a (n + 1) ^ p / conjExp p = (p - 1) / p * A a (n + 1) ^ p := by
        rw [← hinv]; ring
      linarith
    have hs := step_a (a := a) n
    have hr := rpow_self_mul hp hAn1
    have e : a (n + 1) * A a (n + 1) ^ (p - 1) =
        ((n : ℝ) + 1) * A a (n + 1) ^ p - (n : ℝ) * (A a n * A a (n + 1) ^ (p - 1)) := by
      rw [hs]
      have : A a (n + 1) ^ p = A a (n + 1) * A a (n + 1) ^ (p - 1) := hr.symm
      rw [this]
      ring
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have := mul_le_mul_of_nonneg_left hy' hn0
    push_cast
    have h3 : (((n : ℝ) + 1) / p) * A a (n + 1) ^ p + (p - 1) / p * A a (n + 1) ^ p
        ≤ a (n + 1) * A a (n + 1) ^ (p - 1) + (n : ℝ) / p * A a n ^ p := by
      have hid : ((n : ℝ) + 1) * A a (n + 1) ^ p - (n : ℝ) * (A a n * A a (n + 1) ^ (p - 1))
          + (n : ℝ) / p * A a n ^ p
          - ((((n : ℝ) + 1) / p) * A a (n + 1) ^ p + (p - 1) / p * A a (n + 1) ^ p)
          = (n : ℝ) * (A a n ^ p / p + (p - 1) / p * A a (n + 1) ^ p
              - A a n * A a (n + 1) ^ (p - 1)) := by
        field_simp
        ring
      have hnn : 0 ≤ (n : ℝ) * (A a n ^ p / p + (p - 1) / p * A a (n + 1) ^ p
              - A a n * A a (n + 1) ^ (p - 1)) :=
        mul_nonneg hn0 (sub_nonneg.2 hy')
      rw [e]
      linarith [hid, hnn]
    nlinarith [ih, h3]

/-- `∑ x_j^p ≤ (∑ x_j)^p`. -/
lemma sum_rpow_le {p : ℝ} (hp : 1 < p) (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ j ∈ s, x j ^ p ≤ (∑ j ∈ s, x j) ^ p := by
  set t := ∑ j ∈ s, x j with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg (fun j _ => hx j)
  have h1 : ∀ j ∈ s, x j ^ p ≤ x j * t ^ (p - 1) := by
    intro j hj
    have hxt : x j ≤ t := Finset.single_le_sum (fun i _ => hx i) hj
    rw [← rpow_self_mul hp (hx j)]
    have : x j ^ (p - 1) ≤ t ^ (p - 1) :=
      Real.rpow_le_rpow (hx j) hxt (by linarith)
    exact mul_le_mul_of_nonneg_left this (hx j)
  calc ∑ j ∈ s, x j ^ p ≤ ∑ j ∈ s, x j * t ^ (p - 1) := Finset.sum_le_sum h1
    _ = t * t ^ (p - 1) := by rw [← Finset.sum_mul]
    _ = t ^ p := rpow_self_mul hp ht0

/-- The quantitative Hardy inequality. -/
lemma hardy_quant {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ) (hn : 1 ≤ n) :
    hardyLHS p n a ≤
      (conjExp p ^ p - conjExp p * (n : ℝ) / (n : ℝ) ^ p) * powSum p n a := by
  have hq := q_gt hp
  have hq0 : 0 < conjExp p := by linarith
  have hp0 : 0 < p := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set q := conjExp p with hqdef
  set T := hardyLHS p n a with hT
  set S := powSum p n a with hS
  have hTe : T = ∑ k ∈ Icc 1 n, (A a k) ^ p := rfl
  have hSe : S = ∑ k ∈ Icc 1 n, (a k) ^ p := rfl
  have k1 := key hp ha n
  have hw : ∑ k ∈ Icc 1 n, a k * (A a k) ^ (p - 1) ≤
      ∑ k ∈ Icc 1 n, (q ^ (p - 1) * (a k) ^ p / p + (A a k) ^ p / q ^ 2) :=
    Finset.sum_le_sum (fun k _ => young_w hp (ha k) (A_nonneg ha k))
  have hw2 : ∑ k ∈ Icc 1 n, (q ^ (p - 1) * (a k) ^ p / p + (A a k) ^ p / q ^ 2)
      = q ^ (p - 1) * S / p + T / q ^ 2 := by
    rw [Finset.sum_add_distrib, hSe, hTe, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.mul_sum]
  -- lower bound on the last average
  have hAn := A_nonneg ha n
  have hlow : S ≤ (n : ℝ) ^ p * A a n ^ p := by
    have h1 := sum_rpow_le hp (Icc 1 n) a ha
    rw [← nA (a := a) n, Real.mul_rpow hnpos.le hAn] at h1
    rw [hSe]; exact h1
  have hc1 : (p - 1) / p = 1 / q := (inv_q hp).symm
  have hnp : (0 : ℝ) < (n : ℝ) ^ p := Real.rpow_pos_of_pos hnpos _
  have hp1 : p - 1 ≠ 0 := by linarith
  have e : 1 / q - 1 / q ^ 2 = (p - 1) / p ^ 2 := by
    rw [hqdef]; unfold conjExp; field_simp; ring
  have h0 := le_trans k1 hw
  rw [hw2, hc1, ← hTe] at h0
  have e2 : T * ((p - 1) / p ^ 2) = 1 / q * T - T / q ^ 2 := by
    rw [← e]; ring
  have hcomb : T * ((p - 1) / p ^ 2) + ((n : ℝ) / p) * A a n ^ p ≤ q ^ (p - 1) * S / p := by
    linarith
  have hfac : p * q * ((p - 1) / p ^ 2) = 1 := by
    have := q_mul hp
    field_simp
    nlinarith [this]
  have hqp : q ^ p = q * q ^ (p - 1) := (rpow_self_mul hp hq0.le).symm
  have hT2 : T ≤ q ^ p * S - q * (n : ℝ) * A a n ^ p := by
    have h5 : T = (p * q) * (T * ((p - 1) / p ^ 2)) := by
      calc T = T * (p * q * ((p - 1) / p ^ 2)) := by rw [hfac]; ring
        _ = _ := by ring
    have h6 : (p * q) * (T * ((p - 1) / p ^ 2)) ≤
        (p * q) * (q ^ (p - 1) * S / p - ((n : ℝ) / p) * A a n ^ p) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h7 : (p * q) * (q ^ (p - 1) * S / p - ((n : ℝ) / p) * A a n ^ p)
        = q ^ p * S - q * (n : ℝ) * A a n ^ p := by
      rw [hqp]; field_simp
    linarith
  have hA : S / (n : ℝ) ^ p ≤ A a n ^ p := by
    rw [div_le_iff₀ hnp]; linarith
  have h8 : q * (n : ℝ) * (S / (n : ℝ) ^ p) ≤ q * (n : ℝ) * A a n ^ p :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h9 : (q ^ p - q * (n : ℝ) / (n : ℝ) ^ p) * S = q ^ p * S - q * (n : ℝ) * (S / (n : ℝ) ^ p) := by
    ring
  rw [h9]
  linarith

end P2MHardy

open P2MHardy in
theorem solution {p : ℝ} (hp : 2 < p) {n : ℕ} (hn : 2 ≤ n) :
    Gadjev2026Hardy.dConst p n < (p / (p - 1)) ^ p := by
  have hp1 : 1 < p := by linarith
  have hq0 : 0 < Gadjev2026Hardy.conjExp p := by have := q_gt hp1; linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcq : Gadjev2026Hardy.conjExp p ^ p -
        Gadjev2026Hardy.conjExp p * (n : ℝ) / (n : ℝ) ^ p < Gadjev2026Hardy.conjExp p ^ p := by
    have : 0 < Gadjev2026Hardy.conjExp p * (n : ℝ) / (n : ℝ) ^ p := by positivity
    linarith
  have hmem : Gadjev2026Hardy.conjExp p ^ p -
        Gadjev2026Hardy.conjExp p * (n : ℝ) / (n : ℝ) ^ p ∈
        {d : ℝ | Gadjev2026Hardy.IsHardyConst p n d} :=
    fun a ha => hardy_quant hp1 ha n (by omega)
  show Gadjev2026Hardy.dConst p n < Gadjev2026Hardy.conjExp p ^ p
  unfold Gadjev2026Hardy.dConst
  by_cases hb : BddBelow {d : ℝ | Gadjev2026Hardy.IsHardyConst p n d}
  · exact lt_of_le_of_lt (csInf_le hb hmem) hcq
  · rw [Real.sInf_of_not_bddBelow hb]
    positivity
