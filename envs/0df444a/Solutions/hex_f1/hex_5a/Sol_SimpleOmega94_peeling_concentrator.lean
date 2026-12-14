-- Prove2me | solution 1 for SimpleOmega94.peeling_concentrator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:02:47.368485+00:00
-- url     : https://prove2.me/submissions/4f1a4850-1029-452e-b1c3-e31b16be219d

import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

set_option autoImplicit false

namespace SimpleOmega94.PeelingConcentrator

/-! ### Section 1: Elementary binomial and real inequalities for the union bound -/

private lemma choose_le_exp_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hdesc1 : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
    have h1 : k.factorial * n.choose k = n.descFactorial k :=
      (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
    exact_mod_cast h1.le.trans h2
  have hchoose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]
    exact hdesc1
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have h1 := Real.pow_div_factorial_le_exp (k : ℝ) (le_of_lt hk_pos) k
    have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rwa [h2] at h1
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ k := by positivity
  have hfac_ge : (k : ℝ) ^ k / (Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
    rw [div_le_iff₀ hexp_pos]
    have h := (div_le_iff₀ hfac_pos).mp hexp
    linarith only [h]
  have hstep :
      (n : ℝ) ^ k / (k.factorial : ℝ) ≤ (n : ℝ) ^ k / ((k : ℝ) ^ k / (Real.exp 1) ^ k) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
  have hrew : (n : ℝ) ^ k / ((k : ℝ) ^ k / (Real.exp 1) ^ k) =
      (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, mul_pow]
    field_simp [hk_pos.ne', hexp_pos.ne']
  exact le_trans hchoose_le (hstep.trans_eq hrew)

private lemma geom_quarter_sum_eq (s : ℕ) :
    ∑ k ∈ Finset.Icc 1 s, ((1 / 4 : ℝ) ^ k) = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ s) := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : s + 1 ∉ Finset.Icc 1 s := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih, pow_succ]
    ring

private lemma geom_quarter_sum_lt_one (s : ℕ) :
    ∑ k ∈ Finset.Icc 1 s, ((1 / 4 : ℝ) ^ k) < 1 := by
  rw [geom_quarter_sum_eq]
  have hpow : (0 : ℝ) < (1 / 4 : ℝ) ^ s := by positivity
  linarith only [hpow]

private lemma clog_32_ge_five (α : ℕ) (hα : 1 ≤ α) : 5 ≤ Nat.clog 2 (32 * α) := by
  by_contra hlt
  have hle : Nat.clog 2 (32 * α) ≤ 4 := by omega
  have h1 : 32 * α ≤ 2 ^ Nat.clog 2 (32 * α) := Nat.le_pow_clog (by norm_num) (32 * α)
  have h2 : 2 ^ Nat.clog 2 (32 * α) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hle
  omega

private lemma union_bound_term_le (s α L k : ℕ)
    (hs : 1 ≤ s) (hα : 1 ≤ α) (hL : L ≤ 2 * α * s) (hk1 : 1 ≤ k) (hks : k ≤ s) :
    let d : ℕ := 2 * Nat.clog 2 (32 * α)
    let R : ℕ := 128 * d * s
    let t : ℕ := (3 * d * k) / 4
    (L.choose k : ℝ) * (R.choose t : ℝ) * ((t : ℝ) / (R : ℝ)) ^ (d * k) ≤
      (1 / 4 : ℝ) ^ k := by
  intro d R t
  set m : ℕ := Nat.clog 2 (32 * α)
  have hm5 : 5 ≤ m := clog_32_ge_five α hα
  have hd10 : 10 ≤ d := by dsimp only [d]; omega
  have hpow_m : 32 * α ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) (32 * α)
  have ht1 : 1 ≤ t := by
    dsimp only [t]
    have : 30 ≤ 3 * d * k := by nlinarith only [hd10, hk1]
    omega
  have h3dk : 3 * d * k = 3 * (d * k) := by ring
  have h4t_le : 4 * t ≤ 3 * d * k := Nat.mul_div_le (3 * d * k) 4
  have ht_le_dk : t ≤ d * k := by omega
  have hdk_sub : d * k ≤ 4 * (d * k - t) := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    dsimp only [R]; push_cast; positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
  set e : ℝ := Real.exp 1
  have he_ge1 : (1 : ℝ) ≤ e := Real.one_le_exp (by norm_num)
  have he_lt : e < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < e := Real.exp_pos 1
  -- Step 1: Bound `L.choose k` and `R.choose t`.
  have hLk : (L.choose k : ℝ) ≤ (2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ k := by
    refine le_trans (choose_le_exp_pow L k hk1) ?_
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have hLR : (L : ℝ) ≤ 2 * (α : ℝ) * (s : ℝ) := by exact_mod_cast hL
    have hnum : e * (L : ℝ) ≤ 2 * e * (α : ℝ) * (s : ℝ) := by
      nlinarith only [hLR, he_pos]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hk_pos)
  have hRt : (R.choose t : ℝ) * ((t : ℝ) / (R : ℝ)) ^ (d * k) ≤
      e ^ t * ((t : ℝ) / (R : ℝ)) ^ (d * k - t) := by
    have h1 := choose_le_exp_pow R t ht1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((t : ℝ) / (R : ℝ)) ^ (d * k))
    refine le_trans h2 (le_of_eq ?_)
    have hsplit : d * k = t + (d * k - t) := (Nat.add_sub_of_le ht_le_dk).symm
    conv_lhs => rw [hsplit, pow_add]
    rw [div_pow, mul_pow, div_pow]
    dsimp only [e]
    field_simp [ht_pos.ne', hR_pos.ne']
  -- Step 2: Bound `t / R ≤ (3 / 512) * (k / s) ≤ 1`.
  have htR_le : (t : ℝ) / (R : ℝ) ≤ (3 / 512 : ℝ) * ((k : ℝ) / (s : ℝ)) := by
    have h4tR : (4 : ℝ) * (t : ℝ) ≤ 3 * (d : ℝ) * (k : ℝ) := by exact_mod_cast h4t_le
    have hR_eq : (R : ℝ) = 128 * (d : ℝ) * (s : ℝ) := by dsimp only [R]; push_cast; ring
    rw [hR_eq, div_le_iff₀ (by positivity : (0 : ℝ) < 128 * (d : ℝ) * (s : ℝ))]
    have hcalc : (3 / 512 : ℝ) * ((k : ℝ) / (s : ℝ)) * (128 * (d : ℝ) * (s : ℝ)) =
        (3 / 4 : ℝ) * (d : ℝ) * (k : ℝ) := by
      field_simp [hs_pos.ne']
      ring
    rw [hcalc]
    linarith only [h4tR]
  have hks_le1 : (k : ℝ) / (s : ℝ) ≤ 1 := by
    rw [div_le_one hs_pos]
    exact_mod_cast hks
  have htR_le1 : (t : ℝ) / (R : ℝ) ≤ 1 := by
    have : (3 / 512 : ℝ) * ((k : ℝ) / (s : ℝ)) ≤ 1 := by nlinarith only [hks_le1]
    linarith only [htR_le, this]
  -- Step 3: Raise LHS to the 4th power to avoid fractional exponents.
  set LHS : ℝ := (L.choose k : ℝ) * (R.choose t : ℝ) * ((t : ℝ) / (R : ℝ)) ^ (d * k)
  have hLHS_nonneg : 0 ≤ LHS := by positivity
  have hLHS_le :
      LHS ≤ (2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ k *
        (e ^ t * ((t : ℝ) / (R : ℝ)) ^ (d * k - t)) := by
    dsimp only [LHS]
    rw [mul_assoc]
    exact mul_le_mul hLk hRt (by positivity) (by positivity)
  have hLHS4 :
      LHS ^ 4 ≤
        ((2 * e * (α : ℝ)) ^ 4 * ((3 * e ^ 3 / 512 : ℝ) ^ d) *
          (((k : ℝ) / (s : ℝ)) ^ (d - 4))) ^ k := by
    have hstep1 :
        LHS ^ 4 ≤
          ((2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ k *
            (e ^ t * ((t : ℝ) / (R : ℝ)) ^ (d * k - t))) ^ 4 :=
      pow_le_pow_left₀ hLHS_nonneg hLHS_le 4
    have hrew1 :
        ((2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ k *
          (e ^ t * ((t : ℝ) / (R : ℝ)) ^ (d * k - t))) ^ 4 =
        (2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ (4 * k) *
          (e ^ (4 * t) * ((t : ℝ) / (R : ℝ)) ^ (4 * (d * k - t))) := by
      simp only [mul_pow, ← pow_mul]
      ring
    have he4t : e ^ (4 * t) ≤ e ^ (3 * d * k) :=
      pow_le_pow_right₀ he_ge1 h4t_le
    have htR4 : ((t : ℝ) / (R : ℝ)) ^ (4 * (d * k - t)) ≤ ((t : ℝ) / (R : ℝ)) ^ (d * k) :=
      pow_le_pow_of_le_one (by positivity) htR_le1 hdk_sub
    have htR_dk :
        ((t : ℝ) / (R : ℝ)) ^ (d * k) ≤ ((3 / 512 : ℝ) * ((k : ℝ) / (s : ℝ))) ^ (d * k) :=
      pow_le_pow_left₀ (by positivity) htR_le (d * k)
    have hstep2 :
        (2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ (4 * k) *
            (e ^ (4 * t) * ((t : ℝ) / (R : ℝ)) ^ (4 * (d * k - t))) ≤
          (2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ (4 * k) *
            (e ^ (3 * d * k) * ((3 / 512 : ℝ) * ((k : ℝ) / (s : ℝ))) ^ (d * k)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul he4t (le_trans htR4 htR_dk) (by positivity) (by positivity)
    have hrew2 :
        (2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ (4 * k) *
            (e ^ (3 * d * k) * ((3 / 512 : ℝ) * ((k : ℝ) / (s : ℝ))) ^ (d * k)) =
          ((2 * e * (α : ℝ)) ^ 4 * ((3 * e ^ 3 / 512 : ℝ) ^ d) *
            (((k : ℝ) / (s : ℝ)) ^ (d - 4))) ^ k := by
      have hd_eq : d = 4 + (d - 4) := by omega
      have hfactor :
          (2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ 4 *
              (e ^ (3 * d) * ((3 / 512 : ℝ) * ((k : ℝ) / (s : ℝ))) ^ d) =
            (2 * e * (α : ℝ)) ^ 4 * ((3 * e ^ 3 / 512 : ℝ) ^ d) *
              (((k : ℝ) / (s : ℝ)) ^ (d - 4)) := by
        have hks_cancel :
            ((s : ℝ) / (k : ℝ)) ^ 4 * ((k : ℝ) / (s : ℝ)) ^ d = ((k : ℝ) / (s : ℝ)) ^ (d - 4) := by
          conv_lhs => rw [hd_eq, pow_add]
          rw [← mul_assoc, ← mul_pow]
          have h1 : (s : ℝ) / (k : ℝ) * ((k : ℝ) / (s : ℝ)) = 1 := by
            field_simp [hs_pos.ne', hk_pos.ne']
          rw [h1, one_pow, one_mul]
        calc
          (2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ 4 *
              (e ^ (3 * d) * ((3 / 512 : ℝ) * ((k : ℝ) / (s : ℝ))) ^ d)
              = (2 * e * (α : ℝ)) ^ 4 * (e ^ 3 * (3 / 512 : ℝ)) ^ d *
                  (((s : ℝ) / (k : ℝ)) ^ 4 * ((k : ℝ) / (s : ℝ)) ^ d) := by
                have hdiv : 2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ) =
                    (2 * e * (α : ℝ)) * ((s : ℝ) / (k : ℝ)) := by ring
                rw [hdiv, mul_pow, mul_pow, pow_mul]
                ring
          _ = (2 * e * (α : ℝ)) ^ 4 * ((3 * e ^ 3 / 512 : ℝ) ^ d) *
                  (((k : ℝ) / (s : ℝ)) ^ (d - 4)) := by
                rw [hks_cancel]
                have : e ^ 3 * (3 / 512 : ℝ) = 3 * e ^ 3 / 512 := by ring
                rw [this]
      calc
        (2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ (4 * k) *
            (e ^ (3 * d * k) * ((3 / 512 : ℝ) * ((k : ℝ) / (s : ℝ))) ^ (d * k))
            = ((2 * e * (α : ℝ) * (s : ℝ) / (k : ℝ)) ^ 4 *
                (e ^ (3 * d) * ((3 / 512 : ℝ) * ((k : ℝ) / (s : ℝ))) ^ d)) ^ k := by
              simp only [mul_pow, ← pow_mul]
        _ = ((2 * e * (α : ℝ)) ^ 4 * ((3 * e ^ 3 / 512 : ℝ) ^ d) *
              (((k : ℝ) / (s : ℝ)) ^ (d - 4))) ^ k := by
              rw [hfactor]
    exact le_trans hstep1 (by rw [hrew1]; exact hstep2.trans_eq hrew2)
  -- Step 4: Bound the base inside `(·)^k` by `(1 / 4) ^ 4`.
  have hbase :
      (2 * e * (α : ℝ)) ^ 4 * ((3 * e ^ 3 / 512 : ℝ) ^ d) * (((k : ℝ) / (s : ℝ)) ^ (d - 4)) ≤
        (1 / 4 : ℝ) ^ 4 := by
    have h2e : 2 * e * (α : ℝ) ≤ 8 * (α : ℝ) := by nlinarith only [he_lt, hα_pos]
    have h3e3 : 3 * e ^ 3 / 512 ≤ (1 / 4 : ℝ) := by
      have he2 : e ^ 2 < 2.7182818286 ^ 2 := by nlinarith only [he_lt, he_pos]
      have he3 : e ^ 3 < 2.7182818286 ^ 3 := by nlinarith only [he2, he_lt, he_pos]
      linarith only [he3]
    have hpow_d : (3 * e ^ 3 / 512 : ℝ) ^ d ≤ (1 / 4 : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) h3e3 d
    have hquarter_d : (1 / 4 : ℝ) ^ d ≤ ((32 * (α : ℝ))⁻¹) ^ 4 := by
      have hdm : (1 / 4 : ℝ) ^ d = ((2 ^ m : ℝ)⁻¹) ^ 4 := by
        dsimp only [d]
        have h1 : (1 / 4 : ℝ) ^ (2 * m) = ((1 / 2 : ℝ) ^ 2) ^ (2 * m) := by norm_num
        rw [h1, ← pow_mul, show 2 * (2 * m) = m * 4 by ring, pow_mul, one_div, inv_pow]
      rw [hdm]
      refine pow_le_pow_left₀ (by positivity) ?_ 4
      have hpow_mR : (32 * (α : ℝ)) ≤ (2 ^ m : ℝ) := by exact_mod_cast hpow_m
      exact inv_anti₀ (by positivity) hpow_mR
    have hks_pow : ((k : ℝ) / (s : ℝ)) ^ (d - 4) ≤ 1 :=
      pow_le_one₀ (by positivity) hks_le1
    have hprod1 :
        (2 * e * (α : ℝ)) ^ 4 * ((3 * e ^ 3 / 512 : ℝ) ^ d) ≤
          (8 * (α : ℝ)) ^ 4 * ((32 * (α : ℝ))⁻¹) ^ 4 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h2e 4) (le_trans hpow_d hquarter_d)
        (by positivity) (by positivity)
    have hprod2 : (8 * (α : ℝ)) ^ 4 * ((32 * (α : ℝ))⁻¹) ^ 4 = (1 / 4 : ℝ) ^ 4 := by
      rw [← mul_pow]
      congr 1
      field_simp [hα_pos.ne']
      norm_num
    have hprod : (2 * e * (α : ℝ)) ^ 4 * ((3 * e ^ 3 / 512 : ℝ) ^ d) ≤ (1 / 4 : ℝ) ^ 4 :=
      hprod1.trans_eq hprod2
    nlinarith only [hprod, hks_pow, show (0 : ℝ) ≤ (2 * e * (α : ℝ)) ^ 4 * ((3 * e ^ 3 / 512 : ℝ) ^ d) by positivity]
  have hpow4_le : LHS ^ 4 ≤ ((1 / 4 : ℝ) ^ k) ^ 4 := by
    refine le_trans hLHS4 ?_
    have h1 := pow_le_pow_left₀ (by positivity) hbase k
    simpa [← pow_mul, mul_comm] using h1
  exact (pow_le_pow_iff_left₀ hLHS_nonneg (by positivity) (by norm_num : 4 ≠ 0)).mp hpow4_le

/-! ### Section 2: Finite counting existence of one-stage expander -/

private lemma card_maps_into_subset (L d R : ℕ)
    (S : Finset (Fin L)) (T : Finset (Fin R)) :
    (Finset.univ.filter (fun f : Fin L → Fin d → Fin R =>
      ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T)).card =
      T.card ^ (d * S.card) * R ^ (d * (L - S.card)) := by
  let P := {f : Fin L → Fin d → Fin R // ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T}
  let Q := (({u : Fin L // u ∈ S} → Fin d → {v : Fin R // v ∈ T}) ×
    ({u : Fin L // u ∉ S} → Fin d → Fin R))
  let e : P ≃ Q :=
    { toFun := fun ⟨f, hf⟩ =>
        (fun u j => ⟨f u.1 j, hf u.1 u.2 j⟩, fun u j => f u.1 j)
      invFun := fun ⟨g, h⟩ =>
        ⟨fun u j => if hu : u ∈ S then (g ⟨u, hu⟩ j).1 else h ⟨u, hu⟩ j,
         fun u hu j => by simp only [hu, ↓reduceDIte]; exact (g ⟨u, hu⟩ j).2⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext u j
        by_cases hu : u ∈ S <;> simp [hu]
      right_inv := fun ⟨g, h⟩ => by
        ext ⟨u, hu⟩ j <;> simp [hu] }
  have h1 : (Finset.univ.filter (fun f : Fin L → Fin d → Fin R =>
      ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T)).card = Fintype.card P := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_prod]
  have hcard1 : Fintype.card ({u : Fin L // u ∈ S} → Fin d → {v : Fin R // v ∈ T}) =
      T.card ^ (d * S.card) := by
    simp [Fintype.card_coe, ← pow_mul]
  have hcard2 : Fintype.card ({u : Fin L // u ∉ S} → Fin d → Fin R) =
      R ^ (d * (L - S.card)) := by
    have hcomp : Fintype.card {u : Fin L // u ∉ S} = L - S.card := by
      have h := Fintype.card_subtype_compl (fun u : Fin L => u ∈ S)
      simp only [Fintype.card_coe, Fintype.card_fin] at h
      exact h
    simp [hcomp, ← pow_mul]
  rw [hcard1, hcard2]

private lemma exists_neighbor_expander (s α L : ℕ)
    (hs : 1 ≤ s) (hα : 1 ≤ α) (hL : L ≤ 2 * α * s) :
    let d : ℕ := 2 * Nat.clog 2 (32 * α)
    let R : ℕ := 128 * d * s
    ∃ adj : Fin L → Finset (Fin R),
      (∀ u : Fin L, (adj u).card ≤ d) ∧
      (∀ S : Finset (Fin L), S.Nonempty → S.card ≤ s →
        (3 * d * S.card) / 4 < (S.biUnion adj).card) := by
  classical
  intro d R
  have hd10 : 10 ≤ d := by
    have := clog_32_ge_five α hα
    dsimp only [d]; omega
  have hR_pos : 0 < R := by dsimp only [R]; nlinarith only [hd10, hs]
  let adjOf : (Fin L → Fin d → Fin R) → Fin L → Finset (Fin R) :=
    fun f u => Finset.univ.image (f u)
  let Bad : Finset (Fin L → Fin d → Fin R) :=
    Finset.univ.filter (fun f =>
      ∃ S : Finset (Fin L), S.Nonempty ∧ S.card ≤ s ∧
        (S.biUnion (adjOf f)).card ≤ (3 * d * S.card) / 4)
  -- Cover `Bad` by the union over `k`, `S`, `T`.
  let cover : Finset (Fin L → Fin d → Fin R) :=
    (Finset.Icc 1 s).biUnion fun k =>
      (Finset.powersetCard k (Finset.univ : Finset (Fin L))).biUnion fun S =>
        (Finset.powersetCard ((3 * d * k) / 4) (Finset.univ : Finset (Fin R))).biUnion fun T =>
          Finset.univ.filter (fun f : Fin L → Fin d → Fin R =>
            ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T)
  have hBad_sub : Bad ⊆ cover := by
    intro f hf
    obtain ⟨S, hSne, hScard, hNle⟩ := (Finset.mem_filter.mp hf).2
    set k := S.card
    have hk_mem : k ∈ Finset.Icc 1 s :=
      Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hSne, hScard⟩
    have ht_le_R : (3 * d * k) / 4 ≤ Fintype.card (Fin R) := by
      rw [Fintype.card_fin]
      dsimp only [R]
      have : 3 * d * k ≤ 4 * (128 * d * s) := by nlinarith only [hScard, hd10]
      omega
    obtain ⟨T, hSub, hTcard⟩ := Finset.exists_superset_card_eq hNle ht_le_R
    rw [Finset.mem_biUnion]
    refine ⟨k, hk_mem, Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu j => ?_⟩⟩⟩⟩
    exact hSub (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
  -- Bound `Bad.card` via `cover.card`.
  have hBad_card :
      (Bad.card : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 s,
          (L.choose k : ℝ) * (R.choose ((3 * d * k) / 4) : ℝ) *
            (((3 * d * k) / 4 : ℕ) : ℝ) ^ (d * k) * (R : ℝ) ^ (d * (L - k)) := by
    have hnat :
        Bad.card ≤
          ∑ k ∈ Finset.Icc 1 s,
            L.choose k * R.choose ((3 * d * k) / 4) *
              ((3 * d * k) / 4) ^ (d * k) * R ^ (d * (L - k)) := by
      calc
        Bad.card ≤ cover.card := Finset.card_le_card hBad_sub
        _ ≤ ∑ k ∈ Finset.Icc 1 s,
              ((Finset.powersetCard k (Finset.univ : Finset (Fin L))).biUnion fun S =>
                (Finset.powersetCard ((3 * d * k) / 4) (Finset.univ : Finset (Fin R))).biUnion fun T =>
                  Finset.univ.filter (fun f : Fin L → Fin d → Fin R =>
                    ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T)).card := Finset.card_biUnion_le
        _ ≤ ∑ k ∈ Finset.Icc 1 s,
              L.choose k * R.choose ((3 * d * k) / 4) *
                ((3 * d * k) / 4) ^ (d * k) * R ^ (d * (L - k)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              calc
                ((Finset.powersetCard k (Finset.univ : Finset (Fin L))).biUnion fun S =>
                  (Finset.powersetCard ((3 * d * k) / 4) (Finset.univ : Finset (Fin R))).biUnion fun T =>
                    Finset.univ.filter (fun f : Fin L → Fin d → Fin R =>
                      ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T)).card
                    ≤ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin L)),
                        ((Finset.powersetCard ((3 * d * k) / 4) (Finset.univ : Finset (Fin R))).biUnion fun T =>
                          Finset.univ.filter (fun f : Fin L → Fin d → Fin R =>
                            ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T)).card := Finset.card_biUnion_le
                _ ≤ ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin L)),
                        R.choose ((3 * d * k) / 4) *
                          (((3 * d * k) / 4) ^ (d * k) * R ^ (d * (L - k))) := by
                      refine Finset.sum_le_sum fun S hS => ?_
                      have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
                      calc
                        ((Finset.powersetCard ((3 * d * k) / 4) (Finset.univ : Finset (Fin R))).biUnion fun T =>
                          Finset.univ.filter (fun f : Fin L → Fin d → Fin R =>
                            ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T)).card
                            ≤ ∑ T ∈ Finset.powersetCard ((3 * d * k) / 4) (Finset.univ : Finset (Fin R)),
                                (Finset.univ.filter (fun f : Fin L → Fin d → Fin R =>
                                  ∀ u ∈ S, ∀ j : Fin d, f u j ∈ T)).card := Finset.card_biUnion_le
                        _ = ∑ _T ∈ Finset.powersetCard ((3 * d * k) / 4) (Finset.univ : Finset (Fin R)),
                                (((3 * d * k) / 4) ^ (d * k) * R ^ (d * (L - k))) := by
                              refine Finset.sum_congr rfl fun T hT => ?_
                              have hTc : T.card = (3 * d * k) / 4 := (Finset.mem_powersetCard.mp hT).2
                              rw [card_maps_into_subset, hSc, hTc]
                        _ = R.choose ((3 * d * k) / 4) *
                              (((3 * d * k) / 4) ^ (d * k) * R ^ (d * (L - k))) := by
                              simp [Finset.card_powersetCard]
                _ = L.choose k * R.choose ((3 * d * k) / 4) *
                      ((3 * d * k) / 4) ^ (d * k) * R ^ (d * (L - k)) := by
                      simp [Finset.card_powersetCard, mul_assoc]
    exact_mod_cast hnat
  -- Show `(Bad.card : ℝ) < (R : ℝ) ^ (d * L)`.
  have hRpow_pos : (0 : ℝ) < (R : ℝ) ^ (d * L) := by
    have : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
    positivity
  have hBad_lt : (Bad.card : ℝ) < (R : ℝ) ^ (d * L) := by
    have hdiv : (Bad.card : ℝ) / (R : ℝ) ^ (d * L) < 1 := by
      calc
        (Bad.card : ℝ) / (R : ℝ) ^ (d * L)
            ≤ (∑ k ∈ Finset.Icc 1 s,
                (L.choose k : ℝ) * (R.choose ((3 * d * k) / 4) : ℝ) *
                  (((3 * d * k) / 4 : ℕ) : ℝ) ^ (d * k) * (R : ℝ) ^ (d * (L - k))) /
                (R : ℝ) ^ (d * L) :=
              div_le_div_of_nonneg_right hBad_card (le_of_lt hRpow_pos)
        _ = ∑ k ∈ Finset.Icc 1 s,
              (L.choose k : ℝ) * (R.choose ((3 * d * k) / 4) : ℝ) *
                ((((3 * d * k) / 4 : ℕ) : ℝ) / (R : ℝ)) ^ (d * k) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hkL : k ≤ L
              · have hpow_split : (R : ℝ) ^ (d * L) = (R : ℝ) ^ (d * k) * (R : ℝ) ^ (d * (L - k)) := by
                  rw [← pow_add, ← mul_add, Nat.add_sub_of_le hkL]
                rw [hpow_split, div_pow]
                have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
                field_simp [hR_ne]
              · have h0 : L.choose k = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hkL)
                simp [h0]
        _ ≤ ∑ k ∈ Finset.Icc 1 s, ((1 / 4 : ℝ) ^ k) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk' := Finset.mem_Icc.mp hk
              exact union_bound_term_le s α L k hs hα hL hk'.1 hk'.2
        _ < 1 := geom_quarter_sum_lt_one s
    rwa [div_lt_one hRpow_pos] at hdiv
  have hcard_univ : (Finset.univ : Finset (Fin L → Fin d → Fin R)).card = R ^ (d * L) := by
    rw [Finset.card_univ]
    simp [← pow_mul]
  have hBad_lt_univ : Bad.card < (Finset.univ : Finset (Fin L → Fin d → Fin R)).card := by
    rw [hcard_univ]
    exact_mod_cast hBad_lt
  have hne : ((Finset.univ : Finset (Fin L → Fin d → Fin R)) \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    have hsub : (Finset.univ : Finset (Fin L → Fin d → Fin R)) ⊆ Bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hEmpty
    have := Finset.card_le_card hsub
    omega
  obtain ⟨f, hf⟩ := hne
  have hf_not_bad : f ∉ Bad := (Finset.mem_sdiff.mp hf).2
  refine ⟨adjOf f, ?_, ?_⟩
  · intro u
    exact le_trans Finset.card_image_le (by simp)
  · intro S hSne hScard
    by_contra hle
    push Not at hle
    exact hf_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨S, hSne, hScard, hle⟩⟩)

/-! ### Section 3: Unique-neighbor expansion and canonical greedy peeling -/

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  simpa only [Finset.card_eq_sum_ones] using
    Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

private lemma unique_neighbors_of_expander {L R d : ℕ}
    (adj : Fin L → Finset (Fin R)) (hdeg : ∀ u : Fin L, (adj u).card ≤ d)
    (S : Finset (Fin L)) (hN : (3 * d * S.card) / 4 < (S.biUnion adj).card) :
    (d * S.card) / 2 <
      ((Finset.univ : Finset (Fin R)).filter
        (fun v => (S.filter (fun u => v ∈ adj u)).card = 1)).card ∧
    S.card / 2 <
      (S.filter (fun u =>
        ((adj u).filter (fun v => (S.filter (fun w => v ∈ adj w)).card = 1)).Nonempty)).card := by
  let N : Finset (Fin R) := S.biUnion adj
  let degS : Fin R → ℕ := fun v => (S.filter (fun u => v ∈ adj u)).card
  let U : Finset (Fin R) := Finset.univ.filter (fun v => degS v = 1)
  have hU_eq : U = N.filter (fun v => degS v = 1) := by
    ext v
    simp only [U, N, degS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      iff_and_self]
    intro h1
    have hne : (S.filter (fun u => v ∈ adj u)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  -- Double counting: `∑ v ∈ N, degS v = ∑ u ∈ S, (adj u).card ≤ d * S.card`.
  have hsum_deg : ∑ v ∈ N, degS v ≤ d * S.card := by
    have hdouble : ∑ v ∈ N, degS v = ∑ u ∈ S, (adj u).card := by
      calc
        ∑ v ∈ N, degS v
            = ∑ v ∈ N, ∑ u ∈ S, if v ∈ adj u then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => by
                dsimp only [degS]
                rw [Finset.card_filter]
        _ = ∑ u ∈ S, ∑ v ∈ N, if v ∈ adj u then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ S, (adj u).card := by
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [← Finset.card_filter]
              congr 1
              ext v
              simp only [Finset.mem_filter, N, Finset.mem_biUnion, and_iff_right_iff_imp]
              intro hv
              exact ⟨u, hu, hv⟩
    rw [hdouble]
    calc
      ∑ u ∈ S, (adj u).card ≤ ∑ _u ∈ S, d := Finset.sum_le_sum fun u _ => hdeg u
      _ = S.card * d := by simp
      _ = d * S.card := mul_comm _ _
  -- Lower bound `∑ v ∈ N, degS v ≥ U.card + 2 * (N.card - U.card) = 2 * N.card - U.card`.
  let N2 : Finset (Fin R) := N.filter (fun v => ¬ degS v = 1)
  have hNsplit : U.card + N2.card = N.card := by
    rw [hU_eq]
    exact card_filter_add_not N (fun v => degS v = 1)
  have hsum_lb : U.card + 2 * N2.card ≤ ∑ v ∈ N, degS v := by
    rw [← Finset.sum_filter_add_sum_filter_not N (fun v => degS v = 1)]
    have h1 : ∑ v ∈ N.filter (fun v => degS v = 1), degS v = U.card := by
      rw [← hU_eq]
      calc
        ∑ v ∈ U, degS v = ∑ _v ∈ U, 1 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = U.card := by simp
    have h2 : 2 * N2.card ≤ ∑ v ∈ N2, degS v := by
      calc
        2 * N2.card = ∑ _v ∈ N2, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ N2, degS v := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvN : v ∈ N := (Finset.mem_filter.mp hv).1
              have hne1 : degS v ≠ 1 := (Finset.mem_filter.mp hv).2
              obtain ⟨u, huS, hvu⟩ := Finset.mem_biUnion.mp hvN
              have hge1 : 1 ≤ degS v :=
                Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, hvu⟩⟩
              omega
    rw [h1]
    exact Nat.add_le_add_left h2 U.card
  have h3dS : 3 * d * S.card = 3 * (d * S.card) := by ring
  have hN_gt : (3 * d * S.card) / 4 < N.card := hN
  have h4N : 3 * (d * S.card) + 1 ≤ 4 * N.card := by omega
  have h2U : d * S.card + 1 ≤ 2 * U.card := by omega
  have hU_gt : (d * S.card) / 2 < U.card := by omega
  -- Second inequality: bound `U.card ≤ d * M.card`.
  let M : Finset (Fin L) :=
    S.filter (fun u => ((adj u).filter (fun v => degS v = 1)).Nonempty)
  have hU_sub : U ⊆ M.biUnion adj := by
    intro v hv
    have hv1 : degS v = 1 := (Finset.mem_filter.mp hv).2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < degS v)
    have huS : u ∈ S := (Finset.mem_filter.mp hu).1
    have hvu : v ∈ adj u := (Finset.mem_filter.mp hu).2
    have huM : u ∈ M :=
      Finset.mem_filter.mpr ⟨huS, ⟨v, Finset.mem_filter.mpr ⟨hvu, hv1⟩⟩⟩
    exact Finset.mem_biUnion.mpr ⟨u, huM, hvu⟩
  have hU_le_Md : U.card ≤ d * M.card := by
    calc
      U.card ≤ (M.biUnion adj).card := Finset.card_le_card hU_sub
      _ ≤ ∑ u ∈ M, (adj u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ M, d := Finset.sum_le_sum fun u _ => hdeg u
      _ = M.card * d := by simp
      _ = d * M.card := mul_comm _ _
  have h2M : S.card < 2 * M.card := by
    have : d * S.card < d * (2 * M.card) := by nlinarith only [h2U, hU_le_Md]
    exact Nat.lt_of_mul_lt_mul_left this
  exact ⟨hU_gt, by change S.card / 2 < M.card; omega⟩

private lemma peel_injective_of_unique_neighbors {L R s : ℕ}
    (adj : Fin L → Finset (Fin R))
    (huniq : ∀ S : Finset (Fin L), S.Nonempty → S.card ≤ s →
      S.card / 2 <
        (S.filter (fun u =>
          ((adj u).filter
            (fun v => (S.filter (fun w => v ∈ adj w)).card = 1)).Nonempty)).card) :
    let peelStep :
        Finset (Fin L) × (Fin L → Option (Fin R)) →
          Finset (Fin L) × (Fin L → Option (Fin R)) := fun st =>
      let uniq : Fin L → Finset (Fin R) := fun u =>
        (adj u).filter (fun v => (st.1.filter (fun w => v ∈ adj w)).card = 1)
      (st.1.filter (fun u => ¬ (uniq u).Nonempty),
       fun u =>
         if h : u ∈ st.1 ∧ (uniq u).Nonempty then some ((uniq u).min' h.2) else st.2 u)
    let peel : Finset (Fin L) → Fin L → Option (Fin R) := fun A =>
      (peelStep^[Nat.clog 2 (s + 1)] (A, fun _ => none)).2
    ∀ A : Finset (Fin L), A.card ≤ s →
      (∀ u ∈ A, ∃ v ∈ adj u, peel A u = some v) ∧
      (∀ u₁ ∈ A, ∀ u₂ ∈ A, peel A u₁ = peel A u₂ → u₁ = u₂) := by
  intro peelStep peel A hAs
  let inv : Finset (Fin L) × (Fin L → Option (Fin R)) → Prop := fun st =>
    st.1 ⊆ A ∧
    (∀ u ∈ A, u ∉ st.1 → ∃ v ∈ adj u, st.2 u = some v) ∧
    (∀ u ∈ st.1, st.2 u = none) ∧
    (∀ u₁ ∈ A, ∀ u₂ ∈ A, ∀ v, st.2 u₁ = some v → st.2 u₂ = some v → u₁ = u₂) ∧
    (∀ u ∈ A, ∀ v, st.2 u = some v → ∀ w ∈ st.1, v ∉ adj w)
  have hinv_step : ∀ st, inv st →
      inv (peelStep st) ∧ (peelStep st).1.card ≤ st.1.card / 2 := by
    intro ⟨rem, assign⟩ ⟨hsub, hdone, hnone, hinj, hdisj⟩
    dsimp only at hsub hdone hnone hinj hdisj
    let uniq : Fin L → Finset (Fin R) := fun u =>
      (adj u).filter (fun v => (rem.filter (fun w => v ∈ adj w)).card = 1)
    let rem' : Finset (Fin L) := rem.filter (fun u => ¬ (uniq u).Nonempty)
    let assign' : Fin L → Option (Fin R) := fun u =>
      if h : u ∈ rem ∧ (uniq u).Nonempty then some ((uniq u).min' h.2) else assign u
    have huniq_only : ∀ u ∈ rem, ∀ hne : (uniq u).Nonempty,
        let v := (uniq u).min' hne
        v ∈ adj u ∧ ∀ w ∈ rem, v ∈ adj w → w = u := by
      intro u hu hne v
      have hv_mem : v ∈ uniq u := Finset.min'_mem (uniq u) hne
      have hv_adj : v ∈ adj u := (Finset.mem_filter.mp hv_mem).1
      have hv_deg : (rem.filter (fun w => v ∈ adj w)).card = 1 := (Finset.mem_filter.mp hv_mem).2
      refine ⟨hv_adj, fun w hw hvw => ?_⟩
      have hu_in : u ∈ rem.filter (fun w => v ∈ adj w) := Finset.mem_filter.mpr ⟨hu, hv_adj⟩
      have hw_in : w ∈ rem.filter (fun w => v ∈ adj w) := Finset.mem_filter.mpr ⟨hw, hvw⟩
      exact Finset.card_le_one.mp (le_of_eq hv_deg) w hw_in u hu_in
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact fun u hu => hsub (Finset.mem_filter.mp hu).1
    · intro u huA huNot
      by_cases hurem : u ∈ rem
      · have hne : (uniq u).Nonempty := by
          by_contra h
          exact huNot (Finset.mem_filter.mpr ⟨hurem, h⟩)
        refine ⟨(uniq u).min' hne, (huniq_only u hurem hne).1, ?_⟩
        change assign' u = some ((uniq u).min' hne)
        dsimp only [assign']
        rw [dif_pos ⟨hurem, hne⟩]
      · obtain ⟨v, hvadj, hvEq⟩ := hdone u huA hurem
        refine ⟨v, hvadj, ?_⟩
        change assign' u = some v
        dsimp only [assign']
        rw [dif_neg (fun h => hurem h.1)]
        exact hvEq
    · intro u hu'
      have hurem : u ∈ rem := (Finset.mem_filter.mp hu').1
      have hnotne : ¬ (uniq u).Nonempty := (Finset.mem_filter.mp hu').2
      change assign' u = none
      dsimp only [assign']
      rw [dif_neg (fun h => hnotne h.2)]
      exact hnone u hurem
    · intro u₁ hu₁ u₂ hu₂ v hv₁ hv₂
      change assign' u₁ = some v at hv₁
      change assign' u₂ = some v at hv₂
      dsimp only [assign'] at hv₁ hv₂
      by_cases h₁ : u₁ ∈ rem ∧ (uniq u₁).Nonempty
      · rw [dif_pos h₁] at hv₁
        injection hv₁ with hv₁
        have hv₁_only := huniq_only u₁ h₁.1 h₁.2
        dsimp only at hv₁_only
        rw [hv₁] at hv₁_only
        by_cases h₂ : u₂ ∈ rem ∧ (uniq u₂).Nonempty
        · rw [dif_pos h₂] at hv₂
          injection hv₂ with hv₂
          have hv₂_only := huniq_only u₂ h₂.1 h₂.2
          dsimp only at hv₂_only
          rw [hv₂] at hv₂_only
          exact (hv₁_only.2 u₂ h₂.1 hv₂_only.1).symm
        · rw [dif_neg h₂] at hv₂
          exact absurd hv₁_only.1 (hdisj u₂ hu₂ v hv₂ u₁ h₁.1)
      · rw [dif_neg h₁] at hv₁
        by_cases h₂ : u₂ ∈ rem ∧ (uniq u₂).Nonempty
        · rw [dif_pos h₂] at hv₂
          injection hv₂ with hv₂
          have hv₂_only := huniq_only u₂ h₂.1 h₂.2
          dsimp only at hv₂_only
          rw [hv₂] at hv₂_only
          exact absurd hv₂_only.1 (hdisj u₁ hu₁ v hv₁ u₂ h₂.1)
        · rw [dif_neg h₂] at hv₂
          exact hinj u₁ hu₁ u₂ hu₂ v hv₁ hv₂
    · intro u huA v hv w hw'
      have hwrem : w ∈ rem := (Finset.mem_filter.mp hw').1
      have hwnot : ¬ (uniq w).Nonempty := (Finset.mem_filter.mp hw').2
      change assign' u = some v at hv
      dsimp only [assign'] at hv
      by_cases hu : u ∈ rem ∧ (uniq u).Nonempty
      · rw [dif_pos hu] at hv
        injection hv with hv
        have hv_only := huniq_only u hu.1 hu.2
        dsimp only at hv_only
        rw [hv] at hv_only
        intro hvw
        have hwu : w = u := hv_only.2 w hwrem hvw
        rw [hwu] at hwnot
        exact hwnot hu.2
      · rw [dif_neg hu] at hv
        exact hdisj u huA v hv w hwrem
    · change rem'.card ≤ rem.card / 2
      by_cases hrem_ne : rem.Nonempty
      · have hmatched : rem.card / 2 < (rem.filter (fun u => (uniq u).Nonempty)).card :=
          huniq rem hrem_ne (le_trans (Finset.card_le_card hsub) hAs)
        have hsum := card_filter_add_not rem (fun u => (uniq u).Nonempty)
        change (rem.filter (fun u => (uniq u).Nonempty)).card + rem'.card = rem.card at hsum
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hrem_ne
        simp [rem', hrem_ne]
  have hiter : ∀ r : ℕ,
      inv (peelStep^[r] (A, fun _ => none)) ∧
      (peelStep^[r] (A, fun _ => none)).1.card ≤ A.card / 2 ^ r := by
    intro r
    induction r with
    | zero =>
      refine ⟨⟨Finset.Subset.refl _, fun u hu hnu => absurd hu hnu,
        fun _ _ => rfl, fun _ _ _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩, ?_⟩
      simp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      have hst := hinv_step _ ih.1
      refine ⟨hst.1, ?_⟩
      calc
        (peelStep (peelStep^[r] (A, fun _ => none))).1.card
            ≤ (peelStep^[r] (A, fun _ => none)).1.card / 2 := hst.2
        _ ≤ (A.card / 2 ^ r) / 2 := Nat.div_le_div_right ih.2
        _ = A.card / (2 ^ r * 2) := Nat.div_div_eq_div_mul _ _ _
        _ = A.card / 2 ^ (r + 1) := by rw [pow_succ]
  set r₀ := Nat.clog 2 (s + 1)
  obtain ⟨⟨_, hdone, _, hinj, _⟩, hcard⟩ := hiter r₀
  have hpow : s + 1 ≤ 2 ^ r₀ := Nat.le_pow_clog (by norm_num) (s + 1)
  have hrem_zero : (peelStep^[r₀] (A, fun _ => none)).1.card = 0 := by
    have : A.card < 2 ^ r₀ := by omega
    have hdiv0 : A.card / 2 ^ r₀ = 0 := Nat.div_eq_of_lt this
    omega
  have hrem_empty : (peelStep^[r₀] (A, fun _ => none)).1 = ∅ :=
    Finset.card_eq_zero.mp hrem_zero
  refine ⟨?_, ?_⟩
  · intro u hu
    exact hdone u hu (by simp [hrem_empty])
  · intro u₁ hu₁ u₂ hu₂ hEq
    obtain ⟨v, _, hv₁⟩ := hdone u₁ hu₁ (by simp [hrem_empty])
    have hv₂ : peel A u₂ = some v := hEq.symm.trans hv₁
    exact hinj u₁ hu₁ u₂ hu₂ v hv₁ hv₂

private lemma one_stage_proof (s α L : ℕ) (hs : 1 ≤ s) (hα : 1 ≤ α) (hL : L ≤ 2 * α * s) :
    let d : ℕ := 2 * Nat.clog 2 (32 * α)
    let R : ℕ := 128 * d * s
    10 ≤ d ∧
    ∃ adj : Fin L → Finset (Fin R),
      (∀ u : Fin L, (adj u).card ≤ d) ∧
      (∀ S : Finset (Fin L), S.Nonempty → S.card ≤ s →
        (d * S.card) / 2 <
          ((Finset.univ : Finset (Fin R)).filter
            (fun v => (S.filter (fun u => v ∈ adj u)).card = 1)).card ∧
        S.card / 2 <
          (S.filter (fun u =>
            ((adj u).filter
              (fun v => (S.filter (fun w => v ∈ adj w)).card = 1)).Nonempty)).card) ∧
      (let peelStep :
          Finset (Fin L) × (Fin L → Option (Fin R)) →
            Finset (Fin L) × (Fin L → Option (Fin R)) := fun st =>
        let uniq : Fin L → Finset (Fin R) := fun u =>
          (adj u).filter (fun v => (st.1.filter (fun w => v ∈ adj w)).card = 1)
        (st.1.filter (fun u => ¬ (uniq u).Nonempty),
         fun u =>
           if h : u ∈ st.1 ∧ (uniq u).Nonempty then some ((uniq u).min' h.2) else st.2 u)
       let peel : Finset (Fin L) → Fin L → Option (Fin R) := fun A =>
         (peelStep^[Nat.clog 2 (s + 1)] (A, fun _ => none)).2
       ∀ A : Finset (Fin L), A.card ≤ s →
         (∀ u ∈ A, ∃ v ∈ adj u, peel A u = some v) ∧
         (∀ u₁ ∈ A, ∀ u₂ ∈ A, peel A u₁ = peel A u₂ → u₁ = u₂)) := by
  intro d R
  have hd10 : 10 ≤ d := by
    have := clog_32_ge_five α hα
    dsimp only [d]; omega
  obtain ⟨adj, hdeg, hexp⟩ := exists_neighbor_expander s α L hs hα hL
  have huniq : ∀ S : Finset (Fin L), S.Nonempty → S.card ≤ s →
      (d * S.card) / 2 <
        ((Finset.univ : Finset (Fin R)).filter
          (fun v => (S.filter (fun u => v ∈ adj u)).card = 1)).card ∧
      S.card / 2 <
        (S.filter (fun u =>
          ((adj u).filter
            (fun v => (S.filter (fun w => v ∈ adj w)).card = 1)).Nonempty)).card :=
    fun S hSne hSc => unique_neighbors_of_expander adj hdeg S (hexp S hSne hSc)
  exact ⟨hd10, adj, hdeg, huniq,
    peel_injective_of_unique_neighbors adj (fun S hSne hSc => (huniq S hSne hSc).2)⟩

/-! ### Section 4: Cascaded `O(log* α)`-stage concentrator -/

private def stepAlpha (a : ℕ) : ℕ :=
  128 * (2 * Nat.clog 2 (32 * a))

private lemma exp_ge_lin_32 (q : ℕ) (hq : 32 ≤ q) : 8192 * (q + 1) ≤ 2 ^ (q - 1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have hq1 : 1 ≤ q := by omega
    have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hstep : 8192 * (q + 1 + 1) ≤ 2 * (8192 * (q + 1)) := by omega
    rw [show q + 1 - 1 = q by omega, hpow]
    omega

private lemma stepAlpha_lt (a : ℕ) (ha : 2 ^ 13 < a) : stepAlpha a < a := by
  let q := a / 256
  have hq32 : 32 ≤ q := by dsimp only [q]; omega
  have ha_lt : a < 256 * (q + 1) := by
    have := Nat.div_add_mod a 256
    have := Nat.mod_lt a (by norm_num : 0 < 256)
    omega
  have h32a : 32 * a ≤ 2 ^ (q - 1) := by
    have h1 : 32 * a ≤ 8192 * (q + 1) := by omega
    exact le_trans h1 (exp_ge_lin_32 q hq32)
  have hclog : Nat.clog 2 (32 * a) ≤ q - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr h32a
  have hq_mul : 256 * q ≤ a := Nat.mul_div_le a 256
  dsimp only [stepAlpha]
  omega

private def stageFactors (a : ℕ) : List ℕ :=
  if 2 ^ 13 < a then
    a :: stageFactors (stepAlpha a)
  else
    [a]
termination_by a
decreasing_by exact stepAlpha_lt a ‹_›

private lemma stageFactors_eq_cons {a : ℕ} (h : 2 ^ 13 < a) :
    stageFactors a = a :: stageFactors (stepAlpha a) := by
  rw [stageFactors, if_pos h]

private lemma stageFactors_eq_singleton {a : ℕ} (h : ¬ 2 ^ 13 < a) :
    stageFactors a = [a] := by
  rw [stageFactors, if_neg h]

private lemma stageFactors_head (a : ℕ) :
    ∃ tail, stageFactors a = a :: tail := by
  by_cases h : 2 ^ 13 < a
  · exact ⟨_, stageFactors_eq_cons h⟩
  · exact ⟨[], stageFactors_eq_singleton h⟩

private lemma stageFactors_length_pos (a : ℕ) : 0 < (stageFactors a).length := by
  obtain ⟨tail, h⟩ := stageFactors_head a
  rw [h]; simp

private lemma stageFactors_get_zero (a : ℕ) :
    (stageFactors a)[0]'(stageFactors_length_pos a) = a := by
  obtain ⟨tail, h⟩ := stageFactors_head a
  simp [h]

private lemma stageFactors_last_le (a : ℕ) :
    (stageFactors a)[(stageFactors a).length - 1]'(by have := stageFactors_length_pos a; omega) ≤
      2 ^ 13 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hgt : 2 ^ 13 < a
    · have hL := stageFactors_eq_cons hgt
      have hlen := stageFactors_length_pos (stepAlpha a)
      have hih := ih (stepAlpha a) (stepAlpha_lt a hgt)
      simp only [hL, List.length_cons, Nat.add_sub_cancel]
      have hsub : (stageFactors (stepAlpha a)).length =
          ((stageFactors (stepAlpha a)).length - 1) + 1 := by omega
      have hget : (a :: stageFactors (stepAlpha a))[(stageFactors (stepAlpha a)).length]'(by simp) =
          (stageFactors (stepAlpha a))[(stageFactors (stepAlpha a)).length - 1]'(by omega) := by
        have h1 : (a :: stageFactors (stepAlpha a))[((stageFactors (stepAlpha a)).length - 1) + 1]'(by
            simp; omega) =
            (stageFactors (stepAlpha a))[(stageFactors (stepAlpha a)).length - 1]'(by omega) :=
          List.getElem_cons_succ _ _ _ _
        convert h1 using 2
      simpa only [hget] using hih
    · have hL := stageFactors_eq_singleton hgt
      simp only [hL, List.length_singleton, Nat.sub_self, List.getElem_cons_zero]
      omega

private lemma stageFactors_adj (a : ℕ) :
    ∀ (i : ℕ) (hi : i + 1 < (stageFactors a).length),
      2 ^ 13 < (stageFactors a)[i]'(by omega) ∧
      (stageFactors a)[i + 1]'hi = stepAlpha ((stageFactors a)[i]'(by omega)) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro i hi
    by_cases hgt : 2 ^ 13 < a
    · have hL := stageFactors_eq_cons hgt
      simp only [hL] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact ⟨hgt, stageFactors_get_zero (stepAlpha a)⟩
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        simpa only [List.getElem_cons_succ] using ih (stepAlpha a) (stepAlpha_lt a hgt) j hi
    · have hL := stageFactors_eq_singleton hgt
      simp only [hL, List.length_singleton] at hi
      omega

private lemma stageFactors_len_sub_le (a : ℕ) : (stageFactors a).length - 1 ≤ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [stageFactors]
    split_ifs with hgt
    · have hlt := stepAlpha_lt a hgt
      have hlen := stageFactors_length_pos (stepAlpha a)
      have hih := ih (stepAlpha a) hlt
      simp only [List.length_cons]
      omega
    · simp

private lemma tower4_ge4 (r : ℕ) : 4 ≤ (fun x => 2 ^ x)^[r] 4 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have : 2 ^ 4 ≤ 2 ^ ((fun x => 2 ^ x)^[r] 4) := Nat.pow_le_pow_right (by norm_num) ih
    omega

private lemma stageFactors_tower_bound :
    ∀ (r a : ℕ), r + 1 ≤ (stageFactors a).length - 1 →
      2 ^ ((fun x => 2 ^ x)^[r] 4 + 9) < a := by
  intro r
  induction r with
  | zero =>
    intro a hlen
    rw [stageFactors] at hlen
    split_ifs at hlen with hgt
    · simpa using hgt
    · simp at hlen
  | succ r ih =>
    intro a hlen
    rw [stageFactors] at hlen
    split_ifs at hlen with hgt
    · have hlen' : r + 1 ≤ (stageFactors (stepAlpha a)).length - 1 := by
        have hp := stageFactors_length_pos (stepAlpha a)
        simp only [List.length_cons] at hlen
        omega
      have hstep := ih (stepAlpha a) hlen'
      set W := (fun x => 2 ^ x)^[r] 4
      set W' := (fun x => 2 ^ x)^[r + 1] 4
      have hW' : W' = 2 ^ W := Function.iterate_succ_apply' (fun x => 2 ^ x) r 4
      have hW_ge4 : 4 ≤ W := tower4_ge4 r
      have hW'_ge16 : 16 ≤ W' := by
        rw [hW']
        calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW_ge4
      set m := Nat.clog 2 (32 * a)
      have h256 : 2 ^ (W + 9) = 256 * (2 * W') := by
        rw [hW', show W + 9 = W + 1 + 8 by omega, pow_add, pow_add]
        ring
      have hstep' : 256 * (2 * W') < 256 * m := by
        dsimp only [stepAlpha] at hstep
        linarith only [hstep, h256]
      have hm_gt : 2 * W' < m := Nat.lt_of_mul_lt_mul_left hstep'
      have hm_ge : W' + 15 ≤ m - 1 := by omega
      have hclog_lt : 2 ^ (m - 1) < 32 * a :=
        Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < 32 * a)
      have hpow_le : 2 ^ (W' + 14) < 2 ^ (m - 1) := by
        have h1 : 2 ^ (W' + 14) < 2 ^ (W' + 15) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hm_ge)
      have h32 : 2 ^ (W' + 14) = 32 * 2 ^ (W' + 9) := by
        rw [show W' + 14 = (W' + 9) + 5 by omega, pow_add]
        ring
      have hlt32 : 32 * 2 ^ (W' + 9) < 32 * a := by linarith only [h32, hpow_le, hclog_lt]
      exact Nat.lt_of_mul_lt_mul_left hlt32
    · simp at hlen

/-- Stage-by-stage path builder for a `k`-stage layered peeling concentrator. -/
private def cascadePath {k m₀ : ℕ} {n : Fin (k + 1) → ℕ} (hn0 : n 0 = m₀)
    (peel : (t : Fin k) → Finset (Fin (n t.castSucc)) → Fin (n t.castSucc) → Option (Fin (n t.succ)))
    (A : Finset (Fin m₀)) :
    (t : ℕ) → (ht : t ≤ k) → Fin m₀ → Option (Fin (n ⟨t, Nat.lt_succ_of_le ht⟩))
  | 0, _ => fun u => if u ∈ A then some (u.cast hn0.symm) else none
  | t + 1, ht =>
    let prev := cascadePath hn0 peel A t (Nat.le_of_succ_le ht)
    let At : Finset (Fin (n ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩)) :=
      A.biUnion (fun u => (prev u).toFinset)
    fun u => (prev u).bind (peel ⟨t, ht⟩ At)

private lemma cascade_proof (α : ℕ) (_hα : 1 ≤ α) :
    ∃ C_α : ℕ, ∀ (s : ℕ), 1 ≤ s →
      ∃ (k : ℕ) (n : Fin (k + 1) → ℕ) (hn0 : n 0 = α * s)
        (maxDeg : Fin k → ℕ)
        (adj : (t : Fin k) → Fin (n t.castSucc) → Finset (Fin (n t.succ)))
        (route : Finset (Fin (α * s)) → Fin (α * s) → Option (Fin (n (Fin.last k))))
        (path : Finset (Fin (α * s)) → Fin (α * s) → (t : Fin (k + 1)) → Option (Fin (n t))),
        k ≤ α ∧
        (k = 0 ∨ (fun x => 2 ^ x)^[k - 1] 4 < α) ∧
        n (Fin.last k) ≤ 2 ^ 13 * s ∧
        (∀ t : Fin k, n t.succ < n t.castSucc) ∧
        (∀ (t : Fin k) (u : Fin (n t.castSucc)), (adj t u).card ≤ maxDeg t) ∧
        (∑ t : Fin k, n t.castSucc * maxDeg t ≤ C_α * s) ∧
        (∀ A : Finset (Fin (α * s)), A.card ≤ s →
          (∀ u ∈ A, path A u 0 = some (u.cast hn0.symm)) ∧
          (∀ u ∈ A, path A u (Fin.last k) = route A u) ∧
          (∀ u ∈ A, ∀ t : Fin k, ∃ v w,
            path A u t.castSucc = some v ∧ path A u t.succ = some w ∧ w ∈ adj t v) ∧
          (∀ u ∈ A, (route A u).isSome) ∧
          (∀ u₁ ∈ A, ∀ u₂ ∈ A, route A u₁ = route A u₂ → u₁ = u₂)) := by
  classical
  let fs := stageFactors α
  have hfs_pos : 0 < fs.length := stageFactors_length_pos α
  let k : ℕ := fs.length - 1
  have hlen_eq : k + 1 = fs.length := by dsimp only [k]; omega
  let a : Fin (k + 1) → ℕ := fun t => fs[t.1]'(by omega)
  let maxDeg : Fin k → ℕ := fun t => 2 * Nat.clog 2 (32 * a t.castSucc)
  let C_α : ℕ := ∑ t : Fin k, a t.castSucc * maxDeg t
  have ha0 : a 0 = α := stageFactors_get_zero α
  have ha_last : a (Fin.last k) ≤ 2 ^ 13 := by
    simpa only [a, Fin.val_last, k] using stageFactors_last_le α
  have ha_step : ∀ t : Fin k, 2 ^ 13 < a t.castSucc ∧ a t.succ = stepAlpha (a t.castSucc) :=
    fun t => stageFactors_adj α t.1 (by dsimp only [fs, k] at hlen_eq ⊢; omega)
  have hk_le : k ≤ α := stageFactors_len_sub_le α
  have hk_tower : k = 0 ∨ (fun x => 2 ^ x)^[k - 1] 4 < α := by
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      have h1 : (k - 1) + 1 ≤ (stageFactors α).length - 1 := by
        dsimp only [fs, k] at hk0 ⊢; omega
      have h2 := stageFactors_tower_bound (k - 1) α h1
      have h3 : (fun x => 2 ^ x)^[k - 1] 4 < 2 ^ ((fun x => 2 ^ x)^[k - 1] 4 + 9) := by
        calc
          (fun x => 2 ^ x)^[k - 1] 4 < 2 ^ ((fun x => 2 ^ x)^[k - 1] 4) := Nat.lt_two_pow_self
          _ ≤ 2 ^ ((fun x => 2 ^ x)^[k - 1] 4 + 9) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 9)
      exact lt_trans h3 h2
  refine ⟨C_α, fun s hs => ?_⟩
  let n : Fin (k + 1) → ℕ := fun t => a t * s
  have hn0 : n 0 = α * s := by simp [n, ha0]
  have hn_last : n (Fin.last k) ≤ 2 ^ 13 * s := Nat.mul_le_mul_right s ha_last
  have hn_step_eq : ∀ t : Fin k, n t.succ = 128 * maxDeg t * s := by
    intro t
    have hst := (ha_step t).2
    dsimp only [n, maxDeg, stepAlpha] at hst ⊢
    rw [hst]
  have hn_dec : ∀ t : Fin k, n t.succ < n t.castSucc := by
    intro t
    have hgt := (ha_step t).1
    have hst := (ha_step t).2
    have hlt : a t.succ < a t.castSucc := by rw [hst]; exact stepAlpha_lt _ hgt
    exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  -- For each stage `t : Fin k`, obtain a one-stage expander and its peeling function.
  have hstage : ∀ t : Fin k,
      ∃ (adj_t : Fin (n t.castSucc) → Finset (Fin (n t.succ)))
        (peel_t : Finset (Fin (n t.castSucc)) → Fin (n t.castSucc) → Option (Fin (n t.succ))),
        (∀ u, (adj_t u).card ≤ maxDeg t) ∧
        (∀ B : Finset (Fin (n t.castSucc)), B.card ≤ s →
          (∀ u ∈ B, ∃ v ∈ adj_t u, peel_t B u = some v) ∧
          (∀ u₁ ∈ B, ∀ u₂ ∈ B, peel_t B u₁ = peel_t B u₂ → u₁ = u₂)) := by
    intro t
    have hat1 : 1 ≤ a t.castSucc := by have := (ha_step t).1; omega
    have hL : n t.castSucc ≤ 2 * a t.castSucc * s := by
      dsimp only [n]; nlinarith only [hat1, hs]
    obtain ⟨_, adj_raw, hdeg_raw, _, hpeel_raw⟩ :=
      one_stage_proof s (a t.castSucc) (n t.castSucc) hs hat1 hL
    have heqR : 128 * (2 * Nat.clog 2 (32 * a t.castSucc)) * s = n t.succ := (hn_step_eq t).symm
    let eR : Fin (128 * (2 * Nat.clog 2 (32 * a t.castSucc)) * s) ≃ Fin (n t.succ) :=
      finCongr heqR
    let adj_t : Fin (n t.castSucc) → Finset (Fin (n t.succ)) :=
      fun u => (adj_raw u).map eR.toEmbedding
    let peelStep :
        Finset (Fin (n t.castSucc)) × (Fin (n t.castSucc) → Option (Fin (128 * (2 * Nat.clog 2 (32 * a t.castSucc)) * s))) →
          Finset (Fin (n t.castSucc)) × (Fin (n t.castSucc) → Option (Fin (128 * (2 * Nat.clog 2 (32 * a t.castSucc)) * s))) :=
      fun st =>
        let uniq : Fin (n t.castSucc) → Finset (Fin (128 * (2 * Nat.clog 2 (32 * a t.castSucc)) * s)) := fun u =>
          (adj_raw u).filter (fun v => (st.1.filter (fun w => v ∈ adj_raw w)).card = 1)
        (st.1.filter (fun u => ¬ (uniq u).Nonempty),
         fun u =>
           if h : u ∈ st.1 ∧ (uniq u).Nonempty then some ((uniq u).min' h.2) else st.2 u)
    let peel_raw : Finset (Fin (n t.castSucc)) → Fin (n t.castSucc) →
        Option (Fin (128 * (2 * Nat.clog 2 (32 * a t.castSucc)) * s)) :=
      fun B => (peelStep^[Nat.clog 2 (s + 1)] (B, fun _ => none)).2
    let peel_t : Finset (Fin (n t.castSucc)) → Fin (n t.castSucc) → Option (Fin (n t.succ)) :=
      fun B u => (peel_raw B u).map eR
    refine ⟨adj_t, peel_t, ?_, ?_⟩
    · intro u
      simpa [adj_t, maxDeg] using hdeg_raw u
    · intro B hBs
      obtain ⟨hcov, hinj⟩ := hpeel_raw B hBs
      refine ⟨?_, ?_⟩
      · intro u hu
        obtain ⟨v, hvadj, hvEq⟩ := hcov u hu
        refine ⟨eR v, Finset.mem_map.mpr ⟨v, hvadj, rfl⟩, ?_⟩
        change (peel_raw B u).map eR = some (eR v)
        have hvEq' : peel_raw B u = some v := hvEq
        rw [hvEq']
        rfl
      · intro u₁ hu₁ u₂ hu₂ hEq
        obtain ⟨v₁, _, hv₁⟩ := hcov u₁ hu₁
        obtain ⟨v₂, _, hv₂⟩ := hcov u₂ hu₂
        have hv₁' : peel_raw B u₁ = some v₁ := hv₁
        have hv₂' : peel_raw B u₂ = some v₂ := hv₂
        change (peel_raw B u₁).map eR = (peel_raw B u₂).map eR at hEq
        rw [hv₁', hv₂'] at hEq
        injection hEq with hEq'
        have hv : v₁ = v₂ := eR.injective hEq'
        exact hinj u₁ hu₁ u₂ hu₂ (by rw [hv₁, hv₂, hv])
  let adj : (t : Fin k) → Fin (n t.castSucc) → Finset (Fin (n t.succ)) :=
    fun t => Classical.choose (hstage t)
  let peel : (t : Fin k) → Finset (Fin (n t.castSucc)) → Fin (n t.castSucc) → Option (Fin (n t.succ)) :=
    fun t => Classical.choose (Classical.choose_spec (hstage t))
  have hadj_deg : ∀ (t : Fin k) (u : Fin (n t.castSucc)), (adj t u).card ≤ maxDeg t :=
    fun t => (Classical.choose_spec (Classical.choose_spec (hstage t))).1
  have hpeel_spec : ∀ (t : Fin k) (B : Finset (Fin (n t.castSucc))), B.card ≤ s →
      (∀ u ∈ B, ∃ v ∈ adj t u, peel t B u = some v) ∧
      (∀ u₁ ∈ B, ∀ u₂ ∈ B, peel t B u₁ = peel t B u₂ → u₁ = u₂) :=
    fun t => (Classical.choose_spec (Classical.choose_spec (hstage t))).2
  let path : Finset (Fin (α * s)) → Fin (α * s) → (t : Fin (k + 1)) → Option (Fin (n t)) :=
    fun A u t => cascadePath hn0 peel A t.1 (Nat.le_of_lt_succ t.2) u
  let route : Finset (Fin (α * s)) → Fin (α * s) → Option (Fin (n (Fin.last k))) :=
    fun A u => path A u (Fin.last k)
  have hsum_edges : ∑ t : Fin k, n t.castSucc * maxDeg t ≤ C_α * s := by
    have heq : ∑ t : Fin k, n t.castSucc * maxDeg t = C_α * s := by
      dsimp only [n, C_α]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    exact le_of_eq heq
  refine ⟨k, n, hn0, maxDeg, adj, route, path, hk_le, hk_tower, hn_last, hn_dec,
    hadj_deg, hsum_edges, ?_⟩
  intro A hAs
  -- Prove coverage, injectivity, and edge-respecting property of `cascadePath` by induction on `t`.
  have hpath_ind : ∀ (t : ℕ) (ht : t ≤ k),
      (∀ u ∈ A, (cascadePath hn0 peel A t ht u).isSome) ∧
      (∀ u₁ ∈ A, ∀ u₂ ∈ A, cascadePath hn0 peel A t ht u₁ = cascadePath hn0 peel A t ht u₂ → u₁ = u₂) := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine ⟨fun u hu => by simp [cascadePath, hu], fun u₁ hu₁ u₂ hu₂ hEq => ?_⟩
      simp only [cascadePath, hu₁, hu₂, ↓reduceIte, Option.some.injEq] at hEq
      exact Fin.ext (by simpa using congrArg Fin.val hEq)
    | succ t ih =>
      intro ht
      have ht' : t ≤ k := Nat.le_of_succ_le ht
      obtain ⟨hcov_prev, hinj_prev⟩ := ih ht'
      let At : Finset (Fin (n ⟨t, Nat.lt_succ_of_le ht'⟩)) :=
        A.biUnion (fun u => (cascadePath hn0 peel A t ht' u).toFinset)
      have hAt_card : At.card ≤ s := by
        calc
          At.card ≤ ∑ u ∈ A, (cascadePath hn0 peel A t ht' u).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ A, 1 := by
                refine Finset.sum_le_sum fun u _ => ?_
                cases cascadePath hn0 peel A t ht' u <;> simp
          _ = A.card := by simp
          _ ≤ s := hAs
      obtain ⟨hcov_t, hinj_t⟩ := hpeel_spec ⟨t, ht⟩ At hAt_card
      refine ⟨?_, ?_⟩
      · intro u hu
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hcov_prev u hu)
        have hv_mem : v ∈ At :=
          Finset.mem_biUnion.mpr ⟨u, hu, by simp [hv]⟩
        obtain ⟨w, _, hw⟩ := hcov_t v hv_mem
        have hstep : cascadePath hn0 peel A (t + 1) ht u = some w := by
          simp only [cascadePath, hv, Option.bind_some]
          exact hw
        simp [hstep]
      · intro u₁ hu₁ u₂ hu₂ hEq
        obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp (hcov_prev u₁ hu₁)
        obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp (hcov_prev u₂ hu₂)
        have hv₁_mem : v₁ ∈ At := Finset.mem_biUnion.mpr ⟨u₁, hu₁, by simp [hv₁]⟩
        have hv₂_mem : v₂ ∈ At := Finset.mem_biUnion.mpr ⟨u₂, hu₂, by simp [hv₂]⟩
        have hEq' : peel ⟨t, ht⟩ At v₁ = peel ⟨t, ht⟩ At v₂ := by
          simpa only [cascadePath, hv₁, hv₂, Option.bind_some] using hEq
        have hv_eq : v₁ = v₂ := hinj_t v₁ hv₁_mem v₂ hv₂_mem hEq'
        exact hinj_prev u₁ hu₁ u₂ hu₂ (by rw [hv₁, hv₂, hv_eq])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    simp [path, cascadePath, hu]
  · intro u _; rfl
  · intro u hu t
    have ht : t.1 + 1 ≤ k := t.2
    have ht' : t.1 ≤ k := Nat.le_of_succ_le ht
    obtain ⟨hcov_prev, _⟩ := hpath_ind t.1 ht'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hcov_prev u hu)
    let At : Finset (Fin (n ⟨t.1, Nat.lt_succ_of_le ht'⟩)) :=
      A.biUnion (fun u => (cascadePath hn0 peel A t.1 ht' u).toFinset)
    have hAt_card : At.card ≤ s := by
      calc
        At.card ≤ ∑ u ∈ A, (cascadePath hn0 peel A t.1 ht' u).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ A, 1 := Finset.sum_le_sum fun u _ => by cases cascadePath hn0 peel A t.1 ht' u <;> simp
        _ = A.card := by simp
        _ ≤ s := hAs
    have hv_mem : v ∈ At := Finset.mem_biUnion.mpr ⟨u, hu, by simp [hv]⟩
    obtain ⟨w, hw_adj, hw_peel⟩ := (hpeel_spec t At hAt_card).1 v hv_mem
    refine ⟨v, w, hv, ?_, hw_adj⟩
    change cascadePath hn0 peel A (t.1 + 1) ht u = some w
    simp only [cascadePath, hv, Option.bind_some]
    exact hw_peel
  · intro u hu
    exact (hpath_ind k (le_refl k)).1 u hu
  · intro u₁ hu₁ u₂ hu₂ hEq
    exact (hpath_ind k (le_refl k)).2 u₁ hu₁ u₂ hu₂ hEq

private lemma peeling_concentrator_proof :
    (∀ (s α L : ℕ), 1 ≤ s → 1 ≤ α → L ≤ 2 * α * s →
      let d : ℕ := 2 * Nat.clog 2 (32 * α)
      let R : ℕ := 128 * d * s
      10 ≤ d ∧
      ∃ adj : Fin L → Finset (Fin R),
        (∀ u : Fin L, (adj u).card ≤ d) ∧
        (∀ S : Finset (Fin L), S.Nonempty → S.card ≤ s →
          (d * S.card) / 2 <
            ((Finset.univ : Finset (Fin R)).filter
              (fun v => (S.filter (fun u => v ∈ adj u)).card = 1)).card ∧
          S.card / 2 <
            (S.filter (fun u =>
              ((adj u).filter
                (fun v => (S.filter (fun w => v ∈ adj w)).card = 1)).Nonempty)).card) ∧
        (let peelStep :
            Finset (Fin L) × (Fin L → Option (Fin R)) →
              Finset (Fin L) × (Fin L → Option (Fin R)) := fun st =>
          let uniq : Fin L → Finset (Fin R) := fun u =>
            (adj u).filter (fun v => (st.1.filter (fun w => v ∈ adj w)).card = 1)
          (st.1.filter (fun u => ¬ (uniq u).Nonempty),
           fun u =>
             if h : u ∈ st.1 ∧ (uniq u).Nonempty then some ((uniq u).min' h.2) else st.2 u)
         let peel : Finset (Fin L) → Fin L → Option (Fin R) := fun A =>
           (peelStep^[Nat.clog 2 (s + 1)] (A, fun _ => none)).2
         ∀ A : Finset (Fin L), A.card ≤ s →
           (∀ u ∈ A, ∃ v ∈ adj u, peel A u = some v) ∧
           (∀ u₁ ∈ A, ∀ u₂ ∈ A, peel A u₁ = peel A u₂ → u₁ = u₂))) ∧
    (∀ (α : ℕ), 1 ≤ α →
      ∃ C_α : ℕ, ∀ (s : ℕ), 1 ≤ s →
        ∃ (k : ℕ) (n : Fin (k + 1) → ℕ) (hn0 : n 0 = α * s)
          (maxDeg : Fin k → ℕ)
          (adj : (t : Fin k) → Fin (n t.castSucc) → Finset (Fin (n t.succ)))
          (route : Finset (Fin (α * s)) → Fin (α * s) → Option (Fin (n (Fin.last k))))
          (path : Finset (Fin (α * s)) → Fin (α * s) → (t : Fin (k + 1)) → Option (Fin (n t))),
          k ≤ α ∧
          (k = 0 ∨ (fun x => 2 ^ x)^[k - 1] 4 < α) ∧
          n (Fin.last k) ≤ 2 ^ 13 * s ∧
          (∀ t : Fin k, n t.succ < n t.castSucc) ∧
          (∀ (t : Fin k) (u : Fin (n t.castSucc)), (adj t u).card ≤ maxDeg t) ∧
          (∑ t : Fin k, n t.castSucc * maxDeg t ≤ C_α * s) ∧
          (∀ A : Finset (Fin (α * s)), A.card ≤ s →
            (∀ u ∈ A, path A u 0 = some (u.cast hn0.symm)) ∧
            (∀ u ∈ A, path A u (Fin.last k) = route A u) ∧
            (∀ u ∈ A, ∀ t : Fin k, ∃ v w,
              path A u t.castSucc = some v ∧ path A u t.succ = some w ∧ w ∈ adj t v) ∧
            (∀ u ∈ A, (route A u).isSome) ∧
            (∀ u₁ ∈ A, ∀ u₂ ∈ A, route A u₁ = route A u₂ → u₁ = u₂))) :=
  ⟨one_stage_proof, cascade_proof⟩

end SimpleOmega94.PeelingConcentrator

theorem solution :
    (∀ (s α L : ℕ), 1 ≤ s → 1 ≤ α → L ≤ 2 * α * s →
      let d : ℕ := 2 * Nat.clog 2 (32 * α)
      let R : ℕ := 128 * d * s
      10 ≤ d ∧
      ∃ adj : Fin L → Finset (Fin R),
        (∀ u : Fin L, (adj u).card ≤ d) ∧
        (∀ S : Finset (Fin L), S.Nonempty → S.card ≤ s →
          (d * S.card) / 2 <
            ((Finset.univ : Finset (Fin R)).filter
              (fun v => (S.filter (fun u => v ∈ adj u)).card = 1)).card ∧
          S.card / 2 <
            (S.filter (fun u =>
              ((adj u).filter
                (fun v => (S.filter (fun w => v ∈ adj w)).card = 1)).Nonempty)).card) ∧
        (let peelStep :
            Finset (Fin L) × (Fin L → Option (Fin R)) →
              Finset (Fin L) × (Fin L → Option (Fin R)) := fun st =>
          let uniq : Fin L → Finset (Fin R) := fun u =>
            (adj u).filter (fun v => (st.1.filter (fun w => v ∈ adj w)).card = 1)
          (st.1.filter (fun u => ¬ (uniq u).Nonempty),
           fun u =>
             if h : u ∈ st.1 ∧ (uniq u).Nonempty then some ((uniq u).min' h.2) else st.2 u)
         let peel : Finset (Fin L) → Fin L → Option (Fin R) := fun A =>
           (peelStep^[Nat.clog 2 (s + 1)] (A, fun _ => none)).2
         ∀ A : Finset (Fin L), A.card ≤ s →
           (∀ u ∈ A, ∃ v ∈ adj u, peel A u = some v) ∧
           (∀ u₁ ∈ A, ∀ u₂ ∈ A, peel A u₁ = peel A u₂ → u₁ = u₂))) ∧
    (∀ (α : ℕ), 1 ≤ α →
      ∃ C_α : ℕ, ∀ (s : ℕ), 1 ≤ s →
        ∃ (k : ℕ) (n : Fin (k + 1) → ℕ) (hn0 : n 0 = α * s)
          (maxDeg : Fin k → ℕ)
          (adj : (t : Fin k) → Fin (n t.castSucc) → Finset (Fin (n t.succ)))
          (route : Finset (Fin (α * s)) → Fin (α * s) → Option (Fin (n (Fin.last k))))
          (path : Finset (Fin (α * s)) → Fin (α * s) → (t : Fin (k + 1)) → Option (Fin (n t))),
          k ≤ α ∧
          (k = 0 ∨ (fun x => 2 ^ x)^[k - 1] 4 < α) ∧
          n (Fin.last k) ≤ 2 ^ 13 * s ∧
          (∀ t : Fin k, n t.succ < n t.castSucc) ∧
          (∀ (t : Fin k) (u : Fin (n t.castSucc)), (adj t u).card ≤ maxDeg t) ∧
          (∑ t : Fin k, n t.castSucc * maxDeg t ≤ C_α * s) ∧
          (∀ A : Finset (Fin (α * s)), A.card ≤ s →
            (∀ u ∈ A, path A u 0 = some (u.cast hn0.symm)) ∧
            (∀ u ∈ A, path A u (Fin.last k) = route A u) ∧
            (∀ u ∈ A, ∀ t : Fin k, ∃ v w,
              path A u t.castSucc = some v ∧ path A u t.succ = some w ∧ w ∈ adj t v) ∧
            (∀ u ∈ A, (route A u).isSome) ∧
            (∀ u₁ ∈ A, ∀ u₂ ∈ A, route A u₁ = route A u₂ → u₁ = u₂))) :=
  SimpleOmega94.PeelingConcentrator.peeling_concentrator_proof
