-- Prove2me | solution 1 for SimpleOmega94.local_conc_step2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T15:26:14.529571+00:00
-- url     : https://prove2.me/submissions/725dcef1-fd1a-4a00-8d5d-786f6d11e9eb

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_17.hex_b2.Thm_SimpleOmega94_lambda_dim_growth
import Theorems.hex_72.hex_84.Thm_SimpleOmega94_price_basics
import Theorems.hex_b9.hex_95.Thm_SimpleOmega94_strict_comparison
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators PiTensorProduct TensorProduct
open scoped Classical

namespace SimpleOmega94

/-! # Solution for `local_conc_step2` (Lemma 7.5 — Step 2)

Organized into 4 modular sections:
1. Bit-coding and `StrictPart` / `StrictPartPow` dimension bounds (`lambda_dim_growth`).
2. Confluent Cauchy invertibility and `pfaffian_planting_span` over any field `K`.
3. Fixed constant-size finite extension `k₁ / ZMod p` via `GaloisField`.
4. Elementary binomial weights and uniform planting comparison via `hEmbed`, `hL1Energy`,
   `price_basics`, and `strict_comparison`. -/

/-! ## Section 1: Bit-coding and `StrictPart` bounds -/

private lemma sum_two_mul_add_one (k : ℕ) :
    (∑ j : Fin k, (2 * j.1 + 1)) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma strictPart_card_sq_le (m : ℕ) (I : StrictPart m) :
    I.1.card ^ 2 ≤ m := by
  let S := I.1
  let k := S.card
  let f : Fin k ↪o ℕ := S.orderEmbOfFin rfl
  have hf_ge : ∀ j : Fin k, j.1 ≤ f j := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : f ⟨j, by omega⟩ < f ⟨j + 1, hj⟩ := f.strictMono (by simp [Fin.lt_def])
      have hle : j ≤ f ⟨j, by omega⟩ := ih (by omega)
      show j + 1 ≤ f ⟨j + 1, hj⟩
      omega
  have hsum : ∑ j : Fin k, (2 * f j + 1) = m := by
    have hbij : ∑ j : Fin k, (2 * f j + 1) = ∑ i ∈ S, (2 * i + 1) := by
      refine Finset.sum_bij (fun j _ => f j) (fun j _ => Finset.orderEmbOfFin_mem S rfl j)
        (fun a _ b _ hab => f.injective hab) ?_ (fun _ _ => rfl)
      intro i hi
      have hmem : i ∈ Set.range f := by
        rw [Finset.range_orderEmbOfFin S rfl]
        exact hi
      obtain ⟨j, rfl⟩ := hmem
      exact ⟨j, Finset.mem_univ j, rfl⟩
    exact hbij.trans I.2
  calc
    I.1.card ^ 2 = ∑ j : Fin k, (2 * j.1 + 1) := (sum_two_mul_add_one k).symm
    _ ≤ ∑ j : Fin k, (2 * f j + 1) :=
      Finset.sum_le_sum fun j _ => by have := hf_ge j; omega
    _ = m := hsum

private lemma lambdaConst_div_sqrt2_le :
    lambdaConst / Real.sqrt 2 ≤ 3 * Real.log 2 := by
  unfold lambdaConst
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt6 : (2 : ℝ) < Real.sqrt 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hdiv : Real.pi / Real.sqrt 3 / Real.sqrt 2 < 2 := by
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma strictPartPowDim_le_two_pow (r m : ℕ) :
    strictPartPowDim r m ≤ 2 ^ (3 * Nat.sqrt (r * m) + 3) := by
  by_cases h0 : strictPartPowDim r m = 0
  · rw [h0]; exact Nat.zero_le _
  have hpos : (0 : ℝ) < (strictPartPowDim r m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  have hlog := lambda_dim_growth.2.1 r m
  have hsqrt_le : Real.sqrt ((r * m : ℕ) : ℝ) ≤ (Nat.sqrt (r * m) : ℝ) + 1 := by
    have hlt : r * m < (Nat.sqrt (r * m) + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (r * m)
    have hltR : ((r * m : ℕ) : ℝ) ≤ ((Nat.sqrt (r * m) : ℝ) + 1) ^ 2 := by
      exact_mod_cast le_of_lt hlt
    calc
      Real.sqrt ((r * m : ℕ) : ℝ) ≤ Real.sqrt (((Nat.sqrt (r * m) : ℝ) + 1) ^ 2) :=
        Real.sqrt_le_sqrt hltR
      _ = (Nat.sqrt (r * m) : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hstep :
      lambdaConst * Real.sqrt ((r : ℝ) * ((m : ℝ) / 2)) ≤
        ((3 * Nat.sqrt (r * m) + 3 : ℕ) : ℝ) * Real.log 2 := by
    have hrew :
        Real.sqrt ((r : ℝ) * ((m : ℝ) / 2)) =
          Real.sqrt ((r * m : ℕ) : ℝ) / Real.sqrt 2 := by
      rw [← Real.sqrt_div (by positivity), Nat.cast_mul]
      congr 1; ring
    rw [hrew, mul_div_assoc', ← div_mul_eq_mul_div]
    have hc := lambdaConst_div_sqrt2_le
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h1 :
        lambdaConst / Real.sqrt 2 * Real.sqrt ((r * m : ℕ) : ℝ) ≤
          (3 * Real.log 2) * ((Nat.sqrt (r * m) : ℝ) + 1) := by
      exact mul_le_mul hc hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    rw [Nat.cast_mul] at h1
    push_cast
    linarith
  have hlog_le :
      Real.log (strictPartPowDim r m : ℝ) ≤
        Real.log ((2 ^ (3 * Nat.sqrt (r * m) + 3) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact hlog.trans hstep
  have hpow_pos : (0 : ℝ) < ((2 ^ (3 * Nat.sqrt (r * m) + 3) : ℕ) : ℝ) := by positivity
  have hreal : (strictPartPowDim r m : ℝ) ≤ ((2 ^ (3 * Nat.sqrt (r * m) + 3) : ℕ) : ℝ) :=
    (Real.log_le_log_iff hpos hpow_pos).mp hlog_le
  exact_mod_cast hreal

private lemma strictPartDim_le_three_mul_add_one (m : ℕ) :
    strictPartDim m ≤ strictPartDim (3 * m + 1) := by
  let f : StrictPart m → StrictPart (3 * m + 1) := fun I =>
    ⟨insert m I.1, by
      have hm : m ∉ I.1 := by
        intro hmem
        have hle := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hmem
        have hsum := I.2
        omega
      rw [Finset.sum_insert hm, I.2]
      omega⟩
  have hf : Function.Injective f := by
    intro I J hIJ
    have hval : insert m I.1 = insert m J.1 := congrArg Subtype.val hIJ
    have hmI : m ∉ I.1 := by
      intro hmem
      have hle := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hmem
      have hsum := I.2
      omega
    have hmJ : m ∉ J.1 := by
      intro hmem
      have hle := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hmem
      have hsum := J.2
      omega
    apply Subtype.ext
    have herase := congrArg (fun S => S.erase m) hval
    simpa [Finset.erase_insert hmI, Finset.erase_insert hmJ] using herase
  exact Fintype.card_le_of_injective f hf

private lemma part1_bit_coding :
    ∃ C_bit : ℕ, 1 ≤ C_bit ∧
      (∀ r m : ℕ, strictPartPowDim r m ≤ 2 ^ (3 * Nat.sqrt (r * m) + 3)) ∧
      (∀ q : ℕ, ∃ m : ℕ, m % 2 = 0 ∧ (q = 0 → m = 0) ∧ m ≤ C_bit * (q ^ 2 + 1) ∧
        2 ^ q ≤ strictPartDim m) ∧
      (∀ (m : ℕ) (I : StrictPart m), I.1.card ^ 2 ≤ m) := by
  have hlc_pos : 0 < lambdaConst := by
    unfold lambdaConst; positivity
  obtain ⟨M₀, hM₀⟩ := lambda_dim_growth.2.2 (lambdaConst / 2) (by linarith)
  refine ⟨3 * M₀ + 13, by omega, strictPartPowDim_le_two_pow, ?_, strictPart_card_sq_le⟩
  intro q
  by_cases hq : q = 0
  · subst hq
    refine ⟨0, by omega, fun _ => rfl, by omega, ?_⟩
    have hne : Nonempty (StrictPart 0) := ⟨⟨∅, by simp⟩⟩
    exact Nat.succ_le_of_lt (Fintype.card_pos (α := StrictPart 0))
  · let M : ℕ := max M₀ (4 * q ^ 2)
    obtain ⟨m, hmM, hlogm⟩ := hM₀ M (le_max_left _ _)
    have hlc_gt : (3 / 2 : ℝ) < lambdaConst := by
      unfold lambdaConst
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsqrt3 : Real.sqrt 3 < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlog2_lt : Real.log 2 < (0.7 : ℝ) := by
      have := Real.log_two_lt_d9
      linarith
    have hM_ge : (4 * q ^ 2 : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_max_right M₀ (4 * q ^ 2)
    have hsqrtM : (q : ℝ) ≤ Real.sqrt ((M : ℝ) / 2) := by
      have h1 : (q : ℝ) ^ 2 ≤ (M : ℝ) / 2 := by nlinarith
      calc
        (q : ℝ) = Real.sqrt ((q : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((M : ℝ) / 2) := Real.sqrt_le_sqrt h1
    have hq_log : (q : ℝ) * Real.log 2 ≤ Real.log (strictPartDim m : ℝ) := by
      have hhalf : Real.log 2 ≤ lambdaConst - lambdaConst / 2 := by linarith
      calc
        (q : ℝ) * Real.log 2 ≤ Real.sqrt ((M : ℝ) / 2) * (lambdaConst - lambdaConst / 2) :=
          mul_le_mul hsqrtM hhalf (by positivity) (Real.sqrt_nonneg _)
        _ = (lambdaConst - lambdaConst / 2) * Real.sqrt ((M : ℝ) / 2) := mul_comm _ _
        _ ≤ Real.log (strictPartDim m : ℝ) := hlogm
    have hm_pos : 0 < strictPartDim m := by
      by_contra h0
      push Not at h0
      have heq : strictPartDim m = 0 := Nat.le_zero.mp h0
      rw [heq, Nat.cast_zero, Real.log_zero] at hq_log
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    have h2q_le : 2 ^ q ≤ strictPartDim m := by
      have hpow_pos : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
      have hm_posR : (0 : ℝ) < (strictPartDim m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hlog_cmp : Real.log ((2 ^ q : ℕ) : ℝ) ≤ Real.log (strictPartDim m : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        exact hq_log
      exact_mod_cast (Real.log_le_log_iff hpow_pos hm_posR).mp hlog_cmp
    have hM_le : M ≤ M₀ + 4 * q ^ 2 := by
      exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    by_cases heven : m % 2 = 0
    · refine ⟨m, heven, fun h => (hq h).elim, ?_, h2q_le⟩
      have : m ≤ M₀ + 4 * q ^ 2 := hmM.trans hM_le
      nlinarith
    · refine ⟨3 * m + 1, by omega, fun h => (hq h).elim, ?_,
        h2q_le.trans (strictPartDim_le_three_mul_add_one m)⟩
      have : m ≤ M₀ + 4 * q ^ 2 := hmM.trans hM_le
      nlinarith

/-! ## Section 2: Confluent Cauchy invertibility & `pfaffian_planting_span` -/

private lemma cauchyKernel_skew {K : Type} [Field K] (z w : K) (m n : ℕ) :
    cauchyKernel w z n m = - cauchyKernel z w m n := by
  unfold cauchyKernel
  by_cases hzw : z = w
  · subst hzw; simp
  have hwz : w ≠ z := Ne.symm hzw
  rw [if_neg hwz, if_neg hzw]
  have hsub : w - z = -(z - w) := by ring
  rw [hsub, inv_neg, neg_pow (z - w)⁻¹ (n + m + 1), Nat.choose_symm_add, add_comm n m]
  have hsign :
      (-1 : K) ^ n * (-1 : K) ^ (m + n + 1) = - ((-1 : K) ^ m) := by
    rw [← pow_add]
    have hexp : n + (m + n + 1) = 2 * n + m + 1 := by ring
    rw [hexp, pow_succ, pow_add, pow_mul]
    simp
  calc
    (-1 : K) ^ n * (Nat.choose (m + n) m : K) * ((-1 : K) ^ (m + n + 1) * (z - w)⁻¹ ^ (m + n + 1))
      = ((-1 : K) ^ n * (-1 : K) ^ (m + n + 1)) * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1) := by ring
    _ = - ((-1 : K) ^ m) * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1) := by rw [hsign]
    _ = - ((-1 : K) ^ m * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1)) := by ring

private lemma cauchyPairEntry_self {K : Type} [Field K] {k : ℕ} (z : Fin k → K) (a : Fin k × ℕ) :
    cauchyPairEntry z a a = 0 := by
  simp [cauchyPairEntry]

private lemma cauchyPairEntry_skew {K : Type} [Field K] {k : ℕ} (z : Fin k → K) (a b : Fin k × ℕ) :
    cauchyPairEntry z b a = - cauchyPairEntry z a b := by
  unfold cauchyPairEntry
  by_cases h : a.1 = b.1
  · simp [h]
  · have h' : b.1 ≠ a.1 := Ne.symm h
    rw [if_neg h', if_neg h, cauchyKernel_skew]

private lemma confluent_cauchy_col_inj {K : Type} [Field K]
    (s M_gen : ℕ) (hs : 1 ≤ s) (hM : 1 ≤ M_gen)
    (z : Fin s → K) (ξ : Fin (s * M_gen) → K)
    (hz : Function.Injective z) (hξ : Function.Injective ξ) (hdisj : ∀ i κ, z i ≠ ξ κ)
    (c : Fin s × Fin M_gen → K)
    (hc : ∀ κ : Fin (s * M_gen),
      ∑ im : Fin s × Fin M_gen, (ξ κ - z im.1)⁻¹ ^ (im.2.1 + 1) * c im = 0) :
    c = 0 := by
  let lin : Fin s → Polynomial K := fun i => Polynomial.X - Polynomial.C (z i)
  let D : Polynomial K := ∏ i : Fin s, (lin i) ^ M_gen
  let term : Fin s → Fin M_gen → Polynomial K := fun i m =>
    Polynomial.C (c (i, m)) *
      ((lin i) ^ (M_gen - 1 - m.1) * ∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen)
  let P : Polynomial K := ∑ i : Fin s, ∑ m : Fin M_gen, term i m
  have hlin_deg : ∀ i : Fin s, (lin i).natDegree = 1 := fun i => Polynomial.natDegree_X_sub_C (z i)
  have hlin_monic : ∀ i : Fin s, (lin i).Monic := fun i => Polynomial.monic_X_sub_C (z i)
  have hP_eval : ∀ κ : Fin (s * M_gen), P.eval (ξ κ) = 0 := by
    intro κ
    have hD_eval : D.eval (ξ κ) = ∏ i : Fin s, (ξ κ - z i) ^ M_gen := by
      simp [D, lin, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    have hterm_eval : ∀ i : Fin s, ∀ m : Fin M_gen,
        (term i m).eval (ξ κ) =
          D.eval (ξ κ) * ((ξ κ - z i)⁻¹ ^ (m.1 + 1) * c (i, m)) := by
      intro i m
      have hne : ξ κ - z i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hdisj i κ))
      have hD_split : D.eval (ξ κ) =
          (ξ κ - z i) ^ M_gen * ∏ j ∈ Finset.univ.erase i, (ξ κ - z j) ^ M_gen := by
        rw [hD_eval, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hpow :
          (ξ κ - z i) ^ M_gen * (ξ κ - z i)⁻¹ ^ (m.1 + 1) =
            (ξ κ - z i) ^ (M_gen - 1 - m.1) := by
        have hm1 : m.1 + 1 ≤ M_gen := m.2
        have hsplit : M_gen = (M_gen - 1 - m.1) + (m.1 + 1) := by omega
        calc
          (ξ κ - z i) ^ M_gen * (ξ κ - z i)⁻¹ ^ (m.1 + 1)
            = (ξ κ - z i) ^ ((M_gen - 1 - m.1) + (m.1 + 1)) * (ξ κ - z i)⁻¹ ^ (m.1 + 1) := by
              congr 1; exact congrArg ((ξ κ - z i) ^ ·) hsplit
          _ = (ξ κ - z i) ^ (M_gen - 1 - m.1) * ((ξ κ - z i) * (ξ κ - z i)⁻¹) ^ (m.1 + 1) := by
              rw [pow_add, mul_assoc, mul_pow]
          _ = (ξ κ - z i) ^ (M_gen - 1 - m.1) := by
              rw [mul_inv_cancel₀ hne, one_pow, mul_one]
      simp only [term, lin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      rw [hD_split]
      calc
        c (i, m) * ((ξ κ - z i) ^ (M_gen - 1 - m.1) *
            ∏ j ∈ Finset.univ.erase i, (ξ κ - z j) ^ M_gen)
          = ((ξ κ - z i) ^ M_gen * (ξ κ - z i)⁻¹ ^ (m.1 + 1)) *
              (∏ j ∈ Finset.univ.erase i, (ξ κ - z j) ^ M_gen) * c (i, m) := by
            rw [hpow]; ring
        _ = ((ξ κ - z i) ^ M_gen * ∏ j ∈ Finset.univ.erase i, (ξ κ - z j) ^ M_gen) *
              ((ξ κ - z i)⁻¹ ^ (m.1 + 1) * c (i, m)) := by ring
    simp only [P, Polynomial.eval_finsetSum, hterm_eval, ← Finset.mul_sum]
    have hsum0 := hc κ
    rw [Fintype.sum_prod_type] at hsum0
    rw [hsum0, mul_zero]
  have hP_deg : P.natDegree < s * M_gen := by
    have hle : P.natDegree ≤ s * M_gen - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
      have h1 : (term i m).natDegree ≤
          (Polynomial.C (c (i, m))).natDegree +
            ((lin i) ^ (M_gen - 1 - m.1) * ∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen).natDegree :=
        Polynomial.natDegree_mul_le
      have h2 : ((lin i) ^ (M_gen - 1 - m.1) *
            ∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen).natDegree ≤
          ((lin i) ^ (M_gen - 1 - m.1)).natDegree +
            (∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen).natDegree :=
        Polynomial.natDegree_mul_le
      have h3 : ((lin i) ^ (M_gen - 1 - m.1)).natDegree ≤ M_gen - 1 - m.1 := by
        exact (Polynomial.natDegree_pow_le (p := lin i) (n := M_gen - 1 - m.1)).trans
          (by simp [hlin_deg i])
      have h4 : (∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen).natDegree ≤ (s - 1) * M_gen := by
        calc
          (∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen).natDegree
            ≤ ∑ j ∈ Finset.univ.erase i, ((lin j) ^ M_gen).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i, M_gen :=
              Finset.sum_le_sum fun j _ =>
                (Polynomial.natDegree_pow_le (p := lin j) (n := M_gen)).trans
                  (by simp [hlin_deg j])
          _ = (Finset.univ.erase i).card * M_gen := by simp
          _ = (s - 1) * M_gen := by simp [Finset.card_erase_of_mem]
      simp only [Polynomial.natDegree_C, zero_add] at h1
      have hmul : (s - 1) * M_gen + M_gen = s * M_gen := by
        have := Nat.sub_add_cancel hs
        calc
          (s - 1) * M_gen + M_gen = (s - 1 + 1) * M_gen := by ring
          _ = s * M_gen := by rw [this]
      omega
    have hpos : 1 ≤ s * M_gen := Nat.mul_pos hs hM
    omega
  have hP_zero : P = 0 := by
    by_contra hPne
    have hsub : Finset.univ.image ξ ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨κ, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hP_eval κ
    have hcard1 : s * M_gen = (Finset.univ.image ξ).card := by
      rw [Finset.card_image_of_injective _ hξ, Finset.card_fin]
    have hcard2 : (Finset.univ.image ξ).card ≤ P.roots.toFinset.card :=
      Finset.card_le_card hsub
    have hcard3 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have hcard4 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  -- Strip powers of `(X - z i₀)` by induction on `r = M_gen - 1 - m`
  have hvanish : ∀ (i₀ : Fin s) (r : ℕ), r < M_gen →
      c (i₀, ⟨M_gen - 1 - r, by omega⟩) = 0 := by
    intro i₀ r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      let Q : Polynomial K :=
        (∑ i ∈ Finset.univ.erase i₀, ∑ m : Fin M_gen,
          Polynomial.C (c (i, m)) *
            ((lin i) ^ (M_gen - 1 - m.1) *
              ((lin i₀) ^ (M_gen - r) *
                ∏ j ∈ (Finset.univ.erase i).erase i₀, (lin j) ^ M_gen))) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin M_gen => r ≤ M_gen - 1 - m.1),
          Polynomial.C (c (i₀, m)) *
            ((lin i₀) ^ (M_gen - 1 - m.1 - r) *
              ∏ j ∈ Finset.univ.erase i₀, (lin j) ^ M_gen))
      have hPQ : P = (lin i₀) ^ r * Q := by
        have hP_split :
            P = (∑ i ∈ Finset.univ.erase i₀, ∑ m : Fin M_gen, term i m) +
              ∑ m : Fin M_gen, term i₀ m := by
          dsimp only [P]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), add_comm]
        rw [hP_split]
        dsimp only [Q]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hi₀_mem : i₀ ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ _⟩
          have hprod :
              ∏ j ∈ Finset.univ.erase i, (lin j) ^ M_gen =
                (lin i₀) ^ M_gen * ∏ j ∈ (Finset.univ.erase i).erase i₀, (lin j) ^ M_gen :=
            (Finset.mul_prod_erase (Finset.univ.erase i) _ hi₀_mem).symm
          have hpow : (lin i₀) ^ M_gen = (lin i₀) ^ r * (lin i₀) ^ (M_gen - r) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr)]
          dsimp only [term]
          rw [hprod, hpow]
          ring
        · have hfilt :
              ∑ m : Fin M_gen, term i₀ m =
                ∑ m ∈ Finset.univ.filter (fun m : Fin M_gen => r ≤ M_gen - 1 - m.1), term i₀ m := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm_not => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm_not
            let r' := M_gen - 1 - m.1
            have hr'_lt : r' < r := hm_not
            have hm_eq : m = ⟨M_gen - 1 - r', by omega⟩ := by
              apply Fin.ext; dsimp [r']; omega
            have hc0 : c (i₀, m) = 0 := by
              rw [hm_eq]; exact ih r' hr'_lt (by omega)
            simp [term, hc0]
          rw [hfilt]
          refine Finset.sum_congr rfl fun m hm => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hpow : (lin i₀) ^ (M_gen - 1 - m.1) =
              (lin i₀) ^ r * (lin i₀) ^ (M_gen - 1 - m.1 - r) := by
            rw [← pow_add, Nat.add_sub_of_le hm]
          dsimp only [term]
          rw [hpow]
          ring
      have hlin_ne : (lin i₀) ^ r ≠ 0 := pow_ne_zero r (hlin_monic i₀).ne_zero
      have hQ_zero : Q = 0 := by
        rw [hP_zero] at hPQ
        exact (mul_eq_zero.mp hPQ.symm).resolve_left hlin_ne
      have hQ_eval : Q.eval (z i₀) = 0 := by rw [hQ_zero, Polynomial.eval_zero]
      have hlin0 : (lin i₀).eval (z i₀) = 0 := by simp [lin]
      have hpart1 :
          (∑ i ∈ Finset.univ.erase i₀, ∑ m : Fin M_gen,
            Polynomial.C (c (i, m)) *
              ((lin i) ^ (M_gen - 1 - m.1) *
                ((lin i₀) ^ (M_gen - r) *
                  ∏ j ∈ (Finset.univ.erase i).erase i₀, (lin j) ^ M_gen))).eval (z i₀) = 0 := by
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_eq_zero fun m _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, hlin0, zero_pow (by omega : M_gen - r ≠ 0),
          zero_mul, mul_zero]
      let m₀ : Fin M_gen := ⟨M_gen - 1 - r, by omega⟩
      have hm₀_mem : m₀ ∈ Finset.univ.filter (fun m : Fin M_gen => r ≤ M_gen - 1 - m.1) := by
        simp [m₀]; omega
      have hpart2 :
          (∑ m ∈ Finset.univ.filter (fun m : Fin M_gen => r ≤ M_gen - 1 - m.1),
            Polynomial.C (c (i₀, m)) *
              ((lin i₀) ^ (M_gen - 1 - m.1 - r) *
                ∏ j ∈ Finset.univ.erase i₀, (lin j) ^ M_gen)).eval (z i₀) =
          c (i₀, m₀) * ∏ j ∈ Finset.univ.erase i₀, (z i₀ - z j) ^ M_gen := by
        rw [Polynomial.eval_finsetSum, Finset.sum_eq_single m₀]
        · have hexp0 : M_gen - 1 - m₀.1 - r = 0 := by dsimp [m₀]; omega
          simp [hexp0, lin, Polynomial.eval_prod]
        · intro m hm hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hgt : 0 < M_gen - 1 - m.1 - r := by
            have : m.1 ≠ M_gen - 1 - r := fun h => hne (Fin.ext h)
            omega
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, hlin0,
            zero_pow (Nat.ne_of_gt hgt), zero_mul, mul_zero]
        · intro hnot; exact (hnot hm₀_mem).elim
      have hprod_eq : c (i₀, m₀) * ∏ j ∈ Finset.univ.erase i₀, (z i₀ - z j) ^ M_gen = 0 := by
        dsimp only [Q] at hQ_eval
        rw [Polynomial.eval_add, hpart1, zero_add, hpart2] at hQ_eval
        exact hQ_eval
      have hprod_ne : (∏ j ∈ Finset.univ.erase i₀, (z i₀ - z j) ^ M_gen) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        exact pow_ne_zero M_gen (sub_ne_zero.mpr fun heq => (Finset.ne_of_mem_erase hj) (hz heq.symm))
      exact (mul_eq_zero.mp hprod_eq).resolve_right hprod_ne
  funext ⟨i, m⟩
  have hr : M_gen - 1 - m.1 < M_gen := by omega
  have h := hvanish i (M_gen - 1 - m.1) hr
  have hm_eq : (⟨M_gen - 1 - (M_gen - 1 - m.1), by omega⟩ : Fin M_gen) = m := by
    apply Fin.ext; dsimp only; omega
  rwa [hm_eq] at h

private lemma confluent_cauchy_left_inv {K : Type} [Field K]
    (s M_gen : ℕ) (hs : 1 ≤ s) (hM : 1 ≤ M_gen)
    (z : Fin s → K) (ξ : Fin (s * M_gen) → K)
    (hz : Function.Injective z) (hξ : Function.Injective ξ) (hdisj : ∀ i κ, z i ≠ ξ κ) :
    ∃ B : (Fin s × Fin M_gen) → Fin (s * M_gen) → K,
      ∀ a b : Fin s × Fin M_gen,
        ∑ κ : Fin (s * M_gen), B a κ * cauchyKernel (ξ κ) (z b.1) 0 b.2.1 =
          if a = b then 1 else 0 := by
  let A : Matrix (Fin (s * M_gen)) (Fin s × Fin M_gen) K :=
    fun κ b => cauchyKernel (ξ κ) (z b.1) 0 b.2.1
  have hA_eq : ∀ κ b, A κ b = (ξ κ - z b.1)⁻¹ ^ (b.2.1 + 1) := by
    intro κ b
    simp [A, cauchyKernel, Ne.symm (hdisj b.1 κ)]
  let e : Fin s × Fin M_gen ≃ Fin (s * M_gen) := finProdFinEquiv
  let A' : Matrix (Fin (s * M_gen)) (Fin (s * M_gen)) K := Matrix.submatrix A id e.symm
  have hmulVec_inj : Function.Injective (Matrix.mulVecLin A') := by
    rw [← LinearMap.ker_eq_bot (f := Matrix.mulVecLin A'), Submodule.eq_bot_iff]
    intro v hv
    have hv' : ∀ κ, ∑ im : Fin s × Fin M_gen, (ξ κ - z im.1)⁻¹ ^ (im.2.1 + 1) * v (e im) = 0 := by
      intro κ
      have hκ := congrFun hv κ
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A', Matrix.submatrix_apply,
        id_eq, Pi.zero_apply] at hκ
      rw [← hκ]
      refine Fintype.sum_equiv e _ _ fun im => ?_
      simp [hA_eq, e.symm_apply_apply]
    have hc0 := confluent_cauchy_col_inj s M_gen hs hM z ξ hz hξ hdisj (fun im => v (e im)) hv'
    funext idx
    simpa [e.apply_symm_apply] using congrFun hc0 (e.symm idx)
  have hbij : Function.Bijective (Matrix.mulVecLin A') :=
    (LinearMap.injective_iff_surjective (f := Matrix.mulVecLin A')).mp hmulVec_inj |>
      fun hsurj => ⟨hmulVec_inj, hsurj⟩
  let eqv := LinearEquiv.ofBijective (Matrix.mulVecLin A') hbij
  let B' : Matrix (Fin (s * M_gen)) (Fin (s * M_gen)) K := LinearMap.toMatrix' eqv.symm.toLinearMap
  have hBA' : ∀ i j : Fin (s * M_gen), (B' * A') i j = (1 : Matrix _ _ K) i j := by
    intro i j
    have hv := congrFun (eqv.symm_apply_apply (Pi.single j (1 : K))) i
    have hmul : (B' * A').mulVec (Pi.single j (1 : K)) i = (B' * A') i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hmul2 : (B' * A').mulVec (Pi.single j (1 : K)) i = (eqv.symm (eqv (Pi.single j (1 : K)))) i := by
      rw [← Matrix.mulVec_mulVec]
      have hB : B'.mulVec = eqv.symm := by
        funext w
        have := congrArg (fun f : (Fin (s * M_gen) → K) →ₗ[K] _ => f w)
          (Matrix.toLin'_toMatrix' eqv.symm.toLinearMap)
        simp only [Matrix.toLin'_apply] at this
        exact this
      have hA : A'.mulVec = eqv := rfl
      rw [hA, hB]
    rw [← hmul, hmul2, hv]
    simp [Matrix.one_apply, Pi.single_apply]
  refine ⟨fun a κ => B' (e a) κ, ?_⟩
  intro a b
  have h1 := hBA' (e a) (e b)
  simp only [Matrix.mul_apply, Matrix.one_apply, A', Matrix.submatrix_apply, id_eq,
    e.symm_apply_apply] at h1
  convert h1 using 1
  by_cases hab : a = b
  · subst hab; simp
  · have hne : e a ≠ e b := fun h => hab (e.injective h)
    simp [hab, hne]

/-! ### `Q(l, v)` inductive killer for `pfaffian_planting_span` -/

private def killTerms {α K : Type} [Field K] (M' : (α ⊕ α) → (α ⊕ α) → K) :
    List α → List (K × List α)
  | [] => [(1, [])]
  | a :: rest =>
    (killTerms M' rest).flatMap fun p =>
      (p.1, a :: p.2) ::
        (List.finRange p.2.length).map fun j =>
          (- p.1 * (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j)), p.2.eraseIdx j.1)

private lemma killTerms_len_parity {α K : Type} [Field K] (M' : (α ⊕ α) → (α ⊕ α) → K) :
    ∀ (l : List α) (p : K × List α), p ∈ killTerms M' l →
      p.2.length ≤ l.length ∧ p.2.length % 2 = l.length % 2 := by
  intro l
  induction l with
  | nil =>
    intro p hp
    simp only [killTerms, List.mem_singleton] at hp
    subst hp; simp
  | cons a rest ih =>
    intro p hp
    simp only [killTerms, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_finRange,
      true_and] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    obtain ⟨hq_len, hq_par⟩ := ih q hq
    rcases hpq with rfl | ⟨j, rfl⟩
    · simp only [List.length_cons]
      omega
    · have hj : j.1 < q.2.length := j.2
      simp only [List.length_eraseIdx, if_pos hj, List.length_cons]
      omega

private def evalKill {α K : Type} [Field K] (M' : (α ⊕ α) → (α ⊕ α) → K)
    (l v : List α) : K :=
  ((killTerms M' l).map fun p =>
    p.1 * pfaffianList M' (p.2.map Sum.inl ++ v.map Sum.inr)).sum

private lemma pfaffianList_cons_append {α K : Type} [Field K]
    (M' : (α ⊕ α) → (α ⊕ α) → K)
    (hdiag : ∀ x y : α, M' (Sum.inl x) (Sum.inr y) = if x = y then 1 else 0)
    (a : α) (S v : List α) :
    pfaffianList M' ((a :: S).map Sum.inl ++ v.map Sum.inr) -
      ∑ j : Fin S.length,
        (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (S.get j)) *
          pfaffianList M' ((S.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr) =
      ∑ k : Fin v.length,
        (-1 : K) ^ (S.length + k.1) * (if a = v.get k then 1 else 0) *
          pfaffianList M' (S.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr) := by
  cases htail : S.map Sum.inl ++ v.map Sum.inr with
  | nil =>
    have hS : S = [] := by
      cases S with | nil => rfl | cons _ _ => simp at htail
    have hv : v = [] := by
      cases v with | nil => rfl | cons _ _ => simp [hS] at htail
    subst hS; subst hv
    simp [pfaffianList]
  | cons b rest =>
    have hcons : (a :: S).map Sum.inl ++ v.map Sum.inr = Sum.inl a :: b :: rest := by
      simp [← htail]
    rw [hcons, pfaffianList]
    have hlen : (b :: rest).length = S.length + v.length := by
      rw [← htail, List.length_append, List.length_map, List.length_map]
    let e : Fin (S.length + v.length) ≃ Fin (b :: rest).length := finCongr hlen.symm
    rw [← Equiv.sum_comp e]
    rw [Fin.sum_univ_add]
    have hleft :
        (∑ j : Fin S.length,
          (-1 : K) ^ (e (Fin.castAdd v.length j)).1 *
            M' (Sum.inl a) ((b :: rest).get (e (Fin.castAdd v.length j))) *
            pfaffianList M' ((b :: rest).eraseIdx (e (Fin.castAdd v.length j)).1)) =
        ∑ j : Fin S.length,
          (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (S.get j)) *
            pfaffianList M' ((S.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : (e (Fin.castAdd v.length j)).1 = j.1 := rfl
      have hget : (b :: rest).get (e (Fin.castAdd v.length j)) = Sum.inl (S.get j) := by
        have hcongr : ∀ (l₁ l₂ : List (α ⊕ α)) (_ : l₁ = l₂) (i₁ i₂ : ℕ)
            (h₁ : i₁ < l₁.length) (h₂ : i₂ < l₂.length), i₁ = i₂ → l₁[i₁] = l₂[i₂] := by
          rintro _ _ rfl _ _ _ _ rfl; rfl
        rw [List.get_eq_getElem]
        rw [hcongr (b :: rest) (S.map Sum.inl ++ v.map Sum.inr) htail.symm
          (e (Fin.castAdd v.length j)).1 j.1 (e (Fin.castAdd v.length j)).2
          (by rw [List.length_append, List.length_map]; omega) hidx]
        rw [List.getElem_append_left (by simp [j.2]), List.getElem_map, List.get_eq_getElem]
      have herase : (b :: rest).eraseIdx j.1 = (S.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr := by
        rw [← htail, List.eraseIdx_append_of_lt_length (by simp [j.2]), List.eraseIdx_map]
      rw [hget, hidx, herase]
    have hright :
        (∑ k : Fin v.length,
          (-1 : K) ^ (e (Fin.natAdd S.length k)).1 *
            M' (Sum.inl a) ((b :: rest).get (e (Fin.natAdd S.length k))) *
            pfaffianList M' ((b :: rest).eraseIdx (e (Fin.natAdd S.length k)).1)) =
        ∑ k : Fin v.length,
          (-1 : K) ^ (S.length + k.1) * (if a = v.get k then 1 else 0) *
            pfaffianList M' (S.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hidx : (e (Fin.natAdd S.length k)).1 = S.length + k.1 := rfl
      have hget : (b :: rest).get (e (Fin.natAdd S.length k)) = Sum.inr (v.get k) := by
        have hcongr : ∀ (l₁ l₂ : List (α ⊕ α)) (_ : l₁ = l₂) (i₁ i₂ : ℕ)
            (h₁ : i₁ < l₁.length) (h₂ : i₂ < l₂.length), i₁ = i₂ → l₁[i₁] = l₂[i₂] := by
          rintro _ _ rfl _ _ _ _ rfl; rfl
        rw [List.get_eq_getElem]
        rw [hcongr (b :: rest) (S.map Sum.inl ++ v.map Sum.inr) htail.symm
          (e (Fin.natAdd S.length k)).1 (S.length + k.1) (e (Fin.natAdd S.length k)).2
          (by rw [List.length_append, List.length_map, List.length_map]; omega) hidx]
        rw [List.getElem_append_right (by simp)]
        simp [List.get_eq_getElem]
      have herase : (b :: rest).eraseIdx (S.length + k.1) =
          S.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr := by
        rw [← htail, List.eraseIdx_append_of_length_le (by simp)]
        simp [List.eraseIdx_map]
      rw [hget, hidx, herase, hdiag]
    rw [hleft, hright, add_sub_cancel_left]

private lemma evalKill_cons {α K : Type} [Field K]
    (M' : (α ⊕ α) → (α ⊕ α) → K)
    (hdiag : ∀ x y : α, M' (Sum.inl x) (Sum.inr y) = if x = y then 1 else 0)
    (a : α) (rest v : List α) :
    evalKill M' (a :: rest) v =
      ∑ k : Fin v.length,
        (-1 : K) ^ (rest.length + k.1) * (if a = v.get k then 1 else 0) *
          evalKill M' rest (v.eraseIdx k.1) := by
  unfold evalKill
  have hsum_flatMap : ∀ {β : Type} (L : List β) (f : β → List K),
      (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
    intro β L f
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih]
  simp only [killTerms, List.map_flatMap]
  rw [hsum_flatMap]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  have hterm : ∀ p ∈ killTerms M' rest,
      p.1 * pfaffianList M' ((a :: p.2).map Sum.inl ++ v.map Sum.inr) +
        ((List.finRange p.2.length).map fun j =>
          (- p.1 * (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j))) *
            pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr)).sum =
      p.1 * ∑ k : Fin v.length,
        (-1 : K) ^ (rest.length + k.1) * (if a = v.get k then 1 else 0) *
          pfaffianList M' (p.2.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr) := by
    intro p hp
    have hpar := (killTerms_len_parity M' rest p hp).2
    have hsign : ∀ k : ℕ, (-1 : K) ^ (p.2.length + k) = (-1 : K) ^ (rest.length + k) := by
      intro k
      have h1 : (-1 : K) ^ p.2.length = (-1 : K) ^ rest.length := by
        rw [← Nat.div_add_mod p.2.length 2, ← Nat.div_add_mod rest.length 2, hpar]
        simp [pow_add, pow_mul]
      rw [pow_add, pow_add, h1]
    have hlist_sum :
        ((List.finRange p.2.length).map fun j =>
          (- p.1 * (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j))) *
            pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr)).sum =
        - p.1 * ∑ j : Fin p.2.length,
            (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j)) *
              pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr) := by
      rw [← Fin.sum_univ_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlist_sum]
    have hstep := pfaffianList_cons_append M' hdiag a p.2 v
    calc
      p.1 * pfaffianList M' ((a :: p.2).map Sum.inl ++ v.map Sum.inr) +
          -p.1 * ∑ j : Fin p.2.length,
            (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j)) *
              pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr)
        = p.1 * (pfaffianList M' ((a :: p.2).map Sum.inl ++ v.map Sum.inr) -
            ∑ j : Fin p.2.length,
              (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j)) *
                pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr)) := by ring
      _ = p.1 * ∑ k : Fin v.length,
            (-1 : K) ^ (p.2.length + k.1) * (if a = v.get k then 1 else 0) *
              pfaffianList M' (p.2.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr) := by rw [hstep]
      _ = p.1 * ∑ k : Fin v.length,
            (-1 : K) ^ (rest.length + k.1) * (if a = v.get k then 1 else 0) *
              pfaffianList M' (p.2.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr) := by
            congr 1; refine Finset.sum_congr rfl fun k _ => by rw [hsign]
  have hcongr :
      (killTerms M' rest).map (fun p =>
        p.1 * pfaffianList M' (Sum.inl a :: p.2.map Sum.inl ++ v.map Sum.inr) +
          ((List.finRange p.2.length).map fun j =>
            (- p.1 * (-1 : K) ^ j.1 * M' (Sum.inl a) (Sum.inl (p.2.get j))) *
              pfaffianList M' ((p.2.eraseIdx j.1).map Sum.inl ++ v.map Sum.inr)).sum) =
      (killTerms M' rest).map (fun p =>
        ∑ k : Fin v.length,
          (-1 : K) ^ (rest.length + k.1) * (if a = v.get k then 1 else 0) *
            (p.1 * pfaffianList M' (p.2.map Sum.inl ++ (v.eraseIdx k.1).map Sum.inr))) := by
    refine List.map_congr_left fun p hp => ?_
    have hp' := hterm p hp
    simp only [List.map_cons] at hp'
    rw [hp', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hcongr]
  -- Swap `List.sum` and `Finset.sum`
  have hswap : ∀ (L : List (K × List α)) (F : (K × List α) → Fin v.length → K),
      (L.map fun p => ∑ k : Fin v.length, F p k).sum =
        ∑ k : Fin v.length, (L.map fun p => F p k).sum := by
    intro L F
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih, Finset.sum_add_distrib]
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpull : ∀ (L : List (K × List α)) (c : K) (g : K × List α → K),
      (L.map fun p => c * g p).sum = c * (L.map g).sum := by
    intro L c g
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih, mul_add]
  exact hpull (killTerms M' rest) _ _

private lemma evalKill_eq_zero_of_not_subset {α K : Type} [Field K]
    (M' : (α ⊕ α) → (α ⊕ α) → K)
    (hdiag : ∀ x y : α, M' (Sum.inl x) (Sum.inr y) = if x = y then 1 else 0) :
    ∀ (l v : List α), (∃ a ∈ l, a ∉ v) → evalKill M' l v = 0 := by
  intro l
  induction l with
  | nil => intro _ ⟨_, ha, _⟩; simp at ha
  | cons a rest ih =>
    intro v ⟨x, hx, hxv⟩
    rw [evalKill_cons M' hdiag]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hak : a = v.get k
    · have ha_mem : a ∈ v := hak ▸ List.get_mem v k
      have hx_rest : x ∈ rest := by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h
        · exact (hxv ha_mem).elim
        · exact h
      have hx_not_erase : x ∉ v.eraseIdx k.1 := fun h => hxv (List.mem_of_mem_eraseIdx h)
      rw [ih (v.eraseIdx k.1) ⟨x, hx_rest, hx_not_erase⟩, mul_zero]
    · rw [if_neg hak, mul_zero, zero_mul]

private lemma evalKill_diag {α K : Type} [Field K]
    (M' : (α ⊕ α) → (α ⊕ α) → K)
    (hdiag : ∀ x y : α, M' (Sum.inl x) (Sum.inr y) = if x = y then 1 else 0) :
    ∀ (v : List α), v.Nodup → evalKill M' v v = (-1 : K) ^ (v.length * (v.length - 1) / 2) := by
  intro v
  induction v with
  | nil => intro _; simp [evalKill, killTerms, pfaffianList]
  | cons a rest ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [evalKill_cons M' hdiag]
    have h0 : Fin.mk 0 (Nat.zero_lt_succ rest.length) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ rest.length⟩]
    · simp only [List.get_eq_getElem, List.getElem_cons_zero, ↓reduceIte, mul_one,
        List.eraseIdx_zero, List.tail_cons, add_zero]
      rw [ih hnd.2, ← pow_add]
      congr 1
      have htri : rest.length + rest.length * (rest.length - 1) / 2 =
          (rest.length + 1) * rest.length / 2 := by
        cases hlen : rest.length with
        | zero => simp
        | succ n =>
          have h2 : 2 ∣ (n + 1) * n := by
            rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(2 * t + 1) * t, by ring⟩
            · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          have h3 : 2 ∣ (n + 2) * (n + 1) := by
            rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
            · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
          simp only [Nat.add_sub_cancel]
          have h2e : 2 * ((n + 1) * n / 2) = (n + 1) * n := Nat.mul_div_cancel' h2
          have h3e : 2 * ((n + 2) * (n + 1) / 2) = (n + 2) * (n + 1) := Nat.mul_div_cancel' h3
          change n + 1 + (n + 1) * n / 2 = (n + 2) * (n + 1) / 2
          nlinarith
      simpa [List.length_cons] using htri
    · intro k _ hk0
      cases hk : k.1 with
      | zero => exact (hk0 (Fin.ext hk)).elim
      | succ j =>
        have hmem : (a :: rest).get k ∈ rest := by
          simp [List.get_eq_getElem, hk]
        have hne : a ≠ (a :: rest).get k := fun heq => hnd.1 (heq ▸ hmem)
        rw [if_neg hne, mul_zero, zero_mul]
    · intro hnot; exact (hnot h0).elim

private lemma evalKill_diag_ne_zero {α K : Type} [Field K]
    (M' : (α ⊕ α) → (α ⊕ α) → K)
    (hdiag : ∀ x y : α, M' (Sum.inl x) (Sum.inr y) = if x = y then 1 else 0)
    (v : List α) (hnd : v.Nodup) : evalKill M' v v ≠ 0 := by
  rw [evalKill_diag M' hdiag v hnd]
  exact pow_ne_zero _ (by norm_num)

private lemma upper_tri_solve {α K : Type} [Field K] [Fintype α]
    (E : Finset α → Finset α → K)
    (hsub : ∀ S V : Finset α, ¬ (S ⊆ V) → E S V = 0)
    (hdiag : ∀ V : Finset α, E V V ≠ 0)
    (N_max : ℕ) (f : Finset α → K) :
    ∃ γ : Finset α → K,
      (∀ S : Finset α, γ S ≠ 0 → S.card ≤ N_max ∧ S.card % 2 = 0) ∧
      ∀ V : Finset α, V.card ≤ N_max → V.card % 2 = 0 →
        f V = ∑ S : Finset α, γ S * E S V := by
  -- Define `γ` recursively on `S.card` via well-founded recursion on `Finset.card`
  have hrec : ∀ k : ℕ, ∃ γ : Finset α → K,
      (∀ S : Finset α, γ S ≠ 0 → S.card < k ∧ S.card ≤ N_max ∧ S.card % 2 = 0) ∧
      (∀ V : Finset α, V.card < k → V.card ≤ N_max → V.card % 2 = 0 →
        f V = ∑ S : Finset α, γ S * E S V) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 0, fun S h => (h rfl).elim, fun V hlt => by omega⟩
    | succ k ih =>
      obtain ⟨γ₀, hγ₀_supp, hγ₀_eq⟩ := ih
      let γ : Finset α → K := fun S =>
        if S.card = k ∧ S.card ≤ N_max ∧ S.card % 2 = 0 then
          (f S - ∑ T : Finset α, γ₀ T * E T S) * (E S S)⁻¹
        else γ₀ S
      refine ⟨γ, ?_, ?_⟩
      · intro S hS
        by_cases hcond : S.card = k ∧ S.card ≤ N_max ∧ S.card % 2 = 0
        · omega
        · simp only [γ, if_neg hcond] at hS
          obtain ⟨h1, h2, h3⟩ := hγ₀_supp S hS
          omega
      · intro V hVlt hVN hVpar
        have hVle : V.card ≤ k := by omega
        rcases lt_or_eq_of_le hVle with hlt | heq
        · rw [hγ₀_eq V hlt hVN hVpar]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hcond : S.card = k ∧ S.card ≤ N_max ∧ S.card % 2 = 0
          · have hnot : ¬ (S ⊆ V) := fun hSV => by
              have := Finset.card_le_card hSV; omega
            rw [hsub S V hnot, mul_zero, mul_zero]
          · simp [γ, if_neg hcond]
        · have hsplit :
              ∑ S : Finset α, γ S * E S V =
                γ V * E V V + ∑ S ∈ Finset.univ.erase V, γ S * E S V :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ V)).symm
          rw [hsplit]
          have hother :
              ∑ S ∈ Finset.univ.erase V, γ S * E S V =
                ∑ S : Finset α, γ₀ S * E S V := by
            have hγ₀V : γ₀ V = 0 := by
              by_contra hne
              have := (hγ₀_supp V hne).1; omega
            rw [← Finset.add_sum_erase Finset.univ (fun S => γ₀ S * E S V) (Finset.mem_univ V),
              hγ₀V, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun S hS => ?_
            by_cases hcond : S.card = k ∧ S.card ≤ N_max ∧ S.card % 2 = 0
            · have hnot : ¬ (S ⊆ V) := fun hSV => by
                have heqS := Finset.eq_of_subset_of_card_le hSV (by omega)
                exact (Finset.ne_of_mem_erase hS) heqS
              rw [hsub S V hnot, mul_zero, mul_zero]
            · simp [γ, if_neg hcond]
          rw [hother]
          have hcondV : V.card = k ∧ V.card ≤ N_max ∧ V.card % 2 = 0 := ⟨heq, hVN, hVpar⟩
          simp only [γ, if_pos hcondV]
          rw [mul_assoc, inv_mul_cancel₀ (hdiag V), mul_one, sub_add_cancel]
  obtain ⟨γ, hsupp, heq⟩ := hrec (N_max + 1)
  exact ⟨γ, fun S hS => ⟨(hsupp S hS).2.1, (hsupp S hS).2.2⟩,
    fun V hVN hVpar => heq V (by omega) hVN hVpar⟩

private lemma pfaffianList_map_pullback {α β K : Type} [Field K]
    (g : α → β) (M : β → β → K) :
    ∀ (l : List α), pfaffianList (fun x y => M (g x) (g y)) l = pfaffianList M (l.map g) := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    cases l with
    | nil => simp [pfaffianList]
    | cons a l1 =>
      cases l1 with
      | nil => simp [pfaffianList]
      | cons b rest =>
        simp only [List.map_cons, pfaffianList]
        let e0 : Fin (b :: rest).length ≃ Fin (g b :: rest.map g).length :=
          finCongr (by simp)
        conv_rhs => rw [← Equiv.sum_comp e0]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlen_lt : ((b :: rest).eraseIdx j.1).length < n := by
          have hj := j.2
          simp only [List.length_cons] at hn hj
          simp only [List.length_eraseIdx, List.length_cons, if_pos hj]
          omega
        have hget : (g b :: rest.map g).get (e0 j) = g ((b :: rest).get j) := by
          change ((b :: rest).map g).get (finCongr (List.length_map g).symm j) = g ((b :: rest).get j)
          simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast, List.getElem_map]
        have her : (g b :: rest.map g).eraseIdx (e0 j).1 =
            ((b :: rest).eraseIdx j.1).map g := by
          change ((b :: rest).map g).eraseIdx j.1 = ((b :: rest).eraseIdx j.1).map g
          exact List.eraseIdx_map g (b :: rest) j.1
        rw [hget, her, ih _ hlen_lt _ rfl]
        rfl

private lemma pfaffian_lifted_expand {K : Type} [Field K]
    (s M_gen : ℕ) (z : Fin s → K) (ξ : Fin (s * M_gen) → K)
    (B : (Fin s × Fin M_gen) → Fin (s * M_gen) → K)
    (hBA : ∀ a b : Fin s × Fin M_gen,
      ∑ κ : Fin (s * M_gen), B a κ * cauchyKernel (ξ κ) (z b.1) 0 b.2.1 =
        if a = b then 1 else 0)
    (_hdisj : ∀ i κ, z i ≠ ξ κ)
    (M' : ((Fin s × Fin M_gen) ⊕ (Fin s × Fin M_gen)) →
          ((Fin s × Fin M_gen) ⊕ (Fin s × Fin M_gen)) → K)
    (hM'_ll : ∀ a b, M' (Sum.inl a) (Sum.inl b) =
      ∑ κ₁ : Fin (s * M_gen), ∑ κ₂ : Fin (s * M_gen),
        B a κ₁ * B b κ₂ *
          cauchyPairEntry (Fin.append z ξ) (Fin.natAdd s κ₁, 0) (Fin.natAdd s κ₂, 0))
    (hM'_lr : ∀ a b, M' (Sum.inl a) (Sum.inr b) = if a = b then 1 else 0)
    (hM'_rl : ∀ b a, M' (Sum.inr b) (Sum.inl a) = if a = b then -1 else 0)
    (hM'_rr : ∀ a b, M' (Sum.inr a) (Sum.inr b) =
      cauchyPairEntry (Fin.append z ξ) (Fin.castAdd (s * M_gen) a.1, a.2.1)
        (Fin.castAdd (s * M_gen) b.1, b.2.1))
    (S : List (Fin s × Fin M_gen)) :
    ∃ β : Finset (Fin (s * M_gen)) → K,
      (∀ T, β T ≠ 0 → T.card = S.length) ∧
      ∀ v : List (Fin s × Fin M_gen),
        pfaffianList M' (S.map Sum.inl ++ v.map Sum.inr) =
          ∑ T : Finset (Fin (s * M_gen)), β T *
            pfaffianList (cauchyPairEntry (Fin.append z ξ))
              (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                v.map fun b => (Fin.castAdd (s * M_gen) b.1, b.2.1)) := by
  let ν := s * M_gen
  let zAll : Fin (s + ν) → K := Fin.append z ξ
  let P0 := cauchyPairEntry zAll
  have hP0_self : ∀ x, P0 x x = 0 := cauchyPairEntry_self zAll
  have hP0_skew : ∀ x y, P0 y x = - P0 x y := cauchyPairEntry_skew zAll
  -- For each injective `f : Fin S.length → Fin ν`, compute the permutation sign to `T.sort`
  let fPermSign : (Fin S.length → Fin ν) → K := fun f =>
    if h : Function.Injective f then
      let T : Finset (Fin ν) := Finset.univ.image f
      have hcard : (T.sort (· ≤ ·)).length = S.length := by
        rw [Finset.length_sort, Finset.card_image_of_injective _ h, Finset.card_fin]
      let g : Fin S.length → Fin ν := fun i => (T.sort (· ≤ ·)).get (finCongr hcard.symm i)
      have hg_bij : Function.Bijective (fun i : Fin S.length =>
          (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : T)) := by
        refine ⟨fun i j hij => h (congrArg Subtype.val hij), fun ⟨y, hy⟩ => ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨i, rfl⟩
      have hsort_nodup : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
      have hg_inj : Function.Injective g := by
        intro i j hij
        have := (List.nodup_iff_injective_get.mp hsort_nodup) hij
        exact (finCongr hcard.symm).injective this
      have hg_mem : ∀ i, g i ∈ T := fun i =>
        (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
      have hg_bij2 : Function.Bijective (fun i : Fin S.length => (⟨g i, hg_mem i⟩ : T)) :=
        (Fintype.bijective_iff_injective_and_card (fun i : Fin S.length => (⟨g i, hg_mem i⟩ : T))).mpr
          ⟨fun i j hij => hg_inj (congrArg Subtype.val hij), by
            rw [Fintype.card_fin, Fintype.card_coe, Finset.card_image_of_injective _ h,
              Finset.card_fin]⟩
      let σ : Equiv.Perm (Fin S.length) :=
        (Equiv.ofBijective _ hg_bij).trans (Equiv.ofBijective _ hg_bij2).symm
      (Equiv.Perm.sign σ : K)
    else 0
  let β : Finset (Fin ν) → K := fun T =>
    ∑ f : Fin S.length → Fin ν,
      if Finset.univ.image f = T ∧ Function.Injective f then
        (∏ i : Fin S.length, B (S.get i) (f i)) * fPermSign f
      else 0
  refine ⟨β, ?_, ?_⟩
  · intro T hT
    by_contra hne
    apply hT
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [if_neg]
    rintro ⟨rfl, hinj⟩
    exact hne (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin])
  · intro v
    -- Build finite carrier `β0 := Fin (s + ν) × Fin (M_gen + 1)` so `hMultilin` applies!
    let β0 := Fin (s + ν) × Fin (M_gen + 1)
    let emb : β0 → Fin (s + ν) × ℕ := fun x => (x.1, x.2.1)
    let M0 : β0 → β0 → K := fun x y => P0 (emb x) (emb y)
    let Llen := S.length + v.length
    let c : Fin Llen → β0 → K := fun idx x =>
      Fin.addCases
        (m := S.length) (n := v.length)
        (fun i =>
          if h : ∃ κ : Fin ν, x = (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩) then
            B (S.get i) h.choose
          else 0)
        (fun j =>
          if x = (Fin.castAdd ν (v.get j).1, ⟨(v.get j).2.1, Nat.lt_succ_of_lt (v.get j).2.2⟩)
          then 1 else 0)
        idx
    have hsum_c : ∀ i j : Fin Llen,
        ∑ a : β0, ∑ b : β0, c i a * c j b * M0 a b =
          M' ((S.map Sum.inl ++ v.map Sum.inr).get (finCongr (by simp [Llen]) i))
             ((S.map Sum.inl ++ v.map Sum.inr).get (finCongr (by simp [Llen]) j)) := by
      have hleft_sum : ∀ (i : Fin S.length) (F : β0 → K),
          ∑ a : β0, c (Fin.castAdd v.length i) a * F a =
            ∑ κ : Fin ν, B (S.get i) κ * F (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩) := by
        intro i F
        let g0 : Fin ν → β0 := fun κ => (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩)
        have hg0_inj : Function.Injective g0 := fun κ₁ κ₂ h => by
          have := congrArg (fun p : β0 => p.1.1) h
          simp only [g0, Fin.val_natAdd] at this
          exact Fin.ext (by omega)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g0))]
        · rw [Finset.sum_image (fun x _ y _ h => hg0_inj h)]
          refine Finset.sum_congr rfl fun κ _ => ?_
          have hex : ∃ κ' : Fin ν, g0 κ = (Fin.natAdd s κ', ⟨0, Nat.zero_lt_succ M_gen⟩) :=
            ⟨κ, rfl⟩
          have hch : hex.choose = κ := hg0_inj hex.choose_spec.symm
          simp only [c, Fin.addCases_left, dif_pos hex, hch, g0]
        · intro a _ ha
          have hno : ¬ ∃ κ : Fin ν, a = (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩) := by
            rintro ⟨κ, rfl⟩
            exact ha (Finset.mem_image_of_mem g0 (Finset.mem_univ κ))
          simp only [c, Fin.addCases_left, dif_neg hno, zero_mul]
      have hright_sum : ∀ (j : Fin v.length) (F : β0 → K),
          ∑ a : β0, c (Fin.natAdd S.length j) a * F a =
            F (Fin.castAdd ν (v.get j).1, ⟨(v.get j).2.1, Nat.lt_succ_of_lt (v.get j).2.2⟩) := by
        intro j F
        rw [Finset.sum_eq_single
          (Fin.castAdd ν (v.get j).1, ⟨(v.get j).2.1, Nat.lt_succ_of_lt (v.get j).2.2⟩)]
        · simp [c]
        · intro a _ hne
          simp only [c, Fin.addCases_right, if_neg hne, zero_mul]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have hget_l : ∀ i : Fin S.length,
          (S.map Sum.inl ++ v.map Sum.inr).get (finCongr (by simp) (Fin.castAdd v.length i)) =
            Sum.inl (S.get i) := by
        intro i
        simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        rw [List.getElem_append_left (by simp [i.2])]
        simp
      have hget_r : ∀ j : Fin v.length,
          (S.map Sum.inl ++ v.map Sum.inr).get (finCongr (by simp) (Fin.natAdd S.length j)) =
            Sum.inr (v.get j) := by
        intro j
        simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        rw [List.getElem_append_right (by simp)]
        simp
      have hP0_lr : ∀ (κ : Fin ν) (b : Fin s × Fin M_gen),
          P0 (Fin.natAdd s κ, 0) (Fin.castAdd ν b.1, b.2.1) =
            cauchyKernel (ξ κ) (z b.1) 0 b.2.1 := by
        intro κ b
        have hne : Fin.natAdd s κ ≠ Fin.castAdd ν b.1 := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [P0, cauchyPairEntry, hne, zAll, Fin.append_right, Fin.append_left]
      intro i j
      refine Fin.addCases (m := S.length) (n := v.length) ?_ ?_ i
      · intro i₁
        refine Fin.addCases (m := S.length) (n := v.length) ?_ ?_ j
        · intro j₁
          rw [hget_l, hget_l, hM'_ll]
          conv_lhs =>
            arg 2; ext a
            simp only [mul_assoc]
            rw [← Finset.mul_sum]
          rw [hleft_sum i₁]
          refine Finset.sum_congr rfl fun κ₁ _ => ?_
          rw [hleft_sum j₁, Finset.mul_sum]
          refine Finset.sum_congr rfl fun κ₂ _ => ?_
          simp only [M0, emb]; ring
        · intro j₂
          rw [hget_l, hget_r, hM'_lr]
          conv_lhs =>
            arg 2; ext a
            simp only [mul_assoc]
            rw [← Finset.mul_sum]
          rw [hleft_sum i₁]
          simp only [hright_sum j₂, M0, emb, hP0_lr]
          exact hBA (S.get i₁) (v.get j₂)
      · intro i₂
        refine Fin.addCases (m := S.length) (n := v.length) ?_ ?_ j
        · intro j₁
          rw [hget_r, hget_l, hM'_rl]
          conv_lhs =>
            arg 2; ext a
            simp only [mul_assoc]
            rw [← Finset.mul_sum]
          rw [hright_sum i₂, hleft_sum j₁]
          simp only [M0, emb]
          have hflip : ∀ κ : Fin ν,
              P0 (Fin.castAdd ν (v.get i₂).1, (v.get i₂).2.1) (Fin.natAdd s κ, 0) =
                - cauchyKernel (ξ κ) (z (v.get i₂).1) 0 (v.get i₂).2.1 := by
            intro κ
            rw [hP0_skew, hP0_lr]
          simp only [hflip, mul_neg, Finset.sum_neg_distrib]
          rw [hBA (S.get j₁) (v.get i₂)]
          split_ifs <;> ring
        · intro j₂
          rw [hget_r, hget_r, hM'_rr]
          conv_lhs =>
            arg 2; ext a
            simp only [mul_assoc]
            rw [← Finset.mul_sum]
          rw [hright_sum i₂, hright_sum j₂]
    have hpf_eq :
        pfaffianList M' (S.map Sum.inl ++ v.map Sum.inr) =
          pfaffianList (fun i j : Fin Llen => ∑ a : β0, ∑ b : β0, c i a * c j b * M0 a b)
            (List.finRange Llen) := by
      have hmap : S.map Sum.inl ++ v.map Sum.inr =
          (List.finRange Llen).map
            (fun i => (S.map Sum.inl ++ v.map Sum.inr).get (finCongr (by simp [Llen]) i)) := by
        apply List.ext_getElem
        · simp [Llen]
        · intro n h1 h2; simp [List.get_eq_getElem]
      conv_lhs => rw [hmap]
      rw [← pfaffianList_map_pullback]
      congr 1; funext i j; exact (hsum_c i j).symm
    rw [hpf_eq, local_conc_step1.2.2.2.1 M0 Llen c]
    -- Collapse `f : Fin Llen → β0` onto pairs `(fL : Fin S.length → Fin ν)` with fixed right half
    let rTarget : Fin v.length → β0 := fun j =>
      (Fin.castAdd ν (v.get j).1, ⟨(v.get j).2.1, Nat.lt_succ_of_lt (v.get j).2.2⟩)
    let liftF : (Fin S.length → Fin ν) → (Fin Llen → β0) := fun fL =>
      Fin.addCases (m := S.length) (n := v.length)
        (fun i => (Fin.natAdd s (fL i), ⟨0, Nat.zero_lt_succ M_gen⟩))
        rTarget
    have hlift_inj : Function.Injective liftF := by
      intro f₁ f₂ heq
      funext i
      have hi := congrFun heq (Fin.castAdd v.length i)
      simp only [liftF, Fin.addCases_left] at hi
      have hv := congrArg (fun p : β0 => p.1.1) hi
      simp only [Fin.val_natAdd] at hv
      exact Fin.ext (by omega)
    have hprod_collapse :
        ∑ f : Fin Llen → β0, (∏ i : Fin Llen, c i (f i)) * pfaffianList M0 (List.ofFn f) =
        ∑ fL : Fin S.length → Fin ν,
          (∏ i : Fin S.length, B (S.get i) (fL i)) *
            pfaffianList M0 (List.ofFn (liftF fL)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftF))]
      · rw [Finset.sum_image (fun x _ y _ h => hlift_inj h)]
        refine Finset.sum_congr rfl fun fL _ => ?_
        congr 1
        rw [Fin.prod_univ_add]
        have hL : ∀ i : Fin S.length,
            c (Fin.castAdd v.length i) (liftF fL (Fin.castAdd v.length i)) = B (S.get i) (fL i) := by
          intro i
          have hex : ∃ κ : Fin ν,
              ((Fin.natAdd s (fL i), ⟨0, Nat.zero_lt_succ M_gen⟩) : β0) =
                (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩) := ⟨fL i, rfl⟩
          have hch : hex.choose = fL i := by
            have := congrArg (fun p : β0 => p.1.1) hex.choose_spec
            simp only [Fin.val_natAdd] at this
            exact Fin.ext (by omega)
          simp only [c, liftF, Fin.addCases_left, dif_pos hex, hch]
        have hR : ∀ j : Fin v.length,
            c (Fin.natAdd S.length j) (liftF fL (Fin.natAdd S.length j)) = 1 := by
          intro j
          simp [c, liftF, rTarget]
        simp [hL, hR]
      · intro f _ hf
        suffices h0 : ∏ i : Fin Llen, c i (f i) = 0 by rw [h0, zero_mul]
        by_contra hne
        have hne' : ∀ i : Fin Llen, c i (f i) ≠ 0 := fun i => fun hci =>
          hne (Finset.prod_eq_zero (Finset.mem_univ i) hci)
        have hL : ∀ i : Fin S.length, ∃ κ : Fin ν,
            f (Fin.castAdd v.length i) = (Fin.natAdd s κ, ⟨0, Nat.zero_lt_succ M_gen⟩) := by
          intro i
          have hi := hne' (Fin.castAdd v.length i)
          simp only [c, Fin.addCases_left] at hi
          by_contra hno
          rw [dif_neg hno] at hi
          exact hi rfl
        have hR : ∀ j : Fin v.length, f (Fin.natAdd S.length j) = rTarget j := by
          intro j
          have hj := hne' (Fin.natAdd S.length j)
          simp only [c, Fin.addCases_right] at hj
          by_contra hno
          rw [if_neg hno] at hj
          exact hj rfl
        apply hf
        refine Finset.mem_image.mpr ⟨fun i => (hL i).choose, Finset.mem_univ _, ?_⟩
        funext idx
        refine Fin.addCases (m := S.length) (n := v.length) ?_ ?_ idx
        · intro i; simp only [liftF, Fin.addCases_left]; exact (hL i).choose_spec.symm
        · intro j; simp only [liftF, Fin.addCases_right]; exact (hR j).symm
    rw [hprod_collapse]
    -- Convert `pfaffianList M0 (List.ofFn (liftF fL))` back to `P0` and sort `fL`
    have hM0_to_P0 : ∀ l : List β0, pfaffianList M0 l = pfaffianList P0 (l.map emb) :=
      fun l => pfaffianList_map_pullback emb P0 l
    have hterm_sort : ∀ fL : Fin S.length → Fin ν,
        pfaffianList M0 (List.ofFn (liftF fL)) =
          if Function.Injective fL then
            fPermSign fL *
              pfaffianList P0
                ((((Finset.univ.image fL).sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                  v.map fun b => (Fin.castAdd ν b.1, b.2.1))
          else 0 := by
      intro fL
      rw [hM0_to_P0, List.map_ofFn]
      by_cases hinj : Function.Injective fL
      · rw [if_pos hinj]
        let T : Finset (Fin ν) := Finset.univ.image fL
        have hcard : (T.sort (· ≤ ·)).length = S.length := by
          rw [Finset.length_sort, Finset.card_image_of_injective _ hinj, Finset.card_fin]
        let g : Fin S.length → Fin ν := fun i => (T.sort (· ≤ ·)).get (finCongr hcard.symm i)
        have hsort_nodup : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
        have hg_inj : Function.Injective g := by
          intro i j hij
          exact (finCongr hcard.symm).injective ((List.nodup_iff_injective_get.mp hsort_nodup) hij)
        have hg_mem : ∀ i, g i ∈ T := fun i => (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
        have hbij1 : Function.Bijective (fun i : Fin S.length =>
            (⟨fL i, Finset.mem_image_of_mem fL (Finset.mem_univ i)⟩ : T)) :=
          ⟨fun i j hij => hinj (congrArg Subtype.val hij), fun ⟨y, hy⟩ => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
        have hbij2 : Function.Bijective (fun i : Fin S.length => (⟨g i, hg_mem i⟩ : T)) :=
          (Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun i j hij => hg_inj (congrArg Subtype.val hij), by
              rw [Fintype.card_fin, Fintype.card_coe, Finset.card_image_of_injective _ hinj,
                Finset.card_fin]⟩
        let σ : Equiv.Perm (Fin S.length) :=
          (Equiv.ofBijective _ hbij1).trans (Equiv.ofBijective _ hbij2).symm
        have hfL_eq : ∀ i, fL i = g (σ i) := by
          intro i
          have h1 : (⟨g (σ i), hg_mem (σ i)⟩ : T) =
              ⟨fL i, Finset.mem_image_of_mem fL (Finset.mem_univ i)⟩ :=
            (Equiv.ofBijective _ hbij2).apply_symm_apply _
          exact (congrArg Subtype.val h1).symm
        let σFull : Equiv.Perm (Fin Llen) :=
          finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin v.length))).trans finSumFinEquiv)
        let baseVec : Fin Llen → Fin (s + ν) × ℕ :=
          Fin.addCases (m := S.length) (n := v.length)
            (fun i => (Fin.natAdd s (g i), 0))
            (fun j => (Fin.castAdd ν (v.get j).1, (v.get j).2.1))
        have hcomp : emb ∘ liftF fL = baseVec ∘ σFull := by
          funext idx
          refine Fin.addCases (m := S.length) (n := v.length) ?_ ?_ idx
          · intro i
            have hσ : σFull (Fin.castAdd v.length i) = Fin.castAdd v.length (σ i) := by
              dsimp only [σFull, Llen]
              rw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
              simp
            simp only [Function.comp_apply, hσ, liftF, emb, baseVec, Fin.addCases_left, hfL_eq i]
          · intro j
            have hσ : σFull (Fin.natAdd S.length j) = Fin.natAdd S.length j := by
              dsimp only [σFull, Llen]
              rw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
              simp
            simp only [Function.comp_apply, hσ, liftF, emb, rTarget, baseVec, Fin.addCases_right]
        have hsign_full : Equiv.Perm.sign σFull = Equiv.Perm.sign σ := by
          have h1 : σFull = Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr σ 1) := by
            ext idx; rfl
          rw [h1, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, mul_one]
        have hbase_list :
            List.ofFn baseVec =
              ((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                v.map fun b => (Fin.castAdd ν b.1, b.2.1) := by
          apply List.ext_getElem
          · simp [Llen, hcard]
          · intro n hn1 hn2
            simp only [List.getElem_ofFn]
            have hnL : n < Llen := by simpa [Llen] using hn1
            by_cases hlt : n < S.length
            · have hidx : (⟨n, hnL⟩ : Fin Llen) = Fin.castAdd v.length ⟨n, hlt⟩ := by
                apply Fin.ext; rfl
              rw [show (⟨n, _⟩ : Fin Llen) = Fin.castAdd v.length ⟨n, hlt⟩ from hidx]
              simp only [baseVec, Fin.addCases_left]
              rw [List.getElem_append_left (by simp [hcard, hlt])]
              simp [g, List.get_eq_getElem]
            · have hge : S.length ≤ n := Nat.le_of_not_lt hlt
              have hlt2 : n - S.length < v.length := by simp [Llen] at hnL; omega
              have hidx : (⟨n, hnL⟩ : Fin Llen) = Fin.natAdd S.length ⟨n - S.length, hlt2⟩ := by
                apply Fin.ext; simp; omega
              rw [show (⟨n, _⟩ : Fin Llen) = Fin.natAdd S.length ⟨n - S.length, hlt2⟩ from hidx]
              simp only [baseVec, Fin.addCases_right]
              rw [List.getElem_append_right (by simp [hcard, hge])]
              simp [hcard, List.get_eq_getElem]
        have hsign_eq : fPermSign fL = (Equiv.Perm.sign σ : K) := by
          simp only [fPermSign, dif_pos hinj]
          rfl
        rw [hcomp, local_conc_step1.2.2.2.2.2.2 P0 hP0_skew baseVec σFull, hsign_full, hbase_list, hsign_eq]
      · rw [if_neg hinj]
        have hdup : ∃ i j : Fin S.length, i ≠ j ∧ fL i = fL j := by
          by_contra hall; push Not at hall
          exact hinj fun i j hij => by_contra fun hne => hall i j hne hij
        obtain ⟨i, j, hij, heq⟩ := hdup
        refine local_conc_step1.2.2.2.2.2.1 P0 hP0_self hP0_skew (emb ∘ liftF fL)
          (i := Fin.castAdd v.length i) (j := Fin.castAdd v.length j)
          (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) ?_
        simp [liftF, emb, heq]
    -- Group sum over `fL` by `T = Finset.univ.image fL`
    simp_rw [hterm_sort]
    have hgroup :
        ∑ fL : Fin S.length → Fin ν,
          (∏ i : Fin S.length, B (S.get i) (fL i)) *
            (if Function.Injective fL then
              fPermSign fL *
                pfaffianList P0
                  ((((Finset.univ.image fL).sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                    v.map fun b => (Fin.castAdd ν b.1, b.2.1))
            else 0) =
        ∑ T : Finset (Fin ν),
          (∑ fL : Fin S.length → Fin ν,
            if Finset.univ.image fL = T ∧ Function.Injective fL then
              (∏ i : Fin S.length, B (S.get i) (fL i)) * fPermSign fL
            else 0) *
          pfaffianList P0
            (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
              v.map fun b => (Fin.castAdd ν b.1, b.2.1)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun fL _ => ?_
      rw [Finset.sum_eq_single (Finset.univ.image fL)]
      · by_cases hinj : Function.Injective fL
        · simp [hinj, mul_assoc]
        · simp [hinj]
      · intro T _ hne
        rw [if_neg (fun h => hne h.1.symm), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    exact hgroup

private lemma part2_planting_span :
    ∀ (K : Type) [Field K] (s M_gen : ℕ), 1 ≤ s → 1 ≤ M_gen →
      let ν := s * M_gen
      ∀ (z : Fin s → K) (ξ : Fin ν → K),
        Function.Injective z → Function.Injective ξ → (∀ i κ, z i ≠ ξ κ) →
        ∀ (h : Fin s → ℕ), (∀ i, h i < 2 * M_gen) → (∑ i : Fin s, h i) % 2 = 0 →
        ∀ (L : (∀ i : Fin s, StrictPart (h i)) → K),
          ∃ α : Finset (Fin ν) → K,
            (∀ T : Finset (Fin ν), α T ≠ 0 →
              T.card ≤ (∑ i : Fin s, Nat.sqrt (h i)) ∧ T.card % 2 = 0) ∧
            ∀ I : ∀ i : Fin s, StrictPart (h i),
              L I = ∑ T : Finset (Fin ν), α T *
                pfaffianList (cauchyPairEntry (Fin.append z ξ))
                  (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                    (List.finRange s).flatMap fun i =>
                      ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m)) := by
  intro K _ s M_gen hs hM ν z ξ hz hξ hdisj h hh hpar L
  obtain ⟨B, hBA⟩ := confluent_cauchy_left_inv s M_gen hs hM z ξ hz hξ hdisj
  let α0 := Fin s × Fin M_gen
  let zAll : Fin (s + ν) → K := Fin.append z ξ
  let M' : (α0 ⊕ α0) → (α0 ⊕ α0) → K := fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b =>
      ∑ κ₁ : Fin ν, ∑ κ₂ : Fin ν,
        B a κ₁ * B b κ₂ * cauchyPairEntry zAll (Fin.natAdd s κ₁, 0) (Fin.natAdd s κ₂, 0)
    | Sum.inl a, Sum.inr b => if a = b then 1 else 0
    | Sum.inr b, Sum.inl a => if a = b then -1 else 0
    | Sum.inr a, Sum.inr b =>
      cauchyPairEntry zAll (Fin.castAdd ν a.1, a.2.1) (Fin.castAdd ν b.1, b.2.1)
  have hdiag : ∀ a b : α0, M' (Sum.inl a) (Sum.inr b) =
      @ite K (a = b) (Classical.propDecidable _) 1 0 := by
    intro a b; by_cases h : a = b <;> simp [M', h]
  -- Canonical list for `S : Finset α0` matching `(List.finRange s).flatMap ...`
  let sortA : Finset α0 → List α0 := fun S =>
    (List.finRange s).flatMap fun i =>
      (((S.filter fun p => p.1 = i).image fun p => p.2.1).sort (· ≤ ·)).attach.map fun m =>
        (i, ⟨m.1, by
          have hm := (Finset.mem_sort (· ≤ ·)).mp m.2
          obtain ⟨p, _, hp_val⟩ := Finset.mem_image.mp hm
          exact hp_val ▸ p.2.2⟩)
  have hsortA_mem : ∀ (S : Finset α0) (p : α0), p ∈ sortA S ↔ p ∈ S := by
    intro S ⟨i, m⟩
    simp only [sortA, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_attach, Subtype.exists]
    constructor
    · rintro ⟨i', m', hm', hpair⟩
      have hi_eq : i' = i := congrArg Prod.fst hpair
      have hm_val : m' = m.1 := congrArg (fun p : α0 => p.2.1) hpair
      subst hi_eq
      have hm_in := (Finset.mem_sort (· ≤ ·)).mp hm'
      obtain ⟨p, hp, hp_val⟩ := Finset.mem_image.mp hm_in
      simp only [Finset.mem_filter] at hp
      have hp_eq : p = (i', m) := by
        cases p with | mk pi pm =>
        simp only at hp hp_val
        have h1 : pi = i' := hp.2
        have h2 : pm = m := Fin.ext (hp_val.trans hm_val)
        rw [h1, h2]
      exact hp_eq ▸ hp.1
    · intro hp
      refine ⟨i, m.1, ?_, ?_⟩
      · rw [Finset.mem_sort]
        exact Finset.mem_image.mpr ⟨(i, m), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
      · exact Prod.ext rfl (Fin.ext rfl)
  have hsortA_nodup : ∀ S : Finset α0, (sortA S).Nodup := by
    intro S
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · refine List.Nodup.map ?_ (List.nodup_attach.mpr (Finset.sort_nodup _ _))
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      exact Subtype.ext (congrArg (fun p : α0 => p.2.1) hab)
    · refine (List.nodup_finRange s).imp_of_mem ?_
      intro i j _ _ hij p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hij (congrArg Prod.fst h2).symm
  -- Embed `I : ∀ i, StrictPart (h i)` into `Finset α0`
  have hmem_lt : ∀ (i : Fin s) (I : StrictPart (h i)) (m : ℕ), m ∈ I.1 → m < M_gen := by
    intro i I m hm
    have hle := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hm
    have := hh i
    have := I.2
    omega
  let toSet : (∀ i : Fin s, StrictPart (h i)) → Finset α0 := fun I =>
    Finset.univ.biUnion fun i : Fin s =>
      (I i).1.attach.image fun m => (i, ⟨m.1, hmem_lt i (I i) m.1 m.2⟩)
  have htoSet_inj : Function.Injective toSet := by
    intro I J hIJ
    funext i
    apply Subtype.ext
    ext m
    constructor
    · intro hm
      have hmem : (i, ⟨m, hmem_lt i (I i) m hm⟩) ∈ toSet J := by
        rw [← hIJ]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩⟩
      obtain ⟨i', _, hm_img⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨⟨m', hm'⟩, _, heq⟩ := Finset.mem_image.mp hm_img
      have hi : i' = i := congrArg Prod.fst heq
      subst hi
      have hm_eq : m' = m := congrArg (fun p : α0 => p.2.1) heq
      exact hm_eq ▸ hm'
    · intro hm
      have hmem : (i, ⟨m, hmem_lt i (J i) m hm⟩) ∈ toSet I := by
        rw [hIJ]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩⟩
      obtain ⟨i', _, hm_img⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨⟨m', hm'⟩, _, heq⟩ := Finset.mem_image.mp hm_img
      have hi : i' = i := congrArg Prod.fst heq
      subst hi
      have hm_eq : m' = m := congrArg (fun p : α0 => p.2.1) heq
      exact hm_eq ▸ hm'
  have htoSet_card : ∀ I : ∀ i : Fin s, StrictPart (h i),
      (toSet I).card = ∑ i : Fin s, (I i).1.card := by
    intro I
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro ⟨a, _⟩ ⟨b, _⟩ hab
      exact Subtype.ext (congrArg (fun p : α0 => p.2.1) hab)
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
      exact hij (congrArg Prod.fst h2).symm
  have htoSet_list : ∀ I : ∀ i : Fin s, StrictPart (h i),
      (sortA (toSet I)).map (fun b => (Fin.castAdd ν b.1, b.2.1)) =
        (List.finRange s).flatMap fun i =>
          ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m) := by
    intro I
    simp only [sortA, List.map_flatMap, List.map_map, Function.comp_def]
    refine List.flatMap_congr fun i _ => ?_
    have hfilt : ((toSet I).filter fun p => p.1 = i).image (fun p => p.2.1) = (I i).1 := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, toSet, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_attach, Subtype.exists]
      constructor
      · rintro ⟨⟨i', m'⟩, ⟨⟨j, a, ha, hpair⟩, hi'⟩, rfl⟩
        have h1 : j = i' := congrArg Prod.fst hpair
        have h2 : a = m'.1 := congrArg (fun p : α0 => p.2.1) hpair
        subst h1; subst hi'; exact h2 ▸ ha
      · intro hm
        exact ⟨(i, ⟨m, hmem_lt i (I i) m hm⟩),
          ⟨⟨i, m, hm, rfl⟩, rfl⟩, rfl⟩
    rw [hfilt]
    exact List.attach_map_val
  let N_max := ∑ i : Fin s, Nat.sqrt (h i)
  have htoSet_le : ∀ I : ∀ i : Fin s, StrictPart (h i), (toSet I).card ≤ N_max := by
    intro I
    rw [htoSet_card I]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.le_sqrt.mpr (by simpa [sq] using strictPart_card_sq_le (h i) (I i))
  have htoSet_par : ∀ I : ∀ i : Fin s, StrictPart (h i), (toSet I).card % 2 = 0 := by
    intro I
    rw [htoSet_card I]
    have hmod : ∀ i : Fin s, (I i).1.card % 2 = (h i) % 2 := by
      intro i
      have hI := (I i).2
      have h2 : ∑ m ∈ (I i).1, (2 * m + 1) = 2 * (∑ m ∈ (I i).1, m) + (I i).1.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    have hsum_mod : (∑ i : Fin s, (I i).1.card) % 2 = (∑ i : Fin s, h i) % 2 := by
      conv_lhs => rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hmod i
    rw [hsum_mod, hpar]
  -- Solve the upper-triangular system on `Finset α0`
  let f : Finset α0 → K := fun V =>
    if h : ∃ I : ∀ i : Fin s, StrictPart (h i), toSet I = V then L h.choose else 0
  have hf_toSet : ∀ I, f (toSet I) = L I := by
    intro I
    have hex : ∃ I', toSet I' = toSet I := ⟨I, rfl⟩
    simp only [f, dif_pos hex]
    congr 1
    exact htoSet_inj hex.choose_spec
  let E : Finset α0 → Finset α0 → K := fun S V => evalKill M' (sortA S) (sortA V)
  have hE_sub : ∀ S V : Finset α0, ¬ (S ⊆ V) → E S V = 0 := by
    intro S V hnot
    obtain ⟨p, hpS, hpV⟩ := Finset.not_subset.mp hnot
    exact evalKill_eq_zero_of_not_subset M' hdiag (sortA S) (sortA V)
      ⟨p, (hsortA_mem S p).mpr hpS, fun h => hpV ((hsortA_mem V p).mp h)⟩
  have hE_diag : ∀ V : Finset α0, E V V ≠ 0 := fun V =>
    evalKill_diag_ne_zero M' hdiag (sortA V) (hsortA_nodup V)
  obtain ⟨γ, hγ_supp, hγ_eq⟩ := upper_tri_solve E hE_sub hE_diag N_max f
  -- For each `S_list : List α0`, expand `pfaffianList M' (S_list.map inl ++ v.map inr)`
  have hexp : ∀ S_list : List α0,
      ∃ β : Finset (Fin ν) → K,
        (∀ T, β T ≠ 0 → T.card = S_list.length) ∧
        ∀ v : List α0,
          pfaffianList M' (S_list.map Sum.inl ++ v.map Sum.inr) =
            ∑ T : Finset (Fin ν), β T *
              pfaffianList (cauchyPairEntry zAll)
                (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                  v.map fun b => (Fin.castAdd ν b.1, b.2.1)) :=
    fun S_list => pfaffian_lifted_expand s M_gen z ξ B hBA hdisj M'
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) S_list
  let βOf : List α0 → Finset (Fin ν) → K := fun S_list => (hexp S_list).choose
  have hβOf_card : ∀ S_list T, βOf S_list T ≠ 0 → T.card = S_list.length :=
    fun S_list => (hexp S_list).choose_spec.1
  have hβOf_eq : ∀ (S_list v : List α0),
      pfaffianList M' (S_list.map Sum.inl ++ v.map Sum.inr) =
        ∑ T : Finset (Fin ν), βOf S_list T *
          pfaffianList (cauchyPairEntry zAll)
            (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
              v.map fun b => (Fin.castAdd ν b.1, b.2.1)) :=
    fun S_list => (hexp S_list).choose_spec.2
  let α : Finset (Fin ν) → K := fun T =>
    ∑ S : Finset α0, γ S * ((killTerms M' (sortA S)).map fun p => p.1 * βOf p.2 T).sum
  refine ⟨α, ?_, ?_⟩
  · intro T hT
    -- Some `S` with `γ S ≠ 0` and some `p ∈ killTerms M' (sortA S)` has `βOf p.2 T ≠ 0`
    have hexS : ∃ S : Finset α0,
        γ S * ((killTerms M' (sortA S)).map fun p => p.1 * βOf p.2 T).sum ≠ 0 := by
      by_contra hall; push Not at hall
      exact hT (Finset.sum_eq_zero fun S _ => hall S)
    obtain ⟨S, hS_ne⟩ := hexS
    have hγ_ne : γ S ≠ 0 := left_ne_zero_of_mul hS_ne
    have hsum_ne : ((killTerms M' (sortA S)).map fun p => p.1 * βOf p.2 T).sum ≠ 0 :=
      right_ne_zero_of_mul hS_ne
    have hexp_mem : ∃ p ∈ killTerms M' (sortA S), p.1 * βOf p.2 T ≠ 0 := by
      by_contra hall; push Not at hall
      apply hsum_ne
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hall p hp
    obtain ⟨p, hp_mem, hp_ne⟩ := hexp_mem
    have hTcard : T.card = p.2.length := hβOf_card p.2 T (right_ne_zero_of_mul hp_ne)
    obtain ⟨hp_le, hp_par⟩ := killTerms_len_parity M' (sortA S) p hp_mem
    have hsort_len : (sortA S).length = S.card := by
      have h1 := List.toFinset_card_of_nodup (hsortA_nodup S)
      have h2 : (sortA S).toFinset = S := by
        ext x; simp [List.mem_toFinset, hsortA_mem]
      rw [← h1, h2]
    obtain ⟨hS_le, hS_par⟩ := hγ_supp S hγ_ne
    omega
  · intro I
    rw [← hf_toSet I, hγ_eq (toSet I) (htoSet_le I) (htoSet_par I)]
    simp only [E, evalKill]
    have hinner : ∀ S : Finset α0,
        ((killTerms M' (sortA S)).map fun p =>
          p.1 * pfaffianList M' (p.2.map Sum.inl ++ (sortA (toSet I)).map Sum.inr)).sum =
        ∑ T : Finset (Fin ν),
          ((killTerms M' (sortA S)).map fun p => p.1 * βOf p.2 T).sum *
            pfaffianList (cauchyPairEntry zAll)
              (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                (sortA (toSet I)).map fun b => (Fin.castAdd ν b.1, b.2.1)) := by
      intro S
      have hswap : ∀ L_terms : List (K × List α0),
          (L_terms.map fun p =>
            p.1 * ∑ T : Finset (Fin ν), βOf p.2 T *
              pfaffianList (cauchyPairEntry zAll)
                (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                  (sortA (toSet I)).map fun b => (Fin.castAdd ν b.1, b.2.1))).sum =
          ∑ T : Finset (Fin ν),
            (L_terms.map fun p => p.1 * βOf p.2 T).sum *
              pfaffianList (cauchyPairEntry zAll)
                (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                  (sortA (toSet I)).map fun b => (Fin.castAdd ν b.1, b.2.1)) := by
        intro L_terms
        induction L_terms with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          simp only [Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]
      simp_rw [hβOf_eq]
      exact hswap (killTerms M' (sortA S))
    simp_rw [hinner, htoSet_list I, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [α, Finset.sum_mul, mul_assoc]
    rfl

/-! ## Section 3: Fixed constant-size finite extension `k₁ / ZMod p` -/

private lemma part3_finite_field (p : ℕ) [Fact (Nat.Prime p)] :
    ∀ M_pts : ℕ,
      ∃ (k₁ : Type) (_instF : Field k₁) (_instFin : Fintype k₁) (_instAlg : Algebra (ZMod p) k₁)
        (pts : Fin M_pts → k₁),
        Function.Injective pts ∧ Module.finrank (ZMod p) k₁ ≤ Nat.log p (M_pts + 2) + 2 := by
  intro M_pts
  have hp : Nat.Prime p := Fact.out
  let n : ℕ := Nat.log p (M_pts + 2) + 2
  have hn_pos : n ≠ 0 := by omega
  let k₁ : Type := GaloisField p n
  let instFin : Fintype k₁ := Fintype.ofFinite k₁
  have hcard : @Fintype.card k₁ instFin = p ^ n := by
    simpa [k₁] using GaloisField.card p n hn_pos
  have hlt1 : M_pts + 2 < p ^ (Nat.log p (M_pts + 2) + 1) :=
    Nat.lt_pow_succ_log_self hp.one_lt (M_pts + 2)
  have hle2 : p ^ (Nat.log p (M_pts + 2) + 1) ≤ p ^ n :=
    Nat.pow_le_pow_right hp.pos (by omega)
  have hM_le : M_pts ≤ @Fintype.card k₁ instFin := by omega
  let pts : Fin M_pts → k₁ := fun i => (@Fintype.equivFin k₁ instFin).symm (Fin.castLE hM_le i)
  have hpts_inj : Function.Injective pts :=
    (@Fintype.equivFin k₁ instFin).symm.injective.comp (Fin.castLE_injective hM_le)
  have hfinrank : Module.finrank (ZMod p) k₁ = n := by
    have h1 : @Fintype.card k₁ instFin = (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) k₁ :=
      @Module.card_eq_pow_finrank (ZMod p) k₁ _ _ _ _ instFin
    rw [hcard, ZMod.card p] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  exact ⟨k₁, inferInstance, instFin, inferInstance, pts, hpts_inj, by omega⟩

/-! ## Section 4: Binomial weights, flat-tensor algebra, and uniform planting comparison -/

private lemma part4a_binom_weights (ν : ℕ) (hν : 1 < ν) (b : ℕ) (hb : 1 ≤ b)
    (τ : Fin ν → Fin (b + 1)) (N_gen : ℕ) (hτ : (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen) :
    let u : Fin ν → ℝ := fun κ =>
      (1 : ℝ) / (ν : ℝ) +
        min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
          (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
    (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
    (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
    (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ) := by
  intro u
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hν_ge1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast (by omega : 1 ≤ ν)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogν_nn : (0 : ℝ) ≤ Real.log (ν : ℝ) := Real.log_nonneg hν_ge1
  refine ⟨?_, ?_, ?_⟩
  · intro κ
    have hnn : 0 ≤ 2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
        (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2) := by positivity
    have hmin_nn : 0 ≤ min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
        (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2)) := le_min zero_le_one hnn
    have hmin_le1 : min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
        (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2)) ≤ 1 := min_le_left _ _
    have hinv_le1 : (1 : ℝ) / (ν : ℝ) ≤ 1 := by
      rw [div_le_one hν_pos]; exact hν_ge1
    dsimp only [u]
    constructor <;> linarith
  · intro κ
    let d : ℕ := (τ κ).1
    have hd_le : d ≤ b := Nat.lt_succ_iff.mp (τ κ).2
    let p_κ : ℝ := max ((d : ℝ) / (b : ℝ)) (1 / (ν : ℝ))
    let X : ℝ := 2 * p_κ + ((d : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2)
    by_cases hX : 1 ≤ X
    · have hu_ge1 : (1 : ℝ) ≤ u κ := by
        have hmin : min 1 X = 1 := min_eq_left hX
        dsimp only [u]
        change 1 ≤ 1 / (ν : ℝ) + min 1 X
        rw [hmin]
        have : (0 : ℝ) ≤ 1 / (ν : ℝ) := by positivity
        linarith
      have hch_le : (Nat.choose b d : ℝ) ≤ (2 : ℝ) ^ b := by
        have hnat : Nat.choose b d ≤ 2 ^ b := by
          rw [← Nat.sum_range_choose b]
          exact Finset.single_le_sum (f := fun k => Nat.choose b k) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        exact_mod_cast hnat
      calc
        (Nat.choose b d : ℝ) ≤ (2 : ℝ) ^ b := hch_le
        _ = (2 : ℝ) ^ (b : ℝ) := (Real.rpow_natCast 2 b).symm
        _ ≤ (2 : ℝ) ^ ((b : ℝ) * u κ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith
    · push Not at hX
      have hp_pos : 0 < p_κ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hp_ge : (1 : ℝ) / (ν : ℝ) ≤ p_κ := le_max_right _ _
      have hterm : (Nat.choose b d : ℝ) * p_κ ^ d ≤ (1 + p_κ) ^ b := by
        rw [add_comm, add_pow]
        have hmem : d ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
        have hsingle := Finset.single_le_sum
          (f := fun k => p_κ ^ k * (1 : ℝ) ^ (b - k) * (Nat.choose b k : ℝ))
          (fun k _ => by positivity) hmem
        simpa [one_pow, mul_one, mul_comm] using hsingle
      have hexp1 : (1 + p_κ) ^ b ≤ Real.exp ((b : ℝ) * p_κ) := by
        calc
          (1 + p_κ) ^ b ≤ (Real.exp p_κ) ^ b :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp p_κ]) b
          _ = Real.exp ((b : ℝ) * p_κ) := by rw [← Real.exp_nat_mul]
      have hpow_ge : ((ν : ℝ)⁻¹) ^ d ≤ p_κ ^ d :=
        pow_le_pow_left₀ (by positivity) (by simpa [one_div] using hp_ge) d
      have hch_bound : (Nat.choose b d : ℝ) ≤ Real.exp ((b : ℝ) * p_κ) * (ν : ℝ) ^ d := by
        have h1 : (Nat.choose b d : ℝ) * ((ν : ℝ)⁻¹) ^ d ≤ Real.exp ((b : ℝ) * p_κ) :=
          calc
            (Nat.choose b d : ℝ) * ((ν : ℝ)⁻¹) ^ d ≤ (Nat.choose b d : ℝ) * p_κ ^ d :=
              mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _)
            _ ≤ (1 + p_κ) ^ b := hterm
            _ ≤ Real.exp ((b : ℝ) * p_κ) := hexp1
        have h2 : (Nat.choose b d : ℝ) = ((Nat.choose b d : ℝ) * ((ν : ℝ)⁻¹) ^ d) * (ν : ℝ) ^ d := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hν_pos), one_pow, mul_one]
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hν_exp : (ν : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log (ν : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hν_pos]
      have hrpow_exp : (2 : ℝ) ^ ((b : ℝ) * u κ) = Real.exp (((b : ℝ) * u κ) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
      rw [hν_exp, ← Real.exp_add] at hch_bound
      rw [hrpow_exp]
      refine hch_bound.trans (Real.exp_le_exp.mpr ?_)
      have h2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hu_eq : u κ = 1 / (ν : ℝ) + X := by
        dsimp only [u]
        change 1 / (ν : ℝ) + min 1 X = 1 / (ν : ℝ) + X
        rw [min_eq_right (le_of_lt hX)]
      have hX_mul : (b : ℝ) * X * Real.log 2 =
          (b : ℝ) * (2 * p_κ * Real.log 2) + (d : ℝ) * Real.log (ν : ℝ) := by
        dsimp only [X]
        have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
        have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
        field_simp [hb_ne, hlog2_ne]
      have hp_step : (b : ℝ) * p_κ ≤ (b : ℝ) * (2 * p_κ * Real.log 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith : p_κ ≤ 2 * p_κ * Real.log 2) (le_of_lt hb_pos)
      have hpos_extra : (0 : ℝ) ≤ (b : ℝ) * (1 / (ν : ℝ)) * Real.log 2 := by positivity
      rw [hu_eq]
      nlinarith
  · have hle_term : ∀ κ : Fin ν,
        u κ ≤ 3 / (ν : ℝ) + (2 + Real.log (ν : ℝ) / Real.log 2) * (((τ κ).1 : ℝ) / (b : ℝ)) := by
      intro κ
      have hmin : min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
          (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2)) ≤
          2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
          (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2) := min_le_right _ _
      have hmax : max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) ≤
          ((τ κ).1 : ℝ) / (b : ℝ) + 1 / (ν : ℝ) :=
        max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
      have h3 : (1 : ℝ) / (ν : ℝ) + 2 * (1 / (ν : ℝ)) = 3 / (ν : ℝ) := by ring
      have hmul : 2 * (((τ κ).1 : ℝ) / (b : ℝ)) +
          (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2) =
          (2 + Real.log (ν : ℝ) / Real.log 2) * (((τ κ).1 : ℝ) / (b : ℝ)) := by ring
      dsimp only [u]
      linarith
    calc
      ∑ κ : Fin ν, u κ
        ≤ ∑ κ : Fin ν,
            (3 / (ν : ℝ) + (2 + Real.log (ν : ℝ) / Real.log 2) * (((τ κ).1 : ℝ) / (b : ℝ))) :=
          Finset.sum_le_sum fun κ _ => hle_term κ
      _ = (∑ _κ : Fin ν, (3 / (ν : ℝ))) +
            (2 + Real.log (ν : ℝ) / Real.log 2) * ((∑ κ : Fin ν, ((τ κ).1 : ℝ)) / (b : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_div]
      _ = 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * ((∑ κ : Fin ν, ((τ κ).1 : ℝ)) / (b : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_div_cancel₀ _ (ne_of_gt hν_pos)]
      _ ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ) := by
          have hsum_le : (∑ κ : Fin ν, ((τ κ).1 : ℝ)) / (b : ℝ) ≤ (N_gen : ℝ) := by
            rw [div_le_iff₀ hb_pos]
            have hτR : ((∑ κ : Fin ν, (τ κ).1 : ℕ) : ℝ) ≤ ((b * N_gen : ℕ) : ℝ) := by
              exact_mod_cast hτ
            simpa [Nat.cast_sum, Nat.cast_mul, mul_comm] using hτR
          have hcoeff : 0 ≤ 2 + Real.log (ν : ℝ) / Real.log 2 := by positivity
          linarith [mul_le_mul_of_nonneg_left hsum_le hcoeff]

/-! ### Flat coordinate tensor toolkit -/

@[reducible]
private def flatObj (K : Type) [Field K] {k : ℕ}
    (α : Fin k → Type) [∀ s, Fintype (α s)] (c : (∀ s, α s) → K) : MME.TensorObj K k where
  V := fun s => α s → K
  acg := fun _ => inferInstance
  mod := fun _ => inferInstance
  fin := fun _ => inferInstance
  t := ∑ idx : ∀ s, α s, c idx • tprod K (s := fun s => α s → K) (fun s => Pi.single (idx s) (1 : K))

private def coordEval {K : Type} [Field K] {k : ℕ} {α : Fin k → Type}
    (idx : ∀ s : Fin k, α s) : MultilinearMap K (fun s => α s → K) K where
  toFun := fun v => ∏ s : Fin k, v s (idx s)
  map_update_add' := by
    intro _ v s₀ x y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
    simp only [Function.update_self, Pi.add_apply]
    have hrest : ∀ z : α s₀ → K,
        (∏ s ∈ Finset.univ.erase s₀, Function.update v s₀ z s (idx s)) =
          ∏ s ∈ Finset.univ.erase s₀, v s (idx s) := fun z =>
      Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [hrest (x + y), hrest x, hrest y, add_mul]
  map_update_smul' := by
    intro _ v s₀ c x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
    have hrest : ∀ z : α s₀ → K,
        (∏ s ∈ Finset.univ.erase s₀, Function.update v s₀ z s (idx s)) =
          ∏ s ∈ Finset.univ.erase s₀, v s (idx s) := fun z =>
      Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [hrest (c • x), hrest x, mul_assoc]

private lemma lift_coordEval_tprod {K : Type} [Field K] {k : ℕ} {α : Fin k → Type}
    (idx j : ∀ s : Fin k, α s) :
    PiTensorProduct.lift (coordEval (K := K) idx)
      (tprod K (s := fun s => α s → K) (fun s => Pi.single (j s) (1 : K))) =
      if j = idx then 1 else 0 := by
  rw [PiTensorProduct.lift.tprod]
  show (∏ s : Fin k, (Pi.single (j s) (1 : K) : α s → K) (idx s)) = if j = idx then 1 else 0
  by_cases h : j = idx
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ s : Fin k, j s ≠ idx s := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (Pi.single_eq_of_ne hs₀.symm _)

private lemma lift_coordEval_flatObj {K : Type} [Field K] {k : ℕ}
    {α : Fin k → Type} [∀ s, Fintype (α s)] (c : (∀ s, α s) → K)
    (idx : ∀ s : Fin k, α s) :
    PiTensorProduct.lift (coordEval (K := K) idx) (flatObj K α c).t = c idx := by
  dsimp only [flatObj]
  rw [map_sum]
  rw [Finset.sum_eq_single idx]
  · rw [map_smul, lift_coordEval_tprod, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hne
    rw [map_smul, lift_coordEval_tprod, if_neg hne, smul_eq_mul, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma flatObj_t_ne_zero_iff {K : Type} [Field K] {k : ℕ}
    {α : Fin k → Type} [∀ s, Fintype (α s)] (c : (∀ s, α s) → K) :
    (flatObj K α c).t ≠ 0 ↔ ∃ idx, c idx ≠ 0 := by
  constructor
  · intro hne
    by_contra hall; push Not at hall
    apply hne
    dsimp only [flatObj]
    exact Finset.sum_eq_zero fun idx _ => by rw [hall idx, zero_smul]
  · rintro ⟨idx, hidx⟩ h0
    apply hidx
    rw [← lift_coordEval_flatObj c idx, h0, map_zero]

private lemma flatObj_equiv_iso {K : Type} [Field K] {k : ℕ}
    {α β : Fin k → Type} [∀ s, Fintype (α s)] [∀ s, Fintype (β s)]
    (e : ∀ s, α s ≃ β s) (c : (∀ s, α s) → K) :
    MME.TensorObj.Isomorphic (flatObj K α c)
      (flatObj K β (fun idx => c (fun s => (e s).symm (idx s)))) := by
  let fwd : ∀ s, (α s → K) →ₗ[K] (β s → K) := fun s =>
    { toFun := fun v b => v ((e s).symm b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bwd : ∀ s, (β s → K) →ₗ[K] (α s → K) := fun s =>
    { toFun := fun v a => v (e s a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfwd_single : ∀ (s : Fin k) (a : α s),
      fwd s (Pi.single a (1 : K)) = Pi.single (e s a) (1 : K) := by
    intro s a; funext b
    by_cases h : b = e s a
    · subst h; simp [fwd]
    · have h' : (e s).symm b ≠ a := fun heq => h (by rw [← heq, (e s).apply_symm_apply])
      simp [fwd, h, h']
  have hbwd_single : ∀ (s : Fin k) (b : β s),
      bwd s (Pi.single b (1 : K)) = Pi.single ((e s).symm b) (1 : K) := by
    intro s b; funext a
    by_cases h : a = (e s).symm b
    · subst h; simp [bwd]
    · have h' : e s a ≠ b := fun heq => h (by rw [← heq, (e s).symm_apply_apply])
      simp [bwd, h, h']
  let eAll : (∀ s, α s) ≃ (∀ s, β s) := Equiv.piCongrRight e
  constructor
  · refine ⟨bwd, ?_⟩
    dsimp only [flatObj]
    rw [map_sum]
    refine Fintype.sum_equiv eAll.symm _ _ fun idx => ?_
    rw [map_smul, PiTensorProduct.map_tprod]
    simp only [hbwd_single]
    rfl
  · refine ⟨fwd, ?_⟩
    dsimp only [flatObj]
    rw [map_sum]
    refine Fintype.sum_equiv eAll _ _ fun idx => ?_
    rw [map_smul, PiTensorProduct.map_tprod]
    simp only [hfwd_single]
    congr 1
    · congr 1; funext s; simp [eAll]


private lemma pi_single_congr_dec {α K : Type} [Zero K]
    (d₁ d₂ : DecidableEq α) (a : α) (x : K) :
    @Pi.single α (fun _ => K) (fun _ => inferInstance) d₁ a x =
      @Pi.single α (fun _ => K) (fun _ => inferInstance) d₂ a x := by
  rw [Subsingleton.elim d₁ d₂]

private lemma sigma_cast_eq {ι : Type} {P : ι → Type} {a b : ι} (h : a = b) (x : P a) :
    (⟨b, h ▸ x⟩ : Σ i, P i) = ⟨a, x⟩ := by
  subst h; rfl

private lemma flatObj_equiv_iso' {K : Type} [Field K] {k : ℕ}
    {α β : Fin k → Type} [∀ s, Fintype (α s)] [∀ s, Fintype (β s)]
    (e : ∀ s, α s ≃ β s) (c₁ : (∀ s, α s) → K) (c₂ : (∀ s, β s) → K)
    (hc : ∀ idx, c₁ (fun s => (e s).symm (idx s)) = c₂ idx) :
    MME.TensorObj.Isomorphic (flatObj K α c₁) (flatObj K β c₂) := by
  have heq : (fun idx => c₁ (fun s => (e s).symm (idx s))) = c₂ := funext hc
  subst heq
  exact flatObj_equiv_iso e c₁

private lemma coordTensor_eq_flatObj {K : Type} [Field K] {k : ℕ}
    (n : Fin k → ℕ) (c : (∀ s : Fin k, Fin (n s)) → K) :
    coordTensor K n c = flatObj K (fun s => Fin (n s)) c := by
  unfold coordTensor mkFinObj flatObj
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  congr 2
  funext s
  exact pi_single_congr_dec _ _ (idx s) 1

private lemma cauchyTensorObj_eq_flatObj {K : Type} [Field K] {k : ℕ}
    (z : Fin k → K) (m : Fin k → ℕ) :
    cauchyTensorObj K z m =
      flatObj K (fun s => StrictPart (m s))
        (fun I => pfaffianList (cauchyPairEntry z) (cauchyVerts I)) := by
  unfold cauchyTensorObj flatObj
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 2
  funext s
  exact pi_single_congr_dec _ _ (I s) 1

private lemma coordTensor_t_ne_zero_iff {K : Type} [Field K] {k : ℕ}
    (n : Fin k → ℕ) (c : (∀ s : Fin k, Fin (n s)) → K) :
    (coordTensor K n c).t ≠ 0 ↔ ∃ idx, c idx ≠ 0 := by
  rw [coordTensor_eq_flatObj]
  exact flatObj_t_ne_zero_iff c

private def addFlatCoeff {K : Type} [Field K] {k : ℕ}
    {α₁ α₂ : Fin k → Type}
    (c₁ : (∀ s, α₁ s) → K) (c₂ : (∀ s, α₂ s) → K)
    (idx : ∀ s, α₁ s ⊕ α₂ s) : K :=
  if h : ∃ i₁ : ∀ s, α₁ s, ∀ s, idx s = Sum.inl (i₁ s) then c₁ h.choose
  else if h2 : ∃ i₂ : ∀ s, α₂ s, ∀ s, idx s = Sum.inr (i₂ s) then c₂ h2.choose
  else 0

private lemma add_flatObj_iso {K : Type} [Field K] {k : ℕ} (hk : 0 < k)
    {α₁ α₂ : Fin k → Type} [∀ s, Fintype (α₁ s)] [∀ s, Fintype (α₂ s)]
    (c₁ : (∀ s, α₁ s) → K) (c₂ : (∀ s, α₂ s) → K) :
    MME.TensorObj.Isomorphic (MME.TensorObj.add (flatObj K α₁ c₁) (flatObj K α₂ c₂))
      (flatObj K (fun s => α₁ s ⊕ α₂ s) (addFlatCoeff c₁ c₂)) := by
  let cSum := addFlatCoeff c₁ c₂
  let toProd : ∀ s, (α₁ s ⊕ α₂ s → K) →ₗ[K] (α₁ s → K) × (α₂ s → K) := fun s =>
    { toFun := fun u => (fun a => u (Sum.inl a), fun b => u (Sum.inr b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ofProd : ∀ s, (α₁ s → K) × (α₂ s → K) →ₗ[K] (α₁ s ⊕ α₂ s → K) := fun s =>
    { toFun := fun p => Sum.elim p.1 p.2
      map_add' := fun _ _ => by funext x; cases x <;> rfl
      map_smul' := fun _ _ => by funext x; cases x <;> rfl }
  have hofProd_inl_single : ∀ (s : Fin k) (a : α₁ s),
      ofProd s (LinearMap.inl K (α₁ s → K) (α₂ s → K) (Pi.single a (1 : K))) =
        Pi.single (Sum.inl a) (1 : K) := by
    intro s a; funext x; cases x with
    | inl a' =>
      by_cases h : a' = a
      · subst h; simp [ofProd]
      · have h' : (Sum.inl a' : α₁ s ⊕ α₂ s) ≠ Sum.inl a := fun heq => h (Sum.inl.inj heq)
        simp [ofProd, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
    | inr b' => simp [ofProd]
  have hofProd_inr_single : ∀ (s : Fin k) (b : α₂ s),
      ofProd s (LinearMap.inr K (α₁ s → K) (α₂ s → K) (Pi.single b (1 : K))) =
        Pi.single (Sum.inr b) (1 : K) := by
    intro s b; funext x; cases x with
    | inl a' => simp [ofProd]
    | inr b' =>
      by_cases h : b' = b
      · subst h; simp [ofProd]
      · have h' : (Sum.inr b' : α₁ s ⊕ α₂ s) ≠ Sum.inr b := fun heq => h (Sum.inr.inj heq)
        simp [ofProd, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  have htoProd_inl_single : ∀ (s : Fin k) (a : α₁ s),
      toProd s (Pi.single (Sum.inl a) (1 : K)) =
        LinearMap.inl K (α₁ s → K) (α₂ s → K) (Pi.single a (1 : K)) := by
    intro s a; apply Prod.ext
    · funext a'
      by_cases h : a' = a
      · subst h; simp [toProd]
      · have h' : (Sum.inl a' : α₁ s ⊕ α₂ s) ≠ Sum.inl a := fun heq => h (Sum.inl.inj heq)
        simp [toProd, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
    · funext b'; simp [toProd]
  have htoProd_inr_single : ∀ (s : Fin k) (b : α₂ s),
      toProd s (Pi.single (Sum.inr b) (1 : K)) =
        LinearMap.inr K (α₁ s → K) (α₂ s → K) (Pi.single b (1 : K)) := by
    intro s b; apply Prod.ext
    · funext a'; simp [toProd]
    · funext b'
      by_cases h : b' = b
      · subst h; simp [toProd]
      · have h' : (Sum.inr b' : α₁ s ⊕ α₂ s) ≠ Sum.inr b := fun heq => h (Sum.inr.inj heq)
        simp [toProd, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  have hsum_split :
      (flatObj K (fun s => α₁ s ⊕ α₂ s) cSum).t =
        (∑ i₁ : ∀ s, α₁ s, c₁ i₁ • tprod K (s := fun s => α₁ s ⊕ α₂ s → K)
          (fun s => Pi.single (Sum.inl (i₁ s)) (1 : K))) +
        (∑ i₂ : ∀ s, α₂ s, c₂ i₂ • tprod K (s := fun s => α₁ s ⊕ α₂ s → K)
          (fun s => Pi.single (Sum.inr (i₂ s)) (1 : K))) := by
    let inlF : (∀ s, α₁ s) → (∀ s, α₁ s ⊕ α₂ s) := fun i s => Sum.inl (i s)
    let inrF : (∀ s, α₂ s) → (∀ s, α₁ s ⊕ α₂ s) := fun i s => Sum.inr (i s)
    have hinl_inj : Function.Injective inlF := fun a b h => funext fun s =>
      Sum.inl.inj (congrFun h s)
    have hinr_inj : Function.Injective inrF := fun a b h => funext fun s =>
      Sum.inr.inj (congrFun h s)
    have hdisj : Disjoint (Finset.univ.image inlF) (Finset.univ.image inrF) := by
      rw [Finset.disjoint_left]
      intro idx h1 h2
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp h2
      have := congrFun heq ⟨0, hk⟩
      simp [inlF, inrF] at this
    dsimp only [flatObj]
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image inlF ∪ Finset.univ.image inrF))]
    · rw [Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => hinl_inj h),
          Finset.sum_image (fun a _ b _ h => hinr_inj h)]
      congr 1
      · refine Finset.sum_congr rfl fun i₁ _ => ?_
        have hex : ∃ j₁ : ∀ s, α₁ s, ∀ s, inlF i₁ s = Sum.inl (j₁ s) := ⟨i₁, fun _ => rfl⟩
        have hch : hex.choose = i₁ := funext fun s => Sum.inl.inj (hex.choose_spec s).symm
        dsimp only [cSum, addFlatCoeff]
        rw [dif_pos hex, hch]
        congr 2; funext s; exact pi_single_congr_dec _ _ (Sum.inl (i₁ s)) 1
      · refine Finset.sum_congr rfl fun i₂ _ => ?_
        have hno1 : ¬ ∃ j₁ : ∀ s, α₁ s, ∀ s, inrF i₂ s = Sum.inl (j₁ s) := by
          rintro ⟨j₁, hj₁⟩
          have := hj₁ ⟨0, hk⟩
          simp [inrF] at this
        have hex2 : ∃ j₂ : ∀ s, α₂ s, ∀ s, inrF i₂ s = Sum.inr (j₂ s) := ⟨i₂, fun _ => rfl⟩
        have hch2 : hex2.choose = i₂ := funext fun s => Sum.inr.inj (hex2.choose_spec s).symm
        dsimp only [cSum, addFlatCoeff]
        rw [dif_neg hno1, dif_pos hex2, hch2]
        congr 2; funext s; exact pi_single_congr_dec _ _ (Sum.inr (i₂ s)) 1
    · intro idx _ hnot
      have hno1 : ¬ ∃ j₁ : ∀ s, α₁ s, ∀ s, idx s = Sum.inl (j₁ s) := by
        rintro ⟨j₁, hj₁⟩
        exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _,
          funext fun s => (hj₁ s).symm⟩))
      have hno2 : ¬ ∃ j₂ : ∀ s, α₂ s, ∀ s, idx s = Sum.inr (j₂ s) := by
        rintro ⟨j₂, hj₂⟩
        exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _,
          funext fun s => (hj₂ s).symm⟩))
      dsimp only [cSum, addFlatCoeff]
      rw [dif_neg hno1, dif_neg hno2, zero_smul]
  constructor
  · refine ⟨toProd, ?_⟩
    show PiTensorProduct.map toProd (flatObj K (fun s => α₁ s ⊕ α₂ s) cSum).t =
      PiTensorProduct.map (fun s => LinearMap.inl K (α₁ s → K) (α₂ s → K))
        (∑ i₁ : ∀ s, α₁ s, c₁ i₁ • tprod K (s := fun s => α₁ s → K) (fun s => Pi.single (i₁ s) (1 : K))) +
      PiTensorProduct.map (fun s => LinearMap.inr K (α₁ s → K) (α₂ s → K))
        (∑ i₂ : ∀ s, α₂ s, c₂ i₂ • tprod K (s := fun s => α₂ s → K) (fun s => Pi.single (i₂ s) (1 : K)))
    rw [hsum_split, map_add, map_sum, map_sum, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
      congr 2; funext s; exact htoProd_inl_single s (i₁ s)
    · refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
      congr 2; funext s; exact htoProd_inr_single s (i₂ s)
  · refine ⟨ofProd, ?_⟩
    rw [hsum_split]
    show PiTensorProduct.map ofProd
      (PiTensorProduct.map (fun s => LinearMap.inl K (α₁ s → K) (α₂ s → K)) (flatObj K α₁ c₁).t +
       PiTensorProduct.map (fun s => LinearMap.inr K (α₁ s → K) (α₂ s → K)) (flatObj K α₂ c₂).t) = _
    dsimp only [flatObj]
    rw [map_add, map_sum, map_sum, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
      congr 2; funext s; exact hofProd_inl_single s (i₁ s)
    · refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
      congr 2; funext s; exact hofProd_inr_single s (i₂ s)

private def castListFiber {ι : Type} {α : ι → Type} {hs : List ι}
    {p q : Fin hs.length} (h : p = q) (x : α (hs.get p)) : α (hs.get q) :=
  h ▸ x

private lemma castListFiber_trans {ι : Type} {α : ι → Type} {hs : List ι}
    {p q r : Fin hs.length} (h1 : p = q) (h2 : q = r) (x : α (hs.get p)) :
    castListFiber h2 (castListFiber h1 x) = castListFiber (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma c_congr_list {K ι : Type} [Field K] {k : ℕ}
    (hs : List ι) (α : ι → Fin k → Type) (c : ∀ b : ι, (∀ s, α b s) → K)
    {p q : Fin hs.length} (hpq : p = q)
    (f : ∀ s, α (hs.get p) s) (g : ∀ s, α (hs.get q) s)
    (hfg : ∀ s, castListFiber (α := fun b => α b s) hpq (f s) = g s) :
    c (hs.get p) f = c (hs.get q) g := by
  subst hpq; congr 1; funext s; exact hfg s

private def foldrCoeff {K ι : Type} [Field K] {k : ℕ} (hk : 0 < k)
    (hs : List ι) (α : ι → Fin k → Type) (c : ∀ a : ι, (∀ s, α a s) → K)
    (idx : ∀ s : Fin k, Σ p : Fin hs.length, α (hs.get p) s) : K :=
  if h : ∀ s : Fin k, (idx s).1 = (idx ⟨0, hk⟩).1 then
    c (hs.get (idx ⟨0, hk⟩).1) (fun s => castListFiber (α := fun b => α b s) (h s) (idx s).2)
  else 0

private def consListEquiv {ι : Type} {k : ℕ} (a : ι) (rest : List ι)
    (α : ι → Fin k → Type) (s : Fin k) :
    (α a s ⊕ (Σ p : Fin rest.length, α (rest.get p) s)) ≃
      (Σ p : Fin (a :: rest).length, α ((a :: rest).get p) s) where
  toFun := fun x =>
    match x with
    | Sum.inl y => ⟨0, y⟩
    | Sum.inr ⟨p, y⟩ => ⟨p.succ, y⟩
  invFun := fun ⟨p, y⟩ =>
    Fin.cases (motive := fun q => α ((a :: rest).get q) s → α a s ⊕ (Σ p : Fin rest.length, α (rest.get p) s))
      Sum.inl (fun q z => Sum.inr ⟨q, z⟩) p y
  left_inv := fun x => by cases x with | inl y => rfl | inr q => cases q; rfl
  right_inv := fun ⟨p, y⟩ => by
    cases p using Fin.cases with
    | zero => rfl
    | succ q => rfl

private lemma foldrCoeff_cons_eq {K ι : Type} [Field K] {k : ℕ} (hk : 0 < k)
    (a : ι) (rest : List ι) (α : ι → Fin k → Type) (c : ∀ b : ι, (∀ s, α b s) → K) :
    ∀ idx : ∀ s, (Σ p : Fin (a :: rest).length, α ((a :: rest).get p) s),
      addFlatCoeff (c a) (foldrCoeff hk rest α c) (fun s => (consListEquiv a rest α s).symm (idx s)) =
        foldrCoeff hk (a :: rest) α c idx := by
  intro idx
  let β' : Fin k → Type := fun s => Σ p : Fin rest.length, α (rest.get p) s
  let β : Fin k → Type := fun s => Σ p : Fin (a :: rest).length, α ((a :: rest).get p) s
  let e := consListEquiv a rest α
  have hsymm_zero : ∀ (s : Fin k) (x : β s) (hx : x.1 = 0),
      (e s).symm x = Sum.inl (castListFiber (hs := a :: rest) (α := fun b => α b s) hx x.2) := by
    rintro s ⟨p, y⟩ hp
    dsimp only at hp; subst hp; rfl
  have hsymm_succ : ∀ (s : Fin k) (x : β s) (q : Fin rest.length) (hx : x.1 = q.succ),
      (e s).symm x = Sum.inr ⟨q, castListFiber (hs := a :: rest) (α := fun b => α b s) hx x.2⟩ := by
    rintro s ⟨p, y⟩ q hp
    dsimp only at hp; subst hp; rfl
  have hto_inr : ∀ (s : Fin k) (x : β' s), (e s (Sum.inr x)).1 = x.1.succ := by
    rintro s ⟨p, y⟩; rfl
  dsimp only [addFlatCoeff]
  have hzero_case : ∀ (h0 : (idx ⟨0, hk⟩).1 = 0),
      (if h : ∃ i₁ : ∀ s, α a s, ∀ s, (e s).symm (idx s) = Sum.inl (i₁ s) then c a h.choose
       else if h2 : ∃ i₂ : ∀ s, β' s, ∀ s, (e s).symm (idx s) = Sum.inr (i₂ s) then
         foldrCoeff hk rest α c h2.choose
       else 0) = foldrCoeff hk (a :: rest) α c idx := by
    intro h0
    by_cases hall : ∀ s, (idx s).1 = (idx ⟨0, hk⟩).1
    · have hall0 : ∀ s, (idx s).1 = 0 := fun s => (hall s).trans h0
      have hex1 : ∃ i₁ : ∀ s, α a s, ∀ s, (e s).symm (idx s) = Sum.inl (i₁ s) :=
        ⟨fun s => castListFiber (hs := a :: rest) (α := fun b => α b s) (hall0 s) (idx s).2,
         fun s => hsymm_zero s (idx s) (hall0 s)⟩
      rw [dif_pos hex1]
      unfold foldrCoeff
      rw [dif_pos hall]
      have hch : ∀ s, hex1.choose s = castListFiber (hs := a :: rest) (α := fun b => α b s) (hall0 s) (idx s).2 := by
        intro s
        exact (Sum.inl.inj ((hsymm_zero s (idx s) (hall0 s)).symm.trans (hex1.choose_spec s))).symm
      exact (c_congr_list (a :: rest) α c h0
        (fun s => castListFiber (hs := a :: rest) (α := fun b => α b s) (hall s) (idx s).2)
        hex1.choose
        fun s => by
          rw [hch s]
          exact castListFiber_trans (hs := a :: rest) (α := fun b => α b s) (hall s) h0 (idx s).2).symm
    · have hno1 : ¬ ∃ i₁ : ∀ s, α a s, ∀ s, (e s).symm (idx s) = Sum.inl (i₁ s) := by
        rintro ⟨i₁, hi₁⟩
        apply hall; intro s
        have h1 : (idx s).1 = 0 := by
          cases hq : (idx s).1 using Fin.cases with
          | zero => rfl
          | succ q =>
            have h2 := (hsymm_succ s (idx s) q hq).symm.trans (hi₁ s)
            cases h2
        exact h1.trans h0.symm
      have hno2 : ¬ ∃ i₂ : ∀ s, β' s, ∀ s, (e s).symm (idx s) = Sum.inr (i₂ s) := by
        rintro ⟨i₂, hi₂⟩
        have h2 := (hsymm_zero ⟨0, hk⟩ (idx ⟨0, hk⟩) h0).symm.trans (hi₂ ⟨0, hk⟩)
        cases h2
      rw [dif_neg hno1, dif_neg hno2]
      unfold foldrCoeff; rw [dif_neg hall]
  have hsucc_case : ∀ (q₀ : Fin rest.length) (hq0 : (idx ⟨0, hk⟩).1 = q₀.succ),
      (if h : ∃ i₁ : ∀ s, α a s, ∀ s, (e s).symm (idx s) = Sum.inl (i₁ s) then c a h.choose
       else if h2 : ∃ i₂ : ∀ s, β' s, ∀ s, (e s).symm (idx s) = Sum.inr (i₂ s) then
         foldrCoeff hk rest α c h2.choose
       else 0) = foldrCoeff hk (a :: rest) α c idx := by
    intro q₀ hq0
    have hno1 : ¬ ∃ i₁ : ∀ s, α a s, ∀ s, (e s).symm (idx s) = Sum.inl (i₁ s) := by
      rintro ⟨i₁, hi₁⟩
      have h2 := (hsymm_succ ⟨0, hk⟩ (idx ⟨0, hk⟩) q₀ hq0).symm.trans (hi₁ ⟨0, hk⟩)
      cases h2
    rw [dif_neg hno1]
    by_cases hall : ∀ s, (idx s).1 = (idx ⟨0, hk⟩).1
    · have hallq : ∀ s, (idx s).1 = q₀.succ := fun s => (hall s).trans hq0
      have hex2 : ∃ i₂ : ∀ s, β' s, ∀ s, (e s).symm (idx s) = Sum.inr (i₂ s) :=
        ⟨fun s => ⟨q₀, castListFiber (hs := a :: rest) (α := fun b => α b s) (hallq s) (idx s).2⟩,
         fun s => hsymm_succ s (idx s) q₀ (hallq s)⟩
      rw [dif_pos hex2]
      have hch : ∀ s, hex2.choose s =
          ⟨q₀, castListFiber (hs := a :: rest) (α := fun b => α b s) (hallq s) (idx s).2⟩ := by
        intro s
        exact (Sum.inr.inj ((hsymm_succ s (idx s) q₀ (hallq s)).symm.trans (hex2.choose_spec s))).symm
      have heq_fn : hex2.choose =
          fun s => ⟨q₀, castListFiber (hs := a :: rest) (α := fun b => α b s) (hallq s) (idx s).2⟩ :=
        funext hch
      rw [heq_fn]
      unfold foldrCoeff
      rw [dif_pos (fun _ => rfl), dif_pos hall]
      exact (c_congr_list (a :: rest) α c hq0
        (fun s => castListFiber (hs := a :: rest) (α := fun b => α b s) (hall s) (idx s).2)
        (fun s => castListFiber (hs := a :: rest) (α := fun b => α b s) (hallq s) (idx s).2)
        fun s => castListFiber_trans (hs := a :: rest) (α := fun b => α b s) (hall s) hq0 (idx s).2).symm
    · unfold foldrCoeff
      rw [dif_neg hall]
      by_cases hex2 : ∃ i₂ : ∀ s, β' s, ∀ s, (e s).symm (idx s) = Sum.inr (i₂ s)
      · rw [dif_pos hex2]
        have hno' : ¬ ∀ s, (hex2.choose s).1 = (hex2.choose ⟨0, hk⟩).1 := by
          intro hq
          apply hall; intro s
          have h1 := congrArg (fun x => (e s x).1) (hex2.choose_spec s)
          have h0' := congrArg (fun x => (e ⟨0, hk⟩ x).1) (hex2.choose_spec ⟨0, hk⟩)
          rw [(e s).apply_symm_apply, hto_inr] at h1
          rw [(e ⟨0, hk⟩).apply_symm_apply, hto_inr] at h0'
          rw [h1, h0', hq s]
        rw [dif_neg hno']
      · rw [dif_neg hex2]
  cases hp : (idx ⟨0, hk⟩).1 using Fin.cases with
  | zero => exact hzero_case hp
  | succ q₀ => exact hsucc_case q₀ hp

private lemma foldr_add_iso_flat {K ι : Type} [Field K] {k : ℕ} (hk : 0 < k)
    (hs : List ι) (α : ι → Fin k → Type) [∀ a s, Fintype (α a s)]
    (c : ∀ a : ι, (∀ s, α a s) → K) :
    MME.TensorObj.Isomorphic
      ((hs.map fun a => flatObj K (α a) (c a)).foldr MME.TensorObj.add MME.TensorObj.zeroObj)
      (flatObj K (fun s => Σ p : Fin hs.length, α (hs.get p) s) (foldrCoeff hk hs α c)) := by
  induction hs with
  | nil =>
    have hzero : (flatObj K (fun s => Σ p : Fin [].length, α ([].get p) s)
        (foldrCoeff hk [] α c)).t = 0 := by
      dsimp only [flatObj]
      exact Finset.sum_eq_zero fun idx _ => Fin.elim0 (idx ⟨0, hk⟩).1
    refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩
    · show PiTensorProduct.map (fun _ => (0 : _ →ₗ[K] _)) (flatObj _ _ _).t =
        (MME.TensorObj.zeroObj : MME.TensorObj K k).t
      rw [hzero, map_zero]; rfl
    · show PiTensorProduct.map (fun _ => (0 : _ →ₗ[K] _))
        (MME.TensorObj.zeroObj : MME.TensorObj K k).t = (flatObj _ _ _).t
      rw [hzero]
      show PiTensorProduct.map (fun _ => (0 : _ →ₗ[K] _)) (0 : _) = 0
      exact LinearMap.map_zero _
  | cons a rest ih =>
    have hstep1 := MME.TensorQ.add_respects_iso (MME.TensorObj.Isomorphic.refl (flatObj K (α a) (c a))) ih
    have hstep2 := add_flatObj_iso hk (c a) (foldrCoeff hk rest α c)
    have hstep3 := flatObj_equiv_iso' (consListEquiv a rest α)
      (addFlatCoeff (c a) (foldrCoeff hk rest α c))
      (foldrCoeff hk (a :: rest) α c)
      (foldrCoeff_cons_eq hk a rest α c)
    exact MME.TensorObj.Isomorphic.trans hstep1 (MME.TensorObj.Isomorphic.trans hstep2 hstep3)

private lemma interchange_tprod' {K : Type} [Field K] {k : ℕ}
    {V W : Fin k → Type} [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)]
    [∀ s, AddCommGroup (W s)] [∀ s, Module K (W s)]
    (v : ∀ s, V s) (w : ∀ s, W s) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun s => v s ⊗ₜ[K] w s) := by
  show (MME.interchange (tprod K v)) (tprod K w) = _
  unfold MME.interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift _) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

private lemma kron_restrict_compat {K : Type} [Field K] {k : ℕ}
    {X X' Y Y' : MME.TensorObj K k}
    (hX : MME.TensorObj.Restrict X X') (hY : MME.TensorObj.Restrict Y Y') :
    MME.TensorObj.Restrict (MME.TensorObj.kron X Y) (MME.TensorObj.kron X' Y') := by
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  let _ := X.acg; let _ := X.mod; let _ := X'.acg; let _ := X'.mod
  let _ := Y.acg; let _ := Y.mod; let _ := Y'.acg; let _ := Y'.mod
  refine ⟨fun s => TensorProduct.map (f s) (g s), ?_⟩
  show PiTensorProduct.map (fun s => TensorProduct.map (f s) (g s))
      (MME.interchange X'.t Y'.t) = MME.interchange X.t Y.t
  have hnat : ∀ (a : PiTensorProduct K X'.V) (b : PiTensorProduct K Y'.V),
      PiTensorProduct.map (fun s => TensorProduct.map (f s) (g s)) (MME.interchange a b) =
        MME.interchange (PiTensorProduct.map f a) (PiTensorProduct.map g b) := by
    intro a b
    induction a using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      induction b using PiTensorProduct.induction_on with
      | smul_tprod r' w =>
        simp only [map_smul, LinearMap.smul_apply]
        rw [interchange_tprod', PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
            PiTensorProduct.map_tprod, interchange_tprod']
        congr 2
      | add y₁ y₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  rw [hnat, hf, hg]

private lemma kron_iso_compat {K : Type} [Field K] {k : ℕ}
    {X X' Y Y' : MME.TensorObj K k}
    (hX : MME.TensorObj.Isomorphic X X') (hY : MME.TensorObj.Isomorphic Y Y') :
    MME.TensorObj.Isomorphic (MME.TensorObj.kron X Y) (MME.TensorObj.kron X' Y') :=
  ⟨kron_restrict_compat hX.1 hY.1, kron_restrict_compat hX.2 hY.2⟩

private lemma kron_flatObj_iso {K : Type} [Field K] {k : ℕ}
    {α₁ α₂ : Fin k → Type} [∀ s, Fintype (α₁ s)] [∀ s, Fintype (α₂ s)]
    (c₁ : (∀ s, α₁ s) → K) (c₂ : (∀ s, α₂ s) → K) :
    MME.TensorObj.Isomorphic (MME.TensorObj.kron (flatObj K α₁ c₁) (flatObj K α₂ c₂))
      (flatObj K (fun s => α₁ s × α₂ s)
        (fun idx => c₁ (fun s => (idx s).1) * c₂ (fun s => (idx s).2))) := by
  let toFlat : ∀ s, ((α₁ s → K) ⊗[K] (α₂ s → K)) →ₗ[K] (α₁ s × α₂ s → K) := fun s =>
    TensorProduct.lift
      { toFun := fun v =>
          { toFun := fun w p => v p.1 * w p.2
            map_add' := fun w₁ w₂ => by funext p; simp [mul_add]
            map_smul' := fun r w => by funext p; simp [mul_left_comm] }
        map_add' := fun v₁ v₂ => by ext w p; simp [add_mul]
        map_smul' := fun r v => by ext w p; simp [mul_assoc] }
  let ofFlat : ∀ s, (α₁ s × α₂ s → K) →ₗ[K] ((α₁ s → K) ⊗[K] (α₂ s → K)) := fun s =>
    { toFun := fun u =>
        ∑ p : α₁ s × α₂ s, u p • (Pi.single p.1 (1 : K) ⊗ₜ[K] Pi.single p.2 (1 : K))
      map_add' := fun u₁ u₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl }
  have htoFlat_single : ∀ (s : Fin k) (a : α₁ s) (b : α₂ s),
      toFlat s (Pi.single a (1 : K) ⊗ₜ[K] Pi.single b (1 : K)) = Pi.single (a, b) (1 : K) := by
    intro s a b; funext ⟨a', b'⟩
    simp only [toFlat, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases ha : a' = a
    · by_cases hb : b' = b
      · subst ha; subst hb; simp
      · subst ha
        have hne : (a', b') ≠ (a', b) := fun h => hb (congrArg Prod.snd h)
        simp [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hne]
    · have hne : (a', b') ≠ (a, b) := fun h => ha (congrArg Prod.fst h)
      simp [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hne]
  have hofFlat_single : ∀ (s : Fin k) (p : α₁ s × α₂ s),
      ofFlat s (Pi.single p (1 : K)) = Pi.single p.1 (1 : K) ⊗ₜ[K] Pi.single p.2 (1 : K) := by
    intro s p
    dsimp only [ofFlat, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  let eProd : (∀ s, α₁ s × α₂ s) ≃ (∀ s, α₁ s) × (∀ s, α₂ s) :=
    { toFun := fun f => (fun s => (f s).1, fun s => (f s).2)
      invFun := fun p s => (p.1 s, p.2 s)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hinter_eq :
      MME.interchange (flatObj K α₁ c₁).t (flatObj K α₂ c₂).t =
        ∑ p : (∀ s, α₁ s) × (∀ s, α₂ s),
          (c₁ p.1 * c₂ p.2) • tprod K (s := fun s => (α₁ s → K) ⊗[K] (α₂ s → K))
            (fun s => Pi.single (p.1 s) (1 : K) ⊗ₜ[K] Pi.single (p.2 s) (1 : K)) := by
    dsimp only [flatObj]
    rw [map_sum MME.interchange, LinearMap.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [map_smul, interchange_tprod', smul_smul]
  constructor
  · refine ⟨ofFlat, ?_⟩
    show PiTensorProduct.map ofFlat (flatObj K (fun s => α₁ s × α₂ s) _).t =
      MME.interchange (flatObj K α₁ c₁).t (flatObj K α₂ c₂).t
    rw [hinter_eq]
    dsimp only [flatObj]
    rw [map_sum]
    refine Fintype.sum_equiv eProd _ _ fun idx => ?_
    rw [map_smul, PiTensorProduct.map_tprod]
    simp only [eProd, Equiv.coe_fn_mk]
    congr 2; funext s
    have hdec : @Pi.single (α₁ s × α₂ s) (fun _ => K) (fun _ => inferInstance)
        (fun a b => Classical.propDecidable (a = b)) (idx s) (1 : K) =
        Pi.single (idx s) (1 : K) := pi_single_congr_dec _ _ (idx s) (1 : K)
    rw [hdec, hofFlat_single s (idx s)]
  · refine ⟨toFlat, ?_⟩
    show PiTensorProduct.map toFlat (MME.interchange (flatObj K α₁ c₁).t (flatObj K α₂ c₂).t) =
      (flatObj K (fun s => α₁ s × α₂ s) _).t
    rw [hinter_eq, map_sum]
    dsimp only [flatObj]
    refine Fintype.sum_equiv eProd.symm _ _ fun pq => ?_
    rw [map_smul, PiTensorProduct.map_tprod]
    simp only [htoFlat_single, eProd, Equiv.coe_fn_symm_mk]
    congr 2; funext s
    exact pi_single_congr_dec _ _ (pq.1 s, pq.2 s) 1

private lemma oneObj_iso_flat {K : Type} [Field K] {k : ℕ} :
    MME.TensorObj.Isomorphic (MME.TensorObj.oneObj (K := K) (d := k))
      (flatObj K (fun _ => PUnit) (fun _ => (1 : K))) := by
  let fwd : ∀ _ : Fin k, K →ₗ[K] (PUnit → K) := fun _ =>
    { toFun := fun r _ => r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bwd : ∀ _ : Fin k, (PUnit → K) →ₗ[K] K := fun _ =>
    { toFun := fun v => v PUnit.unit
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hflat : (flatObj K (fun _ => PUnit) (fun _ => (1 : K))).t =
      tprod K (s := fun _ : Fin k => PUnit → K) (fun _ => fun _ => (1 : K)) := by
    dsimp only [flatObj]
    have huniq : (Finset.univ : Finset (∀ _ : Fin k, PUnit)) = {fun _ => PUnit.unit} := by
      ext f; simp
    rw [huniq, Finset.sum_singleton, one_smul]
    congr 1; funext s u; cases u; simp
  constructor
  · refine ⟨bwd, ?_⟩
    show PiTensorProduct.map bwd (flatObj K (fun _ => PUnit) (fun _ => (1 : K))).t =
      tprod K (s := fun _ : Fin k => K) (fun _ => (1 : K))
    rw [hflat, PiTensorProduct.map_tprod]; rfl
  · refine ⟨fwd, ?_⟩
    show PiTensorProduct.map fwd (tprod K (s := fun _ : Fin k => K) (fun _ => (1 : K))) =
      (flatObj K (fun _ => PUnit) (fun _ => (1 : K))).t
    rw [hflat, PiTensorProduct.map_tprod]; rfl

private lemma kronPow_iso_flat {K : Type} [Field K] {k : ℕ}
    {α : Fin k → Type} [∀ s, Fintype (α s)] (c : (∀ s, α s) → K) (d : ℕ) :
    MME.TensorObj.Isomorphic (kronPow (flatObj K α c) d)
      (flatObj K (fun s => Fin d → α s) (fun idx => ∏ r : Fin d, c (fun s => idx s r))) := by
  induction d with
  | zero =>
    let e : ∀ s : Fin k, PUnit ≃ (Fin 0 → α s) := fun s =>
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => PUnit.unit
        left_inv := fun u => by cases u; rfl
        right_inv := fun f => funext fun x => Fin.elim0 x }
    refine oneObj_iso_flat.trans ?_
    have h1 := flatObj_equiv_iso e (fun _ => (1 : K))
    simpa using h1
  | succ d ih =>
    change MME.TensorObj.Isomorphic
      (MME.TensorObj.kron (kronPow (flatObj K α c) d) (flatObj K α c)) _
    have h1 := kron_iso_compat ih (MME.TensorObj.Isomorphic.refl (flatObj K α c))
    have h2 := kron_flatObj_iso
      (fun idx : ∀ s, Fin d → α s => ∏ r : Fin d, c (fun s => idx s r)) c
    let e : ∀ s : Fin k, ((Fin d → α s) × α s) ≃ (Fin (d + 1) → α s) := fun s =>
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last d))
        left_inv := fun ⟨g, x⟩ => Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
        right_inv := fun f => Fin.snoc_init_self f }
    have h3 := flatObj_equiv_iso e
      (fun idx : ∀ s, (Fin d → α s) × α s =>
        (∏ r : Fin d, c (fun s => (idx s).1 r)) * c (fun s => (idx s).2))
    have hceq : (fun idx : ∀ s, Fin (d + 1) → α s =>
        (∏ r : Fin d, c (fun s => ((e s).symm (idx s)).1 r)) * c (fun s => ((e s).symm (idx s)).2)) =
        (fun idx : ∀ s, Fin (d + 1) → α s => ∏ r : Fin (d + 1), c (fun s => idx s r)) := by
      funext idx
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hceq] at h3
    exact h1.trans (h2.trans h3)

private lemma flatObj_iso_coordTensor {K : Type} [Field K] {k : ℕ}
    {α : Fin k → Type} [∀ s, Fintype (α s)] (c : (∀ s, α s) → K) :
    let n : Fin k → ℕ := fun s => Fintype.card (α s)
    let e : ∀ s, α s ≃ Fin (n s) := fun s => Fintype.equivFin (α s)
    MME.TensorObj.Isomorphic (flatObj K α c)
      (coordTensor K n (fun idx => c (fun s => (e s).symm (idx s)))) := by
  intro n e
  rw [coordTensor_eq_flatObj]
  exact flatObj_equiv_iso e c

/-! ### Zero-cast star restriction and price upper bound for `coordTensor` -/

private lemma edgeObj_t_ne_zero {K : Type} [Field K] (d : ℕ) (i j : Fin d) (q : ℕ) (hq : 0 < q) :
    (edgeObj K d i j q).t ≠ 0 := by
  unfold edgeObj
  by_cases hij : i = j
  · rw [dif_pos hij]
    intro h0
    have h1 := oneObj_iso_flat (K := K) (k := d)
    obtain ⟨f, hf⟩ := h1.2
    have hflat0 : (flatObj K (fun _ : Fin d => PUnit) (fun _ => (1 : K))).t = 0 := by
      rw [← hf, h0, map_zero]
    exact (flatObj_t_ne_zero_iff (K := K) (fun _ : ∀ _ : Fin d, PUnit => (1 : K))).mpr
      ⟨fun _ => PUnit.unit, one_ne_zero⟩ hflat0
  · rw [dif_neg hij]
    let dims : Fin d → ℕ := fun s => if s = i ∨ s = j then q else 1
    let idx0 : ∀ s : Fin d, Fin (dims s) := fun s =>
      if hs : s = i ∨ s = j then ⟨0, by simp [dims, hs]; exact hq⟩
      else ⟨0, by simp [dims, hs]⟩
    intro h0
    have hev : PiTensorProduct.lift (coordEval (K := K) idx0)
        (mkFinObj K dims <| ∑ m : Fin q,
          tprod K (s := finSpace K dims) fun s =>
            if hs : s = i ∨ s = j then
              Pi.single (⟨m.1, by simp only [dims, if_pos hs]; exact m.2⟩ : Fin (dims s)) (1 : K)
            else
              Pi.single (⟨0, by simp only [dims, if_neg hs]; omega⟩ : Fin (dims s)) (1 : K)).t = 1 := by
      dsimp only [mkFinObj]
      rw [map_sum, Finset.sum_eq_single ⟨0, hq⟩]
      · rw [PiTensorProduct.lift.tprod]
        show (∏ s : Fin d, _) = 1
        refine Finset.prod_eq_one fun s _ => ?_
        by_cases hs : s = i ∨ s = j <;> simp [hs, idx0]
      · intro m _ hm
        rw [PiTensorProduct.lift.tprod]
        show (∏ s : Fin d, _) = 0
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hi : i = i ∨ i = j := Or.inl rfl
        have hne : (⟨0, by simp [dims]; exact hq⟩ : Fin (dims i)) ≠
            ⟨m.1, by simp only [dims, if_pos hi]; exact m.2⟩ := fun heq =>
          hm (Fin.ext (congrArg Fin.val heq).symm)
        dsimp only [idx0]
        rw [dif_pos hi, dif_pos hi, Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [h0, map_zero] at hev
    exact zero_ne_one hev

private def starEdgeDim {k : ℕ} (n : Fin k → ℕ) (j : Fin k) (s : Fin (k + 1)) : ℕ :=
  if s = Fin.last k ∨ s = Fin.castSucc j then n j else 1

private def starEdgeCoeff (K : Type) [Field K] {k : ℕ} (n : Fin k → ℕ) (j : Fin k)
    (idx : ∀ s : Fin (k + 1), Fin (starEdgeDim n j s)) : K :=
  if (idx (Fin.last k)).1 = (idx (Fin.castSucc j)).1 then 1 else 0

private lemma edgeObj_eq_flatObj {K : Type} [Field K] {k : ℕ} (n : Fin k → ℕ) (j : Fin k) :
    edgeObj K (k + 1) (Fin.last k) (Fin.castSucc j) (n j) =
      flatObj K (fun s => Fin (starEdgeDim n j s)) (starEdgeCoeff K n j) := by
  have hne : Fin.last k ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
  unfold edgeObj
  rw [dif_neg hne]
  dsimp only [mkFinObj, flatObj, starEdgeCoeff]
  congr 1
  let dims : Fin (k + 1) → ℕ := starEdgeDim n j
  let mkIdx : Fin (n j) → (∀ s : Fin (k + 1), Fin (dims s)) := fun m s =>
    if hs : s = Fin.last k ∨ s = Fin.castSucc j then
      ⟨m.1, by simp only [dims, starEdgeDim, if_pos hs]; exact m.2⟩
    else ⟨0, by simp only [dims, starEdgeDim, if_neg hs]; omega⟩
  have hmk_inj : Function.Injective mkIdx := by
    intro m₁ m₂ h
    have h1 := congrFun h (Fin.last k)
    have hl : Fin.last k = Fin.last k ∨ Fin.last k = Fin.castSucc j := Or.inl rfl
    simp only [mkIdx, dif_pos hl] at h1
    have hval := congrArg Fin.val h1
    exact Fin.ext hval
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkIdx))]
  · rw [Finset.sum_image (fun a _ b _ h => hmk_inj h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hl : Fin.last k = Fin.last k ∨ Fin.last k = Fin.castSucc j := Or.inl rfl
    have hj : Fin.castSucc j = Fin.last k ∨ Fin.castSucc j = Fin.castSucc j := Or.inr rfl
    have hc : (if (mkIdx m (Fin.last k)).1 = (mkIdx m (Fin.castSucc j)).1 then (1 : K) else 0) = 1 := by
      simp [mkIdx, dif_pos hl, dif_pos hj]
    rw [hc, one_smul]
    congr 1; funext s
    by_cases hs : s = Fin.last k ∨ s = Fin.castSucc j
    · simp only [mkIdx, dif_pos hs]; exact pi_single_congr_dec _ _ _ 1
    · simp only [mkIdx, dif_neg hs]; exact pi_single_congr_dec _ _ _ 1
  · intro idx _ hnot
    suffices h0 : (if (idx (Fin.last k)).1 = (idx (Fin.castSucc j)).1 then (1 : K) else 0) = 0 by
      rw [h0, zero_smul]
    by_contra hc1
    have heq : (idx (Fin.last k)).1 = (idx (Fin.castSucc j)).1 := by
      split_ifs at hc1 with h
      · exact h
      · exact (hc1 rfl).elim
    have hlt : (idx (Fin.last k)).1 < n j := by
      have := (idx (Fin.last k)).2
      simp only [dims, starEdgeDim] at this
      exact this
    apply hnot
    refine Finset.mem_image.mpr ⟨⟨(idx (Fin.last k)).1, hlt⟩, Finset.mem_univ _, ?_⟩
    funext s
    by_cases hs : s = Fin.last k ∨ s = Fin.castSucc j
    · rcases hs with rfl | rfl
      · apply Fin.ext; simp [mkIdx]
      · apply Fin.ext; simp [mkIdx, heq]
    · have hs0 : (idx s).1 = 0 := by
        have := (idx s).2
        simp only [dims, starEdgeDim, if_neg hs] at this
        omega
      apply Fin.ext; simp [mkIdx, dif_neg hs, hs0]

private def starObjAux (K : Type) [Field K] {k : ℕ} (n : Fin k → ℕ) :
    ∀ m : ℕ, m ≤ k → MME.TensorObj K (k + 1)
  | 0, _ => MME.TensorObj.oneObj
  | m + 1, hm =>
    MME.TensorObj.kron (starObjAux K n m (Nat.le_of_succ_le hm))
      (edgeObj K (k + 1) (Fin.last k) (Fin.castSucc ⟨m, hm⟩) (n ⟨m, hm⟩))

private lemma starObjAux_iso_flat (K : Type) [Field K] {k : ℕ} (n : Fin k → ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k),
      MME.TensorObj.Isomorphic (starObjAux K n m hm)
        (flatObj K (fun s => ∀ j : Fin m, Fin (starEdgeDim n ⟨j.1, by omega⟩ s))
          (fun idx => ∏ j : Fin m, starEdgeCoeff K n ⟨j.1, by omega⟩ (fun s => idx s j))) := by
  intro m
  induction m with
  | zero =>
    intro hm
    let e : ∀ s : Fin (k + 1), PUnit ≃ (∀ j : Fin 0, Fin (starEdgeDim n ⟨j.1, by omega⟩ s)) :=
      fun _ =>
        { toFun := fun _ j => Fin.elim0 j
          invFun := fun _ => PUnit.unit
          left_inv := fun u => by cases u; rfl
          right_inv := fun f => funext fun x => Fin.elim0 x }
    refine oneObj_iso_flat.trans ?_
    have h1 := flatObj_equiv_iso e (fun _ => (1 : K))
    simpa using h1
  | succ m ih =>
    intro hm
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    let j0 : Fin k := ⟨m, hm⟩
    have h1 : MME.TensorObj.Isomorphic (starObjAux K n (m + 1) hm)
        (MME.TensorObj.kron
          (flatObj K (fun s => ∀ j : Fin m, Fin (starEdgeDim n ⟨j.1, by omega⟩ s))
            (fun idx => ∏ j : Fin m, starEdgeCoeff K n ⟨j.1, by omega⟩ (fun s => idx s j)))
          (flatObj K (fun s => Fin (starEdgeDim n j0 s)) (starEdgeCoeff K n j0))) := by
      change MME.TensorObj.Isomorphic
        (MME.TensorObj.kron (starObjAux K n m hm') (edgeObj K (k + 1) (Fin.last k) (Fin.castSucc j0) (n j0))) _
      rw [edgeObj_eq_flatObj n j0]
      exact kron_iso_compat (ih hm') (MME.TensorObj.Isomorphic.refl _)
    have h2 := kron_flatObj_iso
      (fun idx : ∀ s, ∀ j : Fin m, Fin (starEdgeDim n ⟨j.1, by omega⟩ s) =>
        ∏ j : Fin m, starEdgeCoeff K n ⟨j.1, by omega⟩ (fun s => idx s j))
      (starEdgeCoeff K n j0)
    let e : ∀ s : Fin (k + 1),
        ((∀ j : Fin m, Fin (starEdgeDim n ⟨j.1, by omega⟩ s)) × Fin (starEdgeDim n j0 s)) ≃
          (∀ j : Fin (m + 1), Fin (starEdgeDim n ⟨j.1, by omega⟩ s)) := fun s =>
      { toFun := fun ⟨f, x⟩ j =>
          Fin.lastCases (motive := fun j : Fin (m + 1) => Fin (starEdgeDim n ⟨j.1, by omega⟩ s))
            x (fun j' => f j') j
        invFun := fun g => (fun j' => g j'.castSucc, g (Fin.last m))
        left_inv := fun ⟨f, x⟩ => Prod.ext (funext fun j' => by simp only [Fin.lastCases_castSucc])
          (by simp only [Fin.lastCases_last])
        right_inv := fun g => funext fun j => by
          cases j using Fin.lastCases with
          | last => simp only [Fin.lastCases_last]
          | cast j' => simp only [Fin.lastCases_castSucc] }
    have h3 := flatObj_equiv_iso e
      (fun idx : ∀ s, (∀ j : Fin m, Fin (starEdgeDim n ⟨j.1, by omega⟩ s)) × Fin (starEdgeDim n j0 s) =>
        (∏ j : Fin m, starEdgeCoeff K n ⟨j.1, by omega⟩ (fun s => (idx s).1 j)) *
        starEdgeCoeff K n j0 (fun s => (idx s).2))
    have hceq : (fun idx : ∀ s, ∀ j : Fin (m + 1), Fin (starEdgeDim n ⟨j.1, by omega⟩ s) =>
        (∏ j : Fin m, starEdgeCoeff K n ⟨j.1, by omega⟩ (fun s => ((e s).symm (idx s)).1 j)) *
        starEdgeCoeff K n j0 (fun s => ((e s).symm (idx s)).2)) =
        (fun idx => ∏ j : Fin (m + 1), starEdgeCoeff K n ⟨j.1, by omega⟩ (fun s => idx s j)) := by
      funext idx
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hceq] at h3
    exact h1.trans (h2.trans h3)

private lemma tprod_singleton_add {K : Type} [Field K] {ι : Type} [DecidableEq ι]
    {V : ι → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
    (x₀ : ι) (huniq : ∀ x : ι, x = x₀) (v₁ v₂ : V x₀) :
    tprod K (s := V) (fun x => (huniq x).symm ▸ (v₁ + v₂)) =
      tprod K (s := V) (fun x => (huniq x).symm ▸ v₁) +
        tprod K (s := V) (fun x => (huniq x).symm ▸ v₂) := by
  have heq : ∀ w : V x₀, (fun x : ι => (huniq x).symm ▸ w) =
      Function.update (fun x : ι => (0 : V x)) x₀ w := fun w => by
    funext x
    have hx := huniq x
    subst hx
    simp
  rw [heq (v₁ + v₂), heq v₁, heq v₂]
  exact MultilinearMap.map_update_add (tprod K) (fun _ => 0) x₀ v₁ v₂

private lemma tprod_singleton_smul {K : Type} [Field K] {ι : Type} [DecidableEq ι]
    {V : ι → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
    (x₀ : ι) (huniq : ∀ x : ι, x = x₀) (r : K) (v : V x₀) :
    tprod K (s := V) (fun x => (huniq x).symm ▸ (r • v)) =
      r • tprod K (s := V) (fun x => (huniq x).symm ▸ v) := by
  have heq : ∀ w : V x₀, (fun x : ι => (huniq x).symm ▸ w) =
      Function.update (fun x : ι => (0 : V x)) x₀ w := fun w => by
    funext x
    have hx := huniq x
    subst hx
    simp
  rw [heq (r • v), heq v]
  exact MultilinearMap.map_update_smul (tprod K) (fun _ => 0) x₀ r v

private lemma star_restrict_coordTensor (K : Type) [Field K] {k : ℕ}
    (n : Fin k → ℕ) (c : (∀ s : Fin k, Fin (n s)) → K) :
    MME.TensorObj.Restrict (relabelObj K Fin.castSucc (coordTensor K n c))
      (starObjAux K n k (le_refl k)) := by
  have hiso := starObjAux_iso_flat K n k (le_refl k)
  refine MME.TensorObj.Restrict.trans ?_ hiso.2
  let αs : Fin (k + 1) → Type := fun s => ∀ j : Fin k, Fin (starEdgeDim n j s)
  let cStar : (∀ s, αs s) → K := fun idx => ∏ j : Fin k, starEdgeCoeff K n j (fun s => idx s j)
  have hdim_last : ∀ j : Fin k, starEdgeDim n j (Fin.last k) = n j :=
    fun j => by simp [starEdgeDim]
  have hdim_diag : ∀ i : Fin k, starEdgeDim n i (Fin.castSucc i) = n i := fun i => by
    unfold starEdgeDim; rw [if_pos (Or.inr rfl)]
  have hdim_off : ∀ (i j : Fin k), j ≠ i → starEdgeDim n j (Fin.castSucc i) = 1 := fun i j hne => by
    have h1 : ¬ (Fin.castSucc i = Fin.last k ∨ Fin.castSucc i = Fin.castSucc j) := by
      rintro (h | h)
      · exact (Fin.castSucc_lt_last i).ne h
      · exact hne (Fin.castSucc_inj.mp h).symm
    unfold starEdgeDim; rw [if_neg h1]
  let mkLast : (∀ j : Fin k, Fin (n j)) → αs (Fin.last k) :=
    fun a j => Fin.cast (hdim_last j).symm (a j)
  let mkCast : ∀ (i : Fin k), Fin (n i) → αs (Fin.castSucc i) := fun i x j =>
    if hji : j = i then Fin.cast (by subst hji; exact (hdim_diag j).symm) (hji.symm ▸ x)
    else ⟨0, by rw [hdim_off i j hji]; omega⟩
  let fLast : (αs (Fin.last k) → K) →ₗ[K]
      PiTensorProduct K (fun x : { i : Fin k // Fin.castSucc i = Fin.last k } =>
        (coordTensor K n c).V x.1) :=
    { toFun := fun v =>
        (∑ a : ∀ j : Fin k, Fin (n j), c a * v (mkLast a)) •
          tprod K (s := fun x : { i : Fin k // Fin.castSucc i = Fin.last k } =>
            (coordTensor K n c).V x.1) (fun x =>
            False.elim ((Fin.castSucc_lt_last x.1).ne x.2))
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, mul_smul]
        rfl }
  let gCast : ∀ i : Fin k, (αs (Fin.castSucc i) → K) →ₗ[K] (Fin (n i) → K) := fun i =>
    { toFun := fun v x => v (mkCast i x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let liftCast : ∀ i : Fin k, (Fin (n i) → K) →ₗ[K]
      PiTensorProduct K (fun x : { j : Fin k // Fin.castSucc j = Fin.castSucc i } =>
        (coordTensor K n c).V x.1) :=
    fun i =>
    let huniq : ∀ x : { j : Fin k // Fin.castSucc j = Fin.castSucc i }, x = ⟨i, rfl⟩ :=
      fun x => Subtype.ext (Fin.castSucc_inj.mp x.2)
    { toFun := fun v =>
        tprod K (s := fun x : { j : Fin k // Fin.castSucc j = Fin.castSucc i } =>
          (coordTensor K n c).V x.1)
          (fun x => (huniq x).symm ▸ (v : (coordTensor K n c).V i))
      map_add' := fun v₁ v₂ =>
        tprod_singleton_add (V := fun x : { j : Fin k // Fin.castSucc j = Fin.castSucc i } =>
          (coordTensor K n c).V x.1)
          (⟨i, rfl⟩ : { j : Fin k // Fin.castSucc j = Fin.castSucc i }) huniq v₁ v₂
      map_smul' := fun r v =>
        show _ = r • _ from
          tprod_singleton_smul
            (V := fun x : { j : Fin k // Fin.castSucc j = Fin.castSucc i } =>
              (coordTensor K n c).V x.1)
            (⟨i, rfl⟩ : { j : Fin k // Fin.castSucc j = Fin.castSucc i }) huniq r v }
  let f : ∀ s : Fin (k + 1), (αs s → K) →ₗ[K]
      PiTensorProduct K (fun i : { i : Fin k // Fin.castSucc i = s } =>
        (coordTensor K n c).V i.1) := fun s =>
    Fin.lastCases (motive := fun s => (αs s → K) →ₗ[K]
        PiTensorProduct K (fun i : { i : Fin k // Fin.castSucc i = s } =>
          (coordTensor K n c).V i.1))
      fLast (fun i => (liftCast i).comp (gCast i)) s
  refine ⟨f, ?_⟩
  let mkAll : (∀ j : Fin k, Fin (n j)) → (∀ s : Fin (k + 1), αs s) := fun a s =>
    Fin.lastCases (motive := αs) (mkLast a) (fun i => mkCast i (a i)) s
  have hmkLast_inj : Function.Injective mkLast := fun a b h => funext fun j => by
    have h1 := congrArg Fin.val (congrFun h j)
    exact Fin.ext h1
  have hmkCast_inj : ∀ i, Function.Injective (mkCast i) := fun i x y h => by
    have h1 := congrFun h i
    simp only [mkCast, ↓reduceDIte] at h1
    have hval := congrArg Fin.val h1
    exact Fin.ext hval
  have hmkAll_inj : Function.Injective mkAll := fun a b h => by
    have h1 := congrFun h (Fin.last k)
    simp only [mkAll, Fin.lastCases_last] at h1
    exact hmkLast_inj h1
  have hflat_star : (flatObj K αs cStar).t =
      ∑ a : ∀ j : Fin k, Fin (n j),
        tprod K (s := fun s => αs s → K) (fun s => Pi.single (mkAll a s) (1 : K)) := by
    dsimp only [flatObj]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkAll))]
    · rw [Finset.sum_image (fun a _ b _ h => hmkAll_inj h)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc : cStar (mkAll a) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        have heq : (mkAll a (Fin.last k) j).1 = (mkAll a (Fin.castSucc j) j).1 := by
          simp [mkAll, mkLast, mkCast]
        unfold starEdgeCoeff
        exact if_pos heq
      rw [hc, one_smul]
      congr 1; funext s; exact pi_single_congr_dec _ _ (mkAll a s) 1
    · intro idx _ hnot
      suffices h0 : cStar idx = 0 by rw [h0, zero_smul]
      by_contra hne
      have hall : ∀ j : Fin k, (idx (Fin.last k) j).1 = (idx (Fin.castSucc j) j).1 := by
        intro j
        have hj : starEdgeCoeff K n j (fun s => idx s j) ≠ 0 :=
          fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        dsimp only [starEdgeCoeff] at hj
        split_ifs at hj with h
        · exact h
        · exact (hj rfl).elim
      let a : ∀ j : Fin k, Fin (n j) := fun j => Fin.cast (hdim_last j) (idx (Fin.last k) j)
      apply hnot
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
      funext s j
      refine Fin.lastCases (motive := fun s => mkAll a s j = idx s j) ?_ ?_ s
      · apply Fin.ext; simp [mkAll, mkLast, a]
      · intro i
        by_cases hji : j = i
        · subst hji
          apply Fin.ext
          simp only [mkAll, Fin.lastCases_castSucc, mkCast, ↓reduceDIte, Fin.val_cast, a]
          exact hall j
        · apply Fin.ext
          have h0 : (idx (Fin.castSucc i) j).1 = 0 := by
            have hlt := (idx (Fin.castSucc i) j).2
            have heq1 := hdim_off i j hji
            omega
          simp [mkAll, mkCast, dif_neg hji, h0]
  show PiTensorProduct.map f (flatObj K αs cStar).t =
    PiTensorProduct.lift (relabelMultilinear K Fin.castSucc (coordTensor K n c)) (coordTensor K n c).t
  rw [hflat_star, map_sum]
  let eSingle : (∀ s : Fin k, Fin (n s)) → (∀ i : Fin k, (coordTensor K n c).V i) :=
    fun idx s => Pi.single (idx s) (1 : K)
  change _ = PiTensorProduct.lift (relabelMultilinear K Fin.castSucc (coordTensor K n c))
    (∑ idx : ∀ s : Fin k, Fin (n s), c idx • tprod K (eSingle idx))
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PiTensorProduct.map_tprod, map_smul, PiTensorProduct.lift.tprod]
  have hlast_val :
      f (Fin.last k) (Pi.single (mkAll a (Fin.last k)) (1 : K)) =
        c a • tprod K (s := fun x : { i : Fin k // Fin.castSucc i = Fin.last k } =>
          (coordTensor K n c).V x.1) (fun x =>
          False.elim ((Fin.castSucc_lt_last x.1).ne x.2)) := by
    simp only [f, mkAll, Fin.lastCases_last]
    dsimp only [fLast, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne
      have hne' : mkLast b ≠ mkLast a := fun h => hne (hmkLast_inj h)
      simp [Pi.single_eq_of_ne hne']
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hcast_val : ∀ i : Fin k,
      gCast i (Pi.single (mkCast i (a i)) (1 : K)) = Pi.single (a i) (1 : K) := by
    intro i; funext x
    by_cases h : x = a i
    · subst h; simp [gCast]
    · have h' : mkCast i x ≠ mkCast i (a i) := fun heq => h (hmkCast_inj i heq)
      simp [gCast, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  have hvec_eq :
      (fun s : Fin (k + 1) => f s (Pi.single (mkAll a s) (1 : K))) =
        Function.update
          (fun s : Fin (k + 1) => tprod K (fun x : { i : Fin k // Fin.castSucc i = s } =>
            eSingle a x.1))
          (Fin.last k)
          (c a • tprod K (fun x : { i : Fin k // Fin.castSucc i = Fin.last k } =>
            eSingle a x.1)) := by
    funext s
    refine Fin.lastCases ?_ ?_ s
    · rw [Function.update_self, hlast_val]
      congr 2; funext x; exact False.elim ((Fin.castSucc_lt_last x.1).ne x.2)
    · intro i
      rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
      simp only [f, mkAll, Fin.lastCases_castSucc, LinearMap.comp_apply, hcast_val i]
      show tprod K (s := fun x : { j : Fin k // Fin.castSucc j = Fin.castSucc i } =>
          (coordTensor K n c).V x.1) _ = _
      congr 1; funext ⟨j, hj⟩
      have hji : j = i := Fin.castSucc_inj.mp hj
      subst hji; exact pi_single_congr_dec _ _ (a j) 1
  rw [hvec_eq, MultilinearMap.map_update_smul, Function.update_eq_self]
  rfl

private lemma starObj_price_eq {K : Type} [Field K] {k : ℕ} (hk : 1 < k + 1)
    (P : Price K (k + 1) hk) (n : Fin k → ℕ) (hn : ∀ j, 0 < n j) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (starObjAux K n m hm).t ≠ 0 ∧
      P.eval (starObjAux K n m hm) =
        ∑ j : Fin m, P.dist (Fin.last k) (Fin.castSucc ⟨j.1, by omega⟩) *
          Real.log (n ⟨j.1, by omega⟩ : ℝ) := by
  have hpb1 := price_basics.1 K hk P
  have hpb_dist := price_basics.2.2.1 K hk P
  intro m
  induction m with
  | zero =>
    intro hm
    have hone_ne : (MME.TensorObj.oneObj (K := K) (d := k + 1)).t ≠ 0 := by
      have h := edgeObj_t_ne_zero (K := K) (k + 1) ⟨0, by omega⟩ ⟨0, by omega⟩ 1 (by omega)
      simp only [edgeObj] at h
      exact h
    refine ⟨hone_ne, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h0 := hpb1.2.2.2.2.1 (MME.TensorObj.oneObj (K := K) (d := k + 1)) 0 hone_ne
    simp only [kronPow, Nat.cast_zero, zero_mul] at h0
    exact h0
  | succ m ih =>
    intro hm
    obtain ⟨hprev_ne, hprev_eq⟩ := ih (Nat.le_of_succ_le hm)
    let j0 : Fin k := ⟨m, hm⟩
    have hedge_ne : (edgeObj K (k + 1) (Fin.last k) (Fin.castSucc j0) (n j0)).t ≠ 0 :=
      edgeObj_t_ne_zero (k + 1) (Fin.last k) (Fin.castSucc j0) (n j0) (hn j0)
    have hne : (starObjAux K n (m + 1) hm).t ≠ 0 := by
      have hiso := starObjAux_iso_flat K n (m + 1) hm
      intro h0
      obtain ⟨g, hg⟩ := hiso.2
      have hflat0 : (flatObj K (fun s => ∀ j : Fin (m + 1), Fin (starEdgeDim n ⟨j.1, by omega⟩ s))
          (fun idx => ∏ j : Fin (m + 1), starEdgeCoeff K n ⟨j.1, by omega⟩ (fun s => idx s j))).t = 0 := by
        rw [← hg, h0, map_zero]
      have hflat_ne : (flatObj K (fun s => ∀ j : Fin (m + 1), Fin (starEdgeDim n ⟨j.1, by omega⟩ s))
          (fun idx => ∏ j : Fin (m + 1), starEdgeCoeff K n ⟨j.1, by omega⟩ (fun s => idx s j))).t ≠ 0 := by
        rw [flatObj_t_ne_zero_iff]
        have hpos_dim : ∀ (s : Fin (k + 1)) (j : Fin (m + 1)),
            0 < starEdgeDim n ⟨j.1, by omega⟩ s := by
          intro s j; dsimp only [starEdgeDim]; split_ifs
          · exact hn ⟨j.1, by omega⟩
          · omega
        refine ⟨fun s j => ⟨0, hpos_dim s j⟩, ?_⟩
        have h1 : (∏ j : Fin (m + 1),
            starEdgeCoeff K n ⟨j.1, by omega⟩ (fun s => ⟨0, hpos_dim s j⟩)) = 1 :=
          Finset.prod_eq_one fun j _ => by simp [starEdgeCoeff]
        rw [h1]; exact one_ne_zero
      exact hflat_ne hflat0
    refine ⟨hne, ?_⟩
    change P.eval (MME.TensorObj.kron (starObjAux K n m (Nat.le_of_succ_le hm))
        (edgeObj K (k + 1) (Fin.last k) (Fin.castSucc j0) (n j0))) = _
    rw [hpb1.2.2.2.1 _ _ hprev_ne hedge_ne, hprev_eq,
        hpb_dist.2.2.2.2.2 (Fin.last k) (Fin.castSucc j0) (n j0) (hn j0)]
    rw [Fin.sum_univ_castSucc]
    rfl

private lemma relabel_castSucc_ne_zero {K : Type} [Field K] {k : ℕ}
    (n : Fin k → ℕ) (c : (∀ j : Fin k, Fin (n j)) → K) (hc : (coordTensor K n c).t ≠ 0) :
    (relabelObj K Fin.castSucc (coordTensor K n c)).t ≠ 0 := by
  obtain ⟨idx₀, hidx₀⟩ := (coordTensor_t_ne_zero_iff n c).mp hc
  intro h0
  let evF : ∀ s : Fin (k + 1),
      PiTensorProduct K (fun i : { i : Fin k // Fin.castSucc i = s } =>
        (coordTensor K n c).V i.1) →ₗ[K] K := fun s =>
    Fin.lastCases (motive := fun s =>
        PiTensorProduct K (fun i : { i : Fin k // Fin.castSucc i = s } =>
          (coordTensor K n c).V i.1) →ₗ[K] K)
      (PiTensorProduct.lift
        { toFun := fun _ => (1 : K)
          map_update_add' := fun _ j _ _ => False.elim ((Fin.castSucc_lt_last j.1).ne j.2)
          map_update_smul' := fun _ j _ _ => False.elim ((Fin.castSucc_lt_last j.1).ne j.2) })
      (fun i =>
        PiTensorProduct.lift
          { toFun := fun v : ∀ x : { j : Fin k // Fin.castSucc j = Fin.castSucc i },
                (coordTensor K n c).V x.1 =>
              ∏ x : { j : Fin k // Fin.castSucc j = Fin.castSucc i }, v x (idx₀ x.1)
            map_update_add' := fun v x₀ a b => by
              have hx₀ : x₀ = ⟨i, rfl⟩ := Subtype.ext (Fin.castSucc_inj.mp x₀.2)
              subst hx₀
              have huniv : (Finset.univ : Finset { j : Fin k // Fin.castSucc j = Fin.castSucc i }) =
                  {⟨i, rfl⟩} := by
                ext ⟨j, hj⟩; simp [Fin.castSucc_inj.mp hj]
              rw [huniv]; simp; rfl
            map_update_smul' := fun v x₀ r a => by
              have hx₀ : x₀ = ⟨i, rfl⟩ := Subtype.ext (Fin.castSucc_inj.mp x₀.2)
              subst hx₀
              have huniv : (Finset.univ : Finset { j : Fin k // Fin.castSucc j = Fin.castSucc i }) =
                  {⟨i, rfl⟩} := by
                ext ⟨j, hj⟩; simp [Fin.castSucc_inj.mp hj]
              rw [huniv]; simp; rfl })
      s
  let evAll : PiTensorProduct K
      (fun j : Fin (k + 1) => PiTensorProduct K (fun i : { i : Fin k // Fin.castSucc i = j } =>
        (coordTensor K n c).V i.1)) →ₗ[K] K :=
    PiTensorProduct.lift
      { toFun := fun w => ∏ s : Fin (k + 1), evF s (w s)
        map_update_add' := fun w s₀ a b => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
          simp only [Function.update_self, map_add]
          have hrest : ∀ z, (∏ s ∈ Finset.univ.erase s₀, evF s (Function.update w s₀ z s)) =
              ∏ s ∈ Finset.univ.erase s₀, evF s (w s) := fun z =>
            Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
          rw [hrest (a + b), hrest a, hrest b, add_mul]
        map_update_smul' := fun w s₀ r a => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
          simp only [Function.update_self, map_smul, smul_eq_mul]
          have hrest : ∀ z, (∏ s ∈ Finset.univ.erase s₀, evF s (Function.update w s₀ z s)) =
              ∏ s ∈ Finset.univ.erase s₀, evF s (w s) := fun z =>
            Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
          rw [hrest (r • a), hrest a, mul_assoc] }
  have hev : evAll (relabelObj K Fin.castSucc (coordTensor K n c)).t = c idx₀ := by
    let eSingle : (∀ s : Fin k, Fin (n s)) → (∀ i : Fin k, (coordTensor K n c).V i) :=
      fun idx s => Pi.single (idx s) (1 : K)
    have hrel_t : (relabelObj K Fin.castSucc (coordTensor K n c)).t =
        ∑ idx : ∀ s : Fin k, Fin (n s),
          PiTensorProduct.lift (relabelMultilinear K Fin.castSucc (coordTensor K n c))
            (c idx • tprod K (eSingle idx)) := by
      show PiTensorProduct.lift (relabelMultilinear K Fin.castSucc (coordTensor K n c))
        (∑ idx : ∀ s : Fin k, Fin (n s), c idx • tprod K (eSingle idx)) = _
      exact map_sum _ _ _
    rw [hrel_t, map_sum, Finset.sum_eq_single idx₀]
    · rw [map_smul, map_smul, PiTensorProduct.lift.tprod]
      dsimp only [relabelMultilinear, MultilinearMap.coe_mk, evAll]
      rw [PiTensorProduct.lift.tprod]
      simp only [MultilinearMap.coe_mk]
      have hprod1 : (∏ s : Fin (k + 1), evF s (tprod K fun i : { i : Fin k // Fin.castSucc i = s } =>
          eSingle idx₀ i.1)) = 1 := by
        refine Finset.prod_eq_one fun s _ => ?_
        refine Fin.lastCases ?_ ?_ s
        · simp only [evF, Fin.lastCases_last, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
        · intro i
          simp only [evF, Fin.lastCases_castSucc, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
          exact Finset.prod_eq_one fun x _ => by simp [eSingle]
      rw [hprod1, smul_eq_mul, mul_one]
    · intro j _ hne
      rw [map_smul, map_smul, PiTensorProduct.lift.tprod]
      dsimp only [relabelMultilinear, MultilinearMap.coe_mk, evAll]
      rw [PiTensorProduct.lift.tprod]
      simp only [MultilinearMap.coe_mk]
      have hex : ∃ i : Fin k, j i ≠ idx₀ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hprod0 : (∏ s : Fin (k + 1), evF s (tprod K fun i : { i : Fin k // Fin.castSucc i = s } =>
          eSingle j i.1)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (Fin.castSucc i₀)) ?_
        simp only [evF, Fin.lastCases_castSucc, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, rfl⟩ : { i : Fin k // Fin.castSucc i = Fin.castSucc i₀ }))
          (Pi.single_eq_of_ne hi₀.symm _)
      rw [hprod0, smul_eq_mul, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have h0' : (relabelObj K Fin.castSucc (coordTensor K n c)).t =
      (0 : PiTensorProduct K (fun j : Fin (k + 1) =>
        PiTensorProduct K (fun i : { i : Fin k // Fin.castSucc i = j } =>
          (coordTensor K n c).V i.1))) := h0
  rw [h0', map_zero] at hev
  exact hidx₀ hev.symm

private lemma spectral_star_upper_bound {K : Type} [Field K] {k : ℕ} (hk : 1 < k)
    (X : SpectralSpace K) (x : Fin k → X.carrier) (o' : X.carrier)
    (n : Fin k → ℕ) (hn : ∀ j, 0 < n j)
    (c : (∀ j : Fin k, Fin (n j)) → K) (hc : (coordTensor K n c).t ≠ 0) :
    (X.price hk x).eval (coordTensor K n c) ≤
      ∑ j : Fin k, dist o' (x j) * Real.log (n j : ℝ) := by
  have hk1 : 1 < k + 1 := by omega
  let x' : Fin (k + 1) → X.carrier := Fin.snoc x o'
  have hx'_comp : x' ∘ Fin.castSucc = x := by funext j; simp [x']
  have hrel_ne := relabel_castSucc_ne_zero n c hc
  have h1 : (X.price hk x).eval (coordTensor K n c) =
      (X.price hk1 x').eval (relabelObj K Fin.castSucc (coordTensor K n c)) := by
    have := X.price_relabel hk hk1 Fin.castSucc x' (coordTensor K n c) hc
    simpa [hx'_comp] using this
  have h2 : (X.price hk1 x').eval (relabelObj K Fin.castSucc (coordTensor K n c)) ≤
      (X.price hk1 x').eval (starObjAux K n k (le_refl k)) :=
    (price_basics.1 K hk1 (X.price hk1 x')).2.2.1 _ _ (star_restrict_coordTensor K n c) hrel_ne
  have h3 := (starObj_price_eq hk1 (X.price hk1 x') n hn k (le_refl k)).2
  rw [h1]
  refine h2.trans (le_of_eq (h3.trans ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [X.price_edge hk1 x']
  simp [x']

/-! ### Base change of `cauchyTensorObj`, `H_set` equivalence, and uniform planting comparison -/

private lemma cauchyKernel_map_ringHom {K L : Type} [Field K] [Field L]
    (σ : K →+* L) (z w : K) (m n : ℕ) :
    σ (cauchyKernel z w m n) = cauchyKernel (σ z) (σ w) m n := by
  unfold cauchyKernel
  by_cases h : z = w
  · subst h; simp
  · have h' : σ z ≠ σ w := fun heq => h (σ.injective heq)
    rw [if_neg h, if_neg h']
    simp [map_mul, map_pow, map_inv₀, map_sub, map_neg, map_one, map_natCast]

private lemma cauchyPairEntry_map_ringHom {K L : Type} [Field K] [Field L]
    (σ : K →+* L) {k : ℕ} (z : Fin k → K) (a b : Fin k × ℕ) :
    σ (cauchyPairEntry z a b) = cauchyPairEntry (σ ∘ z) a b := by
  unfold cauchyPairEntry
  by_cases h : a.1 = b.1
  · simp [h]
  · simp [h, cauchyKernel_map_ringHom]

private lemma cauchyTensorObj_t_ne_zero_iff_map {K L : Type} [Field K] [Field L]
    (σ : K →+* L) {k : ℕ} (z : Fin k → K) (m : Fin k → ℕ) :
    (cauchyTensorObj K z m).t ≠ 0 ↔ (cauchyTensorObj L (σ ∘ z) m).t ≠ 0 := by
  rw [cauchyTensorObj_eq_flatObj, cauchyTensorObj_eq_flatObj,
      flatObj_t_ne_zero_iff, flatObj_t_ne_zero_iff]
  refine exists_congr fun I => ?_
  have hpf : σ (pfaffianList (cauchyPairEntry z) (cauchyVerts I)) =
      pfaffianList (cauchyPairEntry (σ ∘ z)) (cauchyVerts I) := by
    rw [local_conc_step1.2.2.1 σ (cauchyPairEntry z) (cauchyVerts I)]
    congr 1; funext a b; exact cauchyPairEntry_map_ringHom σ z a b
  rw [← hpf]
  exact ⟨fun h h0 => h (σ.injective (h0.trans (map_zero σ).symm)),
    fun h h0 => h (by rw [h0, map_zero])⟩

private lemma normWidth_le_iff_floor (b : ℕ) (hb : 0 < b) (m : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    normWidth b m ≤ w ↔ m ≤ Nat.floor (2 * ((b : ℝ) * w / lambdaConst) ^ 2) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlc_pos : 0 < lambdaConst := by unfold lambdaConst; positivity
  unfold normWidth
  rw [div_le_iff₀ hb_pos, mul_comm lambdaConst, ← le_div_iff₀ hlc_pos, mul_comm w (b : ℝ)]
  have hrhs_nn : 0 ≤ (b : ℝ) * w / lambdaConst := by positivity
  rw [Real.sqrt_le_iff]
  have h1 : (m : ℝ) / 2 ≤ ((b : ℝ) * w / lambdaConst) ^ 2 ↔
      (m : ℝ) ≤ 2 * ((b : ℝ) * w / lambdaConst) ^ 2 := by
    constructor <;> intro h <;> linarith
  have h2 : (0 : ℝ) ≤ (b : ℝ) * w / lambdaConst ∧ (m : ℝ) / 2 ≤ ((b : ℝ) * w / lambdaConst) ^ 2 ↔
      (m : ℝ) ≤ 2 * ((b : ℝ) * w / lambdaConst) ^ 2 := by
    rw [and_iff_right hrhs_nn, h1]
  rw [h2]
  exact (Nat.le_floor_iff (by positivity)).symm

private lemma toQ_ne_zero_of_t_ne_zero {K : Type} [Field K] {k : ℕ}
    {X : MME.TensorObj K k} (hX : X.t ≠ 0) : MME.TensorQ.toQ X ≠ 0 := by
  intro h0
  have hiso : MME.TensorObj.Isomorphic X MME.TensorObj.zeroObj := MME.TensorQ.toQ_eq_iff.mp h0
  obtain ⟨f, hf⟩ := hiso.1
  apply hX
  rw [← hf]
  show PiTensorProduct.map f (0 : PiTensorProduct K (fun _ : Fin k => PUnit)) = 0
  exact map_zero _

private lemma toQ_kronPow {K : Type} [Field K] {k : ℕ} (X : MME.TensorObj K k) (d : ℕ) :
    MME.TensorQ.toQ (kronPow X d) = (MME.TensorQ.toQ X) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change MME.TensorQ.toQ (MME.TensorObj.kron (kronPow X d) X) = (MME.TensorQ.toQ X) ^ (d + 1)
    rw [pow_succ, ← ih]
    rfl

private lemma diagObj_restrict_mono {K : Type} [Field K] {k : ℕ} (hk : 1 < k)
    {C N : ℕ} (hCN : C ≤ N) :
    MME.TensorObj.Restrict (MME.TensorObj.diagObj K k C) (MME.TensorObj.diagObj K k N) := by
  have hle := (MME.TensorQ.tensorStrassen K k hk).nat_order_embedding C N |>.mpr hCN
  exact (MME.TensorQ.le_toQ _ _).mp hle

private lemma diagObj_eq_coordTensor {K : Type} [Field K] {k : ℕ} (hk : 0 < k) (q : ℕ) :
    MME.TensorObj.diagObj K k q =
      coordTensor K (fun _ => q) (fun idx => if ∀ s : Fin k, idx s = idx ⟨0, hk⟩ then 1 else 0) := by
  dsimp only [MME.TensorObj.diagObj, coordTensor, mkFinObj]
  congr 1
  let diagF : Fin q → (Fin k → Fin q) := fun m _ => m
  have hdiag_inj : Function.Injective diagF := fun a b h => congrFun h ⟨0, hk⟩
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image diagF))]
  · rw [Finset.sum_image (fun a _ b _ h => hdiag_inj h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [diagF]
  · intro idx _ hnot
    have hne : ¬ ∀ s : Fin k, idx s = idx ⟨0, hk⟩ := fun hall =>
      hnot (Finset.mem_image.mpr ⟨idx ⟨0, hk⟩, Finset.mem_univ _, funext fun s => (hall s).symm⟩)
    rw [if_neg hne, zero_smul]

private lemma planting_Mu_lower_bound {F : Type} [Field F] {ν : ℕ} (hν : 1 < ν)
    (P_F : Price F ν hν) (hPF_s1 : P_F.scale = 1)
    (X : SpectralSpace F) (ι : Fin ν → X.carrier)
    (hι : ∀ T : MME.TensorObj F ν, T.t ≠ 0 → (X.price hν ι).eval T = P_F.eval T)
    (u : Fin ν → ℝ) (hu_lb : ∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ) :
    let S_u : Set ℝ := { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin ν, u i * dist o' (ι i) }
    S_u.Nonempty ∧ (∀ r ∈ S_u, (1 : ℝ) / (ν : ℝ) ≤ r) ∧ (1 : ℝ) / (ν : ℝ) ≤ sInf S_u := by
  intro S_u
  have hSu_ne : S_u.Nonempty := ⟨∑ i, u i * dist (ι ⟨0, by omega⟩) (ι i), ι ⟨0, by omega⟩, rfl⟩
  have hSu_lb : ∀ r ∈ S_u, (1 : ℝ) / (ν : ℝ) ≤ r := by
    rintro r ⟨o', rfl⟩
    let c2 : (∀ _ : Fin ν, Fin 2) → F := fun idx => if ∀ s : Fin ν, idx s = idx ⟨0, by omega⟩ then 1 else 0
    have hdiag2_ne : (coordTensor F (fun _ : Fin ν => 2) c2).t ≠ 0 := by
      rw [coordTensor_t_ne_zero_iff]
      exact ⟨fun _ => ⟨0, by omega⟩, by simp [c2]⟩
    have hdiag_val : (X.price hν ι).eval (coordTensor F (fun _ : Fin ν => 2) c2) = Real.log 2 := by
      rw [hι _ hdiag2_ne, ← diagObj_eq_coordTensor (K := F) (by omega : 0 < ν) 2]
      have hpb := price_basics.1 F hν P_F
      rw [hpb.2.2.2.2.2.1 2 (by omega), hPF_s1, one_mul]; norm_num
    have hstar := spectral_star_upper_bound hν X ι o' (fun _ => 2) (fun _ => by omega) c2 hdiag2_ne
    rw [hdiag_val] at hstar
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum_dist : (1 : ℝ) ≤ ∑ i : Fin ν, dist o' (ι i) := by
      have : Real.log 2 ≤ (∑ i : Fin ν, dist o' (ι i)) * Real.log 2 := by
        simpa [Finset.sum_mul] using hstar
      nlinarith
    have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
    have hinv_nn : (0 : ℝ) ≤ 1 / (ν : ℝ) := by positivity
    calc
      (1 : ℝ) / (ν : ℝ) ≤ ((1 : ℝ) / (ν : ℝ)) * ∑ i : Fin ν, dist o' (ι i) := by nlinarith
      _ = ∑ i : Fin ν, (1 / (ν : ℝ)) * dist o' (ι i) := by rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin ν, u i * dist o' (ι i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hu_lb i) dist_nonneg
  exact ⟨hSu_ne, hSu_lb, le_csInf hSu_ne hSu_lb⟩

private lemma sInf_scale_mul {S : Set ℝ} {c : ℝ} (hc : 0 < c)
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    sInf ((c * ·) '' S) = c * sInf S := by
  have hbdd' : BddBelow ((c * ·) '' S) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨c * m, by rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hm hy) (le_of_lt hc)⟩
  apply le_antisymm
  · rw [← div_le_iff₀' hc]
    exact le_csInf hne fun y hy => (div_le_iff₀' hc).mpr (csInf_le hbdd' ⟨y, hy, rfl⟩)
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd hy) (le_of_lt hc)

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      calc
        ∑ j ∈ s, (f i - f j) ^ 2
          = ∑ j ∈ s, (f i ^ 2 - 2 * f i * f j + f j ^ 2) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ _j ∈ s, f i ^ 2) - (∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, f j ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul]
      have : (∑ i ∈ s, 2 * f i) = 2 * ∑ i ∈ s, f i := by rw [← Finset.mul_sum]
      rw [this]; ring
    rw [h2]; ring
  linarith

private lemma foldr_add_toQ_eval {K : Type} [Field K] {k : ℕ} (hk : 1 < k)
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K k) (MME.TensorQ.tensorStrassen K k hk))
    {α : Type} (l : List α) (F : α → MME.TensorObj K k) :
    φ (MME.TensorQ.toQ ((l.map F).foldr MME.TensorObj.add MME.TensorObj.zeroObj)) =
      ∑ i : Fin l.length, φ (MME.TensorQ.toQ (F (l.get i))) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact map_zero φ.toRingHom
  | cons a rest ih =>
    rw [List.map_cons, List.foldr_cons]
    have hadd : MME.TensorQ.toQ (MME.TensorObj.add (F a) ((rest.map F).foldr MME.TensorObj.add MME.TensorObj.zeroObj)) =
        MME.TensorQ.toQ (F a) + MME.TensorQ.toQ ((rest.map F).foldr MME.TensorObj.add MME.TensorObj.zeroObj) := rfl
    have hφ_add : ∀ x y, φ (x + y) = φ x + φ y := fun x y => map_add φ.toRingHom x y
    rw [hadd, hφ_add, ih]
    symm
    change (∑ i : Fin (rest.length + 1), φ (MME.TensorQ.toQ (F ((a :: rest).get i)))) = _
    rw [Fin.sum_univ_succ]
    rfl

private lemma foldr_add_iso_congr {K : Type} [Field K] {k : ℕ} {α : Type}
    (l : List α) (F G : α → MME.TensorObj K k)
    (hFG : ∀ a ∈ l, MME.TensorObj.Isomorphic (F a) (G a)) :
    MME.TensorObj.Isomorphic
      ((l.map F).foldr MME.TensorObj.add MME.TensorObj.zeroObj)
      ((l.map G).foldr MME.TensorObj.add MME.TensorObj.zeroObj) := by
  induction l with
  | nil => exact MME.TensorObj.Isomorphic.refl _
  | cons a rest ih =>
    exact MME.TensorQ.add_respects_iso (hFG a (List.mem_cons_self ..))
      (ih fun b hb => hFG b (List.mem_cons_of_mem a hb))

private lemma planting_Mbd_log_bound (ν b : ℕ) (hν : 1 < ν) (hb_big : (80 * ν ^ 2) ^ 2 + 1 ≤ b) :
    (ν : ℝ) * Real.log ((Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2) + 1 : ℕ) : ℝ) /
      (b : ℝ) ≤ Real.log 2 / (2 * (ν : ℝ)) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hb_ge1 : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_ge1_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge1
  have hlc_ge : (3 : ℝ) / 2 ≤ lambdaConst := by
    unfold lambdaConst
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hrt3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) hrt3_pos]
    linarith
  have hlog2_lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2_gt_half : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hM_le : ((Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2) + 1 : ℕ) : ℝ) ≤
      16 * (b : ℝ) ^ 2 := by
    have hfrac : (b : ℝ) * (4 * Real.log 2) / lambdaConst ≤ 8 / 3 * (b : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hnn : 0 ≤ (b : ℝ) * (4 * Real.log 2) / lambdaConst := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hinner : 2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2 ≤ 15 * (b : ℝ) ^ 2 := by
      nlinarith
    have hceil_le : (Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2) : ℝ) ≤
        15 * (b : ℝ) ^ 2 := by
      have hnat : Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2) ≤ 15 * b ^ 2 :=
        Nat.ceil_le.mpr (by exact_mod_cast hinner)
      exact_mod_cast hnat
    push_cast
    nlinarith
  have hlog_le : Real.log ((Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2) + 1 : ℕ) : ℝ) ≤
      20 * Real.sqrt (b : ℝ) := by
    have h1 : Real.log ((Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2) + 1 : ℕ) : ℝ) ≤
        Real.log (16 * (b : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hM_le
    have h2 : Real.log (16 * (b : ℝ) ^ 2) = Real.log 16 + 2 * Real.log (b : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    have hlog16 : Real.log 16 ≤ 16 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16); linarith
    have hlogb : Real.log (b : ℝ) ≤ 2 * Real.sqrt (b : ℝ) := by
      have hsb_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb_pos
      have hsq : Real.log (b : ℝ) = 2 * Real.log (Real.sqrt (b : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt (le_of_lt hb_pos)]
        rw [Real.log_pow]; push_cast; rfl
      have hsub := Real.log_le_sub_one_of_pos hsb_pos
      linarith
    have hsb_ge1 : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb_ge1_r
    linarith
  have hsb_ge : 80 * (ν : ℝ) ^ 2 ≤ Real.sqrt (b : ℝ) := by
    have hbig : (80 * (ν : ℝ) ^ 2) ^ 2 ≤ (b : ℝ) := by
      have : (80 * ν ^ 2) ^ 2 ≤ b := by omega
      exact_mod_cast this
    rw [Real.le_sqrt (by positivity) (le_of_lt hb_pos)]
    exact hbig
  have hsb_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb_pos
  have hdiv_le : (ν : ℝ) * (20 * Real.sqrt (b : ℝ)) / (b : ℝ) ≤ 1 / (4 * (ν : ℝ)) := by
    have hb_sq : (b : ℝ) = Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) :=
      (Real.mul_self_sqrt (le_of_lt hb_pos)).symm
    rw [div_le_div_iff₀ hb_pos (by positivity)]
    nlinarith
  have hstep1 : (ν : ℝ) *
      Real.log ((Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2) + 1 : ℕ) : ℝ) / (b : ℝ) ≤
      (ν : ℝ) * (20 * Real.sqrt (b : ℝ)) / (b : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (le_of_lt hν_pos)) (le_of_lt hb_pos)
  have hstep2 : (1 : ℝ) / (4 * (ν : ℝ)) ≤ Real.log 2 / (2 * (ν : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private lemma planting_single_comparison
    (p : ℕ) [Fact (Nat.Prime p)]
    (hEmbed :
      ∀ (d : ℕ) (hd : 1 < d) (P : Price (AlgebraicClosure (ZMod p)) d hd),
        ∃ (X : SpectralSpace (AlgebraicClosure (ZMod p)))
          (instS : SquaredMidpointSpace X.carrier),
          @SquaredMidpointSpace.seg X.carrier _ instS = X.seg ∧
          ∃ ι : Fin d → X.carrier,
            ∀ T : MME.TensorObj (AlgebraicClosure (ZMod p)) d, T.t ≠ 0 →
              (X.price hd ι).eval T = P.eval T)
    (ν : ℕ) (hν : 1 < ν) (b : ℕ) (hb_big : (80 * ν ^ 2) ^ 2 + 1 ≤ b)
    (hL1_at_b :
      ∀ (X : SpectralSpace (AlgebraicClosure (ZMod p)))
        [SquaredMidpointSpace X.carrier],
        SquaredMidpointSpace.seg = X.seg →
        ∀ (x : Fin ν → X.carrier), (∀ i j : Fin ν, dist (x i) (x j) ≤ 1) →
        ∀ (u' : Fin ν → ℝ), (∀ i : Fin ν, 2 * Real.log 2 / (ν : ℝ) ≤ u' i ∧ u' i ≤ 4 * Real.log 2) →
        ∀ (zF : Fin ν → AlgebraicClosure (ZMod p)), Function.Injective zF →
          let M_bd : ℕ := Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
          let H_set : Finset (Fin ν → Fin (M_bd + 1)) :=
            Finset.univ.filter (fun h =>
              (cauchyTensorObj (AlgebraicClosure (ZMod p)) zF (fun i => (h i).1)).t ≠ 0 ∧
              ∀ i : Fin ν, normWidth b (h i).1 ≤ u' i)
          let A_N : MME.TensorObj (AlgebraicClosure (ZMod p)) ν :=
            (H_set.toList.map (fun h =>
              cauchyTensorObj (AlgebraicClosure (ZMod p)) zF (fun i => (h i).1))).foldr
              MME.TensorObj.add MME.TensorObj.zeroObj
          H_set.Nonempty ∧ A_N.t ≠ 0 ∧
          |(X.price hν x).eval A_N / (b : ℝ) -
            sInf { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin ν, u' i * dist o' (x i) }| ≤
            Real.log 2 / (2 * (ν : ℝ)))
    (k₁ : Type) [Field k₁] [Fintype k₁] [Algebra (ZMod p) k₁]
    (z : Fin ν → k₁) (hz : Function.Injective z)
    (τ : Fin ν → Fin (b + 1)) (u : Fin ν → ℝ)
    (hu_rng : ∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2)
    (hu_ch : ∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ))
    (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → k₁) :
    let M_bd : ℕ := Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
    let M_κ : Fin ν → ℕ := fun κ =>
      Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
    let H_set_k₁ : Finset (Fin ν → Fin (M_bd + 1)) :=
      Finset.univ.filter (fun h =>
        (cauchyTensorObj k₁ z (fun i => (h i).1)).t ≠ 0 ∧ ∀ i : Fin ν, (h i).1 ≤ M_κ i)
    let J_τ : MME.TensorObj k₁ ν := coordTensor k₁ (fun κ => Nat.choose b (τ κ).1) c_J
    let S_τ2 : MME.TensorObj k₁ ν :=
      (H_set_k₁.toList.map (fun h =>
        MME.TensorObj.kron (cauchyTensorObj k₁ z (fun i => (h i).1))
          (cauchyTensorObj k₁ z (fun i => (h i).1)))).foldr
        MME.TensorObj.add MME.TensorObj.zeroObj
    ∃ C : ℕ, 1 ≤ C ∧ ∀ d : ℕ, 1 ≤ d →
      MME.TensorObj.Restrict (kronPow J_τ d)
        (MME.TensorObj.kron (MME.TensorObj.diagObj k₁ ν C) (kronPow S_τ2 d)) := by
  intro M_bd M_κ H_set_k₁ J_τ S_τ2
  have hb : 1 ≤ b := by omega
  let S_τ : MME.TensorObj k₁ ν :=
    (H_set_k₁.toList.map (fun h =>
      cauchyTensorObj k₁ z (fun i => (h i).1))).foldr
      MME.TensorObj.add MME.TensorObj.zeroObj
  let F := AlgebraicClosure (ZMod p)
  have : Module.Finite (ZMod p) k₁ :=
    Module.finite_def.mpr ⟨Finset.univ, Submodule.eq_top_iff'.mpr fun x =>
      Submodule.subset_span (Finset.mem_univ x)⟩
  have : Algebra.IsAlgebraic (ZMod p) k₁ := Algebra.IsAlgebraic.of_finite (ZMod p) k₁
  let σ : k₁ →+* F := (IsAlgClosed.lift (R := ZMod p) (S := k₁) (M := F)).toRingHom
  have hzF : Function.Injective (σ ∘ z) := σ.injective.comp hz
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u' : Fin ν → ℝ := fun κ => 2 * Real.log 2 * u κ
  have hu'_rng : ∀ κ, 2 * Real.log 2 / (ν : ℝ) ≤ u' κ ∧ u' κ ≤ 4 * Real.log 2 := by
    intro κ
    obtain ⟨h1, h2⟩ := hu_rng κ
    dsimp only [u']
    constructor
    · rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · exact mul_le_mul_of_nonneg_left h2 (by positivity) |>.trans_eq (by ring)
  have hH_eq :
      H_set_k₁ = Finset.univ.filter (fun h : Fin ν → Fin (M_bd + 1) =>
        (cauchyTensorObj F (σ ∘ z) (fun i => (h i).1)).t ≠ 0 ∧
        ∀ i : Fin ν, normWidth b (h i).1 ≤ u' i) := by
    ext h
    simp only [H_set_k₁, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cauchyTensorObj_t_ne_zero_iff_map σ z (fun i => (h i).1)]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    have hu'i_nn : 0 ≤ u' i := le_trans (by positivity) (hu'_rng i).1
    exact (normWidth_le_iff_floor b (by omega) (h i).1 (u' i) hu'i_nn).symm
  -- Trivial case: `J_τ.t = 0`
  by_cases hJ0 : J_τ.t = 0
  · refine ⟨1, le_refl 1, fun d hd => ?_⟩
    have hJd0 : (kronPow J_τ d).t = 0 := by
      cases d with
      | zero => omega
      | succ d' =>
        show MME.interchange (kronPow J_τ d').t J_τ.t = 0
        rw [hJ0, map_zero]
    refine ⟨fun _ => 0, ?_⟩
    have hmap0 : PiTensorProduct.map (fun i : Fin ν =>
        (0 : (MME.TensorObj.kron (MME.TensorObj.diagObj k₁ ν 1) (kronPow S_τ2 d)).V i →ₗ[k₁]
          (kronPow J_τ d).V i)) = 0 := by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
      exact MultilinearMap.map_coord_zero (tprod k₁) ⟨0, by omega⟩ rfl
    rw [hmap0, LinearMap.zero_apply, hJd0]
  -- Nonzero case: build common `coordTensor` representation for `S_τ` and `A_N`
  let hsList := H_set_k₁.toList
  let βS : Fin ν → Type := fun κ => Σ q : Fin hsList.length, StrictPart ((hsList.get q) κ).1
  let cS_k₁ : (∀ κ, βS κ) → k₁ :=
    foldrCoeff (by omega) hsList (fun h κ => StrictPart (h κ).1)
      (fun h I => pfaffianList (cauchyPairEntry z) (cauchyVerts I))
  let cS_F : (∀ κ, βS κ) → F :=
    foldrCoeff (by omega) hsList (fun h κ => StrictPart (h κ).1)
      (fun h I => pfaffianList (cauchyPairEntry (σ ∘ z)) (cauchyVerts I))
  have hcS_map : σ ∘ cS_k₁ = cS_F := by
    funext idx
    dsimp only [Function.comp_apply, cS_k₁, cS_F, foldrCoeff]
    split_ifs with h
    · rw [local_conc_step1.2.2.1 σ (cauchyPairEntry z)]
      congr 1; funext a b; exact cauchyPairEntry_map_ringHom σ z a b
    · exact map_zero σ
  have hS_iso_k₁ : MME.TensorObj.Isomorphic S_τ (flatObj k₁ βS cS_k₁) := by
    have hmap_eq : (hsList.map fun h => cauchyTensorObj k₁ z (fun i => (h i).1)) =
        (hsList.map fun h => flatObj k₁ (fun κ => StrictPart (h κ).1)
          (fun I => pfaffianList (cauchyPairEntry z) (cauchyVerts I))) :=
      List.map_congr_left fun h _ => cauchyTensorObj_eq_flatObj z (fun i => (h i).1)
    show MME.TensorObj.Isomorphic ((hsList.map fun h => cauchyTensorObj k₁ z (fun i => (h i).1)).foldr
      MME.TensorObj.add MME.TensorObj.zeroObj) _
    rw [hmap_eq]
    exact foldr_add_iso_flat (by omega) hsList _ _
  let A_N : MME.TensorObj F ν :=
    ((Finset.univ.filter (fun h : Fin ν → Fin (M_bd + 1) =>
      (cauchyTensorObj F (σ ∘ z) (fun i => (h i).1)).t ≠ 0 ∧
      ∀ i : Fin ν, normWidth b (h i).1 ≤ u' i)).toList.map
      (fun h => cauchyTensorObj F (σ ∘ z) (fun i => (h i).1))).foldr
      MME.TensorObj.add MME.TensorObj.zeroObj
  have hA_iso_F : MME.TensorObj.Isomorphic A_N (flatObj F βS cS_F) := by
    dsimp only [A_N]
    rw [← hH_eq]
    have hmap_eq : (hsList.map fun h => cauchyTensorObj F (σ ∘ z) (fun i => (h i).1)) =
        (hsList.map fun h => flatObj F (fun κ => StrictPart (h κ).1)
          (fun I => pfaffianList (cauchyPairEntry (σ ∘ z)) (cauchyVerts I))) :=
      List.map_congr_left fun h _ => cauchyTensorObj_eq_flatObj (σ ∘ z) (fun i => (h i).1)
    rw [hmap_eq]
    exact foldr_add_iso_flat (by omega) hsList _ _
  let nS : Fin ν → ℕ := fun κ => Fintype.card (βS κ)
  let eS : ∀ κ, βS κ ≃ Fin (nS κ) := fun κ => Fintype.equivFin (βS κ)
  let cS_coord_k₁ : (∀ κ, Fin (nS κ)) → k₁ := fun idx => cS_k₁ (fun κ => (eS κ).symm (idx κ))
  have hS_coord_k₁ : MME.TensorObj.Isomorphic S_τ (coordTensor k₁ nS cS_coord_k₁) := by
    rw [coordTensor_eq_flatObj]
    exact hS_iso_k₁.trans (flatObj_equiv_iso eS cS_k₁)
  have hA_coord_F : MME.TensorObj.Isomorphic A_N (coordTensor F nS (σ ∘ cS_coord_k₁)) := by
    rw [coordTensor_eq_flatObj]
    have h1 := flatObj_equiv_iso eS cS_F
    have h2 : (fun idx : ∀ κ, Fin (nS κ) => cS_F (fun κ => (eS κ).symm (idx κ))) = σ ∘ cS_coord_k₁ := by
      funext idx; simp [← hcS_map, cS_coord_k₁]
    rw [h2] at h1
    exact hA_iso_F.trans h1
  -- Show `S_τ.t ≠ 0` from `hL1_at_b` at any spectrum point
  have hS_ne : S_τ.t ≠ 0 := by
    obtain ⟨φ0⟩ := MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen F ν hν)
    let P0 : Price F ν hν := some ⟨1, one_pos, φ0⟩
    obtain ⟨X, instS, hseg, ι, hι⟩ := hEmbed ν hν P0
    have hdist1 : ∀ i j : Fin ν, dist (ι i) (ι j) ≤ 1 := by
      intro i j
      rw [← X.price_edge hν ι i j]
      have hd : (X.price hν ι).dist i j = P0.dist i j := by
        unfold Price.dist; rw [hι _ (edgeObj_t_ne_zero (K := F) ν i j 2 (by omega))]
      rw [hd]
      exact (price_basics.2.2.1 F hν P0).2.2.2.2.1 i j
    have hA_ne : A_N.t ≠ 0 := (@hL1_at_b X instS hseg ι hdist1 u' hu'_rng (σ ∘ z) hzF).2.1
    intro hS0
    apply hA_ne
    have hcoord0 : (coordTensor k₁ nS cS_coord_k₁).t = 0 := by
      obtain ⟨f, hf⟩ := hS_coord_k₁.2; rw [← hf, hS0, map_zero]
    have hc0 : ∀ idx, cS_coord_k₁ idx = 0 := by
      intro idx; by_contra hne
      exact (coordTensor_t_ne_zero_iff nS cS_coord_k₁).mpr ⟨idx, hne⟩ hcoord0
    have hcoordF0 : (coordTensor F nS (σ ∘ cS_coord_k₁)).t = 0 := by
      by_contra hne
      obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff nS (σ ∘ cS_coord_k₁)).mp hne
      exact hidx (by simp [hc0 idx])
    obtain ⟨f, hf⟩ := hA_coord_F.1; rw [← hf, hcoordF0, map_zero]
  -- Cauchy-Schwarz link: `(φ S_τ)^2 ≤ ((M_bd + 1)^ν) * φ S_τ2` for every spectrum point `φ`
  have hCS_spec : ∀ φ : MME.AsymptoticSpectrumPoint (MME.TensorQ k₁ ν)
      (MME.TensorQ.tensorStrassen k₁ ν hν),
      (φ (MME.TensorQ.toQ S_τ)) ^ 2 ≤ ((M_bd + 1 : ℝ) ^ ν) * φ (MME.TensorQ.toQ S_τ2) := by
    intro φ
    have hS1 : φ (MME.TensorQ.toQ S_τ) =
        ∑ i : Fin hsList.length,
          φ (MME.TensorQ.toQ (cauchyTensorObj k₁ z (fun κ => (hsList.get i κ).1))) :=
      foldr_add_toQ_eval hν φ hsList (fun h => cauchyTensorObj k₁ z (fun κ => (h κ).1))
    have hS2 : φ (MME.TensorQ.toQ S_τ2) =
        ∑ i : Fin hsList.length,
          (φ (MME.TensorQ.toQ (cauchyTensorObj k₁ z (fun κ => (hsList.get i κ).1)))) ^ 2 := by
      rw [foldr_add_toQ_eval hν φ hsList (fun h =>
        MME.TensorObj.kron (cauchyTensorObj k₁ z (fun κ => (h κ).1))
          (cauchyTensorObj k₁ z (fun κ => (h κ).1)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : MME.TensorQ.toQ (MME.TensorObj.kron
          (cauchyTensorObj k₁ z (fun κ => (hsList.get i κ).1))
          (cauchyTensorObj k₁ z (fun κ => (hsList.get i κ).1))) =
        MME.TensorQ.toQ (cauchyTensorObj k₁ z (fun κ => (hsList.get i κ).1)) *
        MME.TensorQ.toQ (cauchyTensorObj k₁ z (fun κ => (hsList.get i κ).1)) := rfl
      have hφ_mul : ∀ x y, φ (x * y) = φ x * φ y := fun x y => map_mul φ.toRingHom x y
      rw [hmul, hφ_mul, sq]
    have hcs := sq_sum_le_card_mul_sum_sq' Finset.univ
      (fun i : Fin hsList.length => φ (MME.TensorQ.toQ (cauchyTensorObj k₁ z (fun κ => (hsList.get i κ).1))))
    rw [Finset.card_univ, Fintype.card_fin, ← hS1, ← hS2] at hcs
    have hlen_le : (hsList.length : ℝ) ≤ (M_bd + 1 : ℝ) ^ ν := by
      have hnat : hsList.length ≤ (M_bd + 1) ^ ν := by
        have h1 : hsList.length = H_set_k₁.card := Finset.length_toList H_set_k₁
        have h2 : H_set_k₁.card ≤ Fintype.card (Fin ν → Fin (M_bd + 1)) :=
          Finset.card_le_univ H_set_k₁
        simpa [Fintype.card_pi, Fintype.card_fin] using h1.trans_le h2
      exact_mod_cast hnat
    have hS2_nn : 0 ≤ φ (MME.TensorQ.toQ S_τ2) := by
      rw [hS2]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_right hlen_le hS2_nn)
  have hS2_ne : S_τ2.t ≠ 0 := by
    obtain ⟨φ0⟩ := MME.mme_spectrum_nonempty (MME.TensorQ.tensorStrassen k₁ ν hν)
    have hφS_pos : 0 < φ0 (MME.TensorQ.toQ S_τ) := by
      rcases (MME.TensorQ.tensorStrassen k₁ ν hν).lower_archimedean (MME.TensorQ.toQ S_τ) with h0 | h1
      · exact (toQ_ne_zero_of_t_ne_zero hS_ne h0).elim
      · have hle : (1 : ℝ) ≤ φ0 (MME.TensorQ.toQ S_τ) := by
          have := φ0.monotone' h1
          rwa [map_one φ0.toRingHom] at this
        linarith
    have hcs0 := hCS_spec φ0
    intro h0
    have hQ0 : MME.TensorQ.toQ S_τ2 = 0 := by
      have hzero_iso : MME.TensorObj.Isomorphic S_τ2 MME.TensorObj.zeroObj := by
        refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩
        · show PiTensorProduct.map (fun _ => (0 : _ →ₗ[k₁] _)) (0 : _) = S_τ2.t
          rw [h0]; exact LinearMap.map_zero _
        · show PiTensorProduct.map (fun _ => (0 : _ →ₗ[k₁] _)) S_τ2.t = (0 : _)
          rw [h0]; exact LinearMap.map_zero _
      exact Quotient.sound hzero_iso
    have hφ0_zero : φ0 0 = 0 := map_zero φ0.toRingHom
    rw [hQ0, hφ0_zero, mul_zero] at hcs0
    nlinarith
  -- Prove `φ (toQ J_τ) < φ (toQ S_τ2)` for every spectrum point `φ`
  have hlt : ∀ φ : MME.AsymptoticSpectrumPoint (MME.TensorQ k₁ ν)
      (MME.TensorQ.tensorStrassen k₁ ν hν),
      φ (MME.TensorQ.toQ J_τ) < φ (MME.TensorQ.toQ S_τ2) := by
    intro φ
    let P : Price k₁ ν hν := some ⟨1, one_pos, φ⟩
    obtain ⟨P_F, hPF_s1, hPF_eval⟩ := price_basics.2.2.2.2.1 k₁ F σ hν P
    obtain ⟨X, instS, hseg, ι, hι⟩ := hEmbed ν hν P_F
    have hdist1 : ∀ i j : Fin ν, dist (ι i) (ι j) ≤ 1 := by
      intro i j
      rw [← X.price_edge hν ι i j]
      have hd : (X.price hν ι).dist i j = P_F.dist i j := by
        unfold Price.dist; rw [hι _ (edgeObj_t_ne_zero (K := F) ν i j 2 (by omega))]
      rw [hd]
      exact (price_basics.2.2.1 F hν P_F).2.2.2.2.1 i j |>.trans (le_of_eq hPF_s1)
    have hL1 := @hL1_at_b X instS hseg ι hdist1 u' hu'_rng (σ ∘ z) hzF
    let S_u : Set ℝ := { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin ν, u i * dist o' (ι i) }
    let S_u' : Set ℝ := { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin ν, u' i * dist o' (ι i) }
    obtain ⟨hSu_ne, hSu_lb, hMu_ge⟩ :=
      planting_Mu_lower_bound hν P_F hPF_s1 X ι hι u (fun κ => (hu_rng κ).1)
    have hSu'_eq : sInf S_u' = (2 * Real.log 2) * sInf S_u := by
      have hset : S_u' = ((2 * Real.log 2) * ·) '' S_u := by
        ext r; constructor
        · rintro ⟨o', rfl⟩
          refine ⟨∑ i, u i * dist o' (ι i), ⟨o', rfl⟩, ?_⟩
          dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [u']; ring
        · rintro ⟨_, ⟨o', rfl⟩, rfl⟩
          refine ⟨o', ?_⟩
          dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [u']; ring
      rw [hset]
      exact sInf_scale_mul (by positivity) hSu_ne ⟨1 / (ν : ℝ), hSu_lb⟩
    -- Upper bound `P.eval J_τ ≤ b * Real.log 2 * sInf S_u`
    let J_F : MME.TensorObj F ν := coordTensor F (fun κ => Nat.choose b (τ κ).1) (σ ∘ c_J)
    have hJF_ne : J_F.t ≠ 0 := by
      obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff _ c_J).mp hJ0
      exact (coordTensor_t_ne_zero_iff _ (σ ∘ c_J)).mpr
        ⟨idx, fun h0 => hidx (σ.injective (h0.trans (map_zero σ).symm))⟩
    have hJ_upper : P.eval J_τ ≤ (b : ℝ) * Real.log 2 * sInf S_u := by
      rw [← hPF_eval (fun κ => Nat.choose b (τ κ).1) c_J hJ0, ← hι J_F hJF_ne]
      rw [← div_le_iff₀' (by positivity : 0 < (b : ℝ) * Real.log 2)]
      refine le_csInf hSu_ne fun r hr => ?_
      rw [div_le_iff₀' (by positivity)]
      rcases hr with ⟨o', rfl⟩
      have hpos_ch : ∀ κ : Fin ν, 0 < Nat.choose b (τ κ).1 :=
        fun κ => Nat.choose_pos (Nat.lt_succ_iff.mp (τ κ).2)
      refine (spectral_star_upper_bound hν X ι o' (fun κ => Nat.choose b (τ κ).1) hpos_ch
        (σ ∘ c_J) hJF_ne).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun κ _ => ?_
      have hlog_ch : Real.log (Nat.choose b (τ κ).1 : ℝ) ≤ (b : ℝ) * u κ * Real.log 2 := by
        calc
          Real.log (Nat.choose b (τ κ).1 : ℝ) ≤ Real.log ((2 : ℝ) ^ ((b : ℝ) * u κ)) :=
            Real.log_le_log (Nat.cast_pos.mpr (hpos_ch κ)) (hu_ch κ)
          _ = (b : ℝ) * u κ * Real.log 2 := Real.log_rpow (by norm_num) _
      calc
        dist o' (ι κ) * Real.log (Nat.choose b (τ κ).1 : ℝ)
          ≤ dist o' (ι κ) * ((b : ℝ) * u κ * Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog_ch dist_nonneg
        _ = (b : ℝ) * Real.log 2 * (u κ * dist o' (ι κ)) := by ring
    -- Equalities `P.eval S_τ = (X.price hν ι).eval A_N`
    have hS_eval : P.eval S_τ = (X.price hν ι).eval A_N := by
      have hcoord_k₁_ne : (coordTensor k₁ nS cS_coord_k₁).t ≠ 0 := by
        intro h0; obtain ⟨f, hf⟩ := hS_coord_k₁.1; exact hS_ne (by rw [← hf, h0, map_zero])
      have hcoord_F_ne : (coordTensor F nS (σ ∘ cS_coord_k₁)).t ≠ 0 := by
        obtain ⟨idx, hidx⟩ := (coordTensor_t_ne_zero_iff nS cS_coord_k₁).mp hcoord_k₁_ne
        exact (coordTensor_t_ne_zero_iff nS (σ ∘ cS_coord_k₁)).mpr
          ⟨idx, fun h0 => hidx (σ.injective (h0.trans (map_zero σ).symm))⟩
      have hA_ne : A_N.t ≠ 0 := hL1.2.1
      have hpb_k₁ := price_basics.1 k₁ hν P
      have hpb_F := price_basics.1 F hν P_F
      have h1 : P.eval S_τ = P.eval (coordTensor k₁ nS cS_coord_k₁) :=
        le_antisymm (hpb_k₁.2.2.1 _ _ hS_coord_k₁.1 hS_ne)
          (hpb_k₁.2.2.1 _ _ hS_coord_k₁.2 hcoord_k₁_ne)
      have h2 := hPF_eval nS cS_coord_k₁ hcoord_k₁_ne
      have h3 : P_F.eval A_N = P_F.eval (coordTensor F nS (σ ∘ cS_coord_k₁)) :=
        le_antisymm (hpb_F.2.2.1 _ _ hA_coord_F.1 hA_ne)
          (hpb_F.2.2.1 _ _ hA_coord_F.2 hcoord_F_ne)
      rw [h1, ← h2, ← h3, hι A_N hA_ne]
    -- Positivity of `φ` on `J_τ`, `S_τ`, `S_τ2`
    have hφJ_pos : 0 < φ (MME.TensorQ.toQ J_τ) := by
      rcases (MME.TensorQ.tensorStrassen k₁ ν hν).lower_archimedean (MME.TensorQ.toQ J_τ) with h0 | h1
      · exact (toQ_ne_zero_of_t_ne_zero hJ0 h0).elim
      · have hle : (1 : ℝ) ≤ φ (MME.TensorQ.toQ J_τ) := by
          have := φ.monotone' h1
          rwa [map_one φ.toRingHom] at this
        linarith
    have hφS_pos : 0 < φ (MME.TensorQ.toQ S_τ) := by
      rcases (MME.TensorQ.tensorStrassen k₁ ν hν).lower_archimedean (MME.TensorQ.toQ S_τ) with h0 | h1
      · exact (toQ_ne_zero_of_t_ne_zero hS_ne h0).elim
      · have hle : (1 : ℝ) ≤ φ (MME.TensorQ.toQ S_τ) := by
          have := φ.monotone' h1
          rwa [map_one φ.toRingHom] at this
        linarith
    have hφS2_pos : 0 < φ (MME.TensorQ.toQ S_τ2) := by
      rcases (MME.TensorQ.tensorStrassen k₁ ν hν).lower_archimedean (MME.TensorQ.toQ S_τ2) with h0 | h1
      · exact (toQ_ne_zero_of_t_ne_zero hS2_ne h0).elim
      · have hle : (1 : ℝ) ≤ φ (MME.TensorQ.toQ S_τ2) := by
          have := φ.monotone' h1
          rwa [map_one φ.toRingHom] at this
        linarith
    -- Strict gap via Cauchy-Schwarz on `S_τ2`
    have hA_lb : (2 * Real.log 2) * sInf S_u - Real.log 2 / (2 * (ν : ℝ)) ≤
        Real.log (φ (MME.TensorQ.toQ S_τ)) / (b : ℝ) := by
      have habs := hL1.2.2
      rw [hSu'_eq, ← hS_eval] at habs
      simp only [P, Price.eval, one_mul] at habs
      linarith [(abs_le.mp habs).1]
    have hlog_CS : 2 * Real.log (φ (MME.TensorQ.toQ S_τ)) ≤
        (ν : ℝ) * Real.log ((M_bd + 1 : ℕ) : ℝ) + Real.log (φ (MME.TensorQ.toQ S_τ2)) := by
      have h1 : Real.log ((φ (MME.TensorQ.toQ S_τ)) ^ 2) ≤
          Real.log (((M_bd + 1 : ℝ) ^ ν) * φ (MME.TensorQ.toQ S_τ2)) :=
        Real.log_le_log (sq_pos_of_pos hφS_pos) (hCS_spec φ)
      rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hφS2_pos), Real.log_pow] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hlogM : (ν : ℝ) * Real.log ((M_bd + 1 : ℕ) : ℝ) / (b : ℝ) ≤ Real.log 2 / (2 * (ν : ℝ)) :=
      planting_Mbd_log_bound ν b hν hb_big
    have hS2_lb : (4 * Real.log 2) * sInf S_u - 3 * Real.log 2 / (2 * (ν : ℝ)) ≤
        Real.log (φ (MME.TensorQ.toQ S_τ2)) / (b : ℝ) := by
      have hdiv_cs : 2 * (Real.log (φ (MME.TensorQ.toQ S_τ)) / (b : ℝ)) ≤
          (ν : ℝ) * Real.log ((M_bd + 1 : ℕ) : ℝ) / (b : ℝ) +
          Real.log (φ (MME.TensorQ.toQ S_τ2)) / (b : ℝ) := by
        have := div_le_div_of_nonneg_right hlog_CS (le_of_lt hb_pos)
        linarith [add_div ((ν : ℝ) * Real.log ((M_bd + 1 : ℕ) : ℝ)) (Real.log (φ (MME.TensorQ.toQ S_τ2))) (b : ℝ),
                  mul_div_assoc (2 : ℝ) (Real.log (φ (MME.TensorQ.toQ S_τ))) (b : ℝ),
                  mul_div_assoc (ν : ℝ) (Real.log ((M_bd + 1 : ℕ) : ℝ)) (b : ℝ)]
      have h32 : 3 * Real.log 2 / (2 * (ν : ℝ)) = 3 * (Real.log 2 / (2 * (ν : ℝ))) := by ring
      linarith
    have hJ_ub_div : Real.log (φ (MME.TensorQ.toQ J_τ)) / (b : ℝ) ≤ Real.log 2 * sInf S_u := by
      simp only [P, Price.eval, one_mul] at hJ_upper
      rw [div_le_iff₀ hb_pos]; linarith
    have h3 : Real.log 2 / (ν : ℝ) ≤ Real.log 2 * sInf S_u := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hMu_ge (le_of_lt hlog2_pos)
    have hgap : 3 * Real.log 2 / (2 * (ν : ℝ)) < 3 * (Real.log 2 * sInf S_u) := by
      have h4 : 3 * Real.log 2 / (2 * (ν : ℝ)) < 3 * (Real.log 2 / (ν : ℝ)) := by
        rw [div_lt_iff₀ (by positivity)]
        have : 3 * (Real.log 2 / (ν : ℝ)) * (2 * (ν : ℝ)) = 6 * Real.log 2 := by
          field_simp; ring
        linarith
      linarith
    have hdiv_lt : Real.log (φ (MME.TensorQ.toQ J_τ)) / (b : ℝ) <
        Real.log (φ (MME.TensorQ.toQ S_τ2)) / (b : ℝ) := by linarith
    have hlog_lt := (div_lt_div_iff_of_pos_right hb_pos).mp hdiv_lt
    exact (Real.log_lt_log_iff hφJ_pos hφS2_pos).mp hlog_lt
  obtain ⟨C, hC_pos, hC_le⟩ := strict_comparison (MME.TensorQ.tensorStrassen k₁ ν hν)
    (MME.TensorQ.toQ J_τ) (MME.TensorQ.toQ S_τ2)
    (toQ_ne_zero_of_t_ne_zero hJ0) (toQ_ne_zero_of_t_ne_zero hS2_ne) hlt
  refine ⟨C, hC_pos, fun d hd => ?_⟩
  have hle := hC_le d hd
  rw [← toQ_kronPow J_τ d, ← toQ_kronPow S_τ2 d] at hle
  exact (MME.TensorQ.le_toQ (kronPow J_τ d)
    (MME.TensorObj.kron (MME.TensorObj.diagObj k₁ ν C) (kronPow S_τ2 d))).mp hle

private lemma unpack_planting_restrict {k₁ : Type} [Field k₁] {ν b N_max d : ℕ}
    (hν : 1 < ν) (z : Fin ν → k₁)
    (τ : Fin ν → Fin (b + 1)) (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → k₁)
    (M_bd : ℕ) (M_κ : Fin ν → ℕ) (hM_le : ∀ κ, M_κ κ ≤ M_bd)
    (H_set_k₁ : Finset (Fin ν → Fin (M_bd + 1)))
    (hH_bound : ∀ h ∈ H_set_k₁, ∀ κ : Fin ν, (h κ).1 ≤ M_κ κ)
    (hRest : MME.TensorObj.Restrict
      (kronPow (coordTensor k₁ (fun κ => Nat.choose b (τ κ).1) c_J) d)
      (MME.TensorObj.kron (MME.TensorObj.diagObj k₁ ν N_max)
        (kronPow ((H_set_k₁.toList.map fun h =>
          MME.TensorObj.kron (cauchyTensorObj k₁ z (fun κ => (h κ).1))
            (cauchyTensorObj k₁ z (fun κ => (h κ).1))).foldr
          MME.TensorObj.add MME.TensorObj.zeroObj) d))) :
    ∃ L : ∀ κ : Fin ν, Fin N_max →
        ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
          (∀ r : Fin d, StrictPart (h r κ).1) →
          (∀ r : Fin d, StrictPart (h r κ).1) →
          (Fin d → Fin (Nat.choose b (τ κ).1)) → k₁,
      ∀ idx : ∀ κ : Fin ν, Fin d → Fin (Nat.choose b (τ κ).1),
        (∏ r : Fin d, c_J (fun κ => idx κ r)) =
          ∑ s : Fin N_max,
            ∑ h : Fin d → ∀ κ : Fin ν, Fin (M_κ κ + 1),
              ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                  (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                  (∏ r : Fin d,
                    pfaffianList (cauchyPairEntry z)
                      (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                    pfaffianList (cauchyPairEntry z)
                      (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r))) := by
  let hsList := H_set_k₁.toList
  let βS : Fin ν → Type := fun κ =>
    Σ q : Fin hsList.length, StrictPart ((hsList.get q) κ).1 × StrictPart ((hsList.get q) κ).1
  let cS : (∀ κ, βS κ) → k₁ :=
    foldrCoeff (by omega) hsList
      (fun h κ => StrictPart (h κ).1 × StrictPart (h κ).1)
      (fun h I =>
        pfaffianList (cauchyPairEntry z) (cauchyVerts (fun κ => (I κ).1)) *
        pfaffianList (cauchyPairEntry z) (cauchyVerts (fun κ => (I κ).2)))
  have hS_iso : MME.TensorObj.Isomorphic
      ((hsList.map fun h =>
          MME.TensorObj.kron (cauchyTensorObj k₁ z (fun κ => (h κ).1))
            (cauchyTensorObj k₁ z (fun κ => (h κ).1))).foldr
        MME.TensorObj.add MME.TensorObj.zeroObj)
      (flatObj k₁ βS cS) := by
    have hstep1 := foldr_add_iso_congr hsList
      (fun h => MME.TensorObj.kron (cauchyTensorObj k₁ z (fun κ => (h κ).1))
        (cauchyTensorObj k₁ z (fun κ => (h κ).1)))
      (fun h => flatObj k₁ (fun κ => StrictPart (h κ).1 × StrictPart (h κ).1)
        (fun I =>
          pfaffianList (cauchyPairEntry z) (cauchyVerts (fun κ => (I κ).1)) *
          pfaffianList (cauchyPairEntry z) (cauchyVerts (fun κ => (I κ).2))))
      (fun h _ => by
        rw [cauchyTensorObj_eq_flatObj z (fun κ => (h κ).1)]
        exact kron_flatObj_iso
          (fun I => pfaffianList (cauchyPairEntry z) (cauchyVerts I))
          (fun I => pfaffianList (cauchyPairEntry z) (cauchyVerts I)))
    exact hstep1.trans (foldr_add_iso_flat (K := k₁) (by omega : 0 < ν) hsList _ _)
  have hSpow_iso : MME.TensorObj.Isomorphic
      (kronPow ((hsList.map fun h =>
          MME.TensorObj.kron (cauchyTensorObj k₁ z (fun κ => (h κ).1))
            (cauchyTensorObj k₁ z (fun κ => (h κ).1))).foldr
        MME.TensorObj.add MME.TensorObj.zeroObj) d)
      (flatObj k₁ (fun κ => Fin d → βS κ) (fun idx => ∏ r : Fin d, cS (fun κ => idx κ r))) := by
    have hpow_compat : ∀ (A B : MME.TensorObj k₁ ν), MME.TensorObj.Isomorphic A B →
        ∀ m : ℕ, MME.TensorObj.Isomorphic (kronPow A m) (kronPow B m) := by
      intro A B hAB m
      induction m with
      | zero => exact MME.TensorObj.Isomorphic.refl _
      | succ m ih => exact kron_iso_compat ih hAB
    exact (hpow_compat _ _ hS_iso d).trans (kronPow_iso_flat cS d)
  have hJpow_iso : MME.TensorObj.Isomorphic
      (kronPow (coordTensor k₁ (fun κ => Nat.choose b (τ κ).1) c_J) d)
      (flatObj k₁ (fun κ => Fin d → Fin (Nat.choose b (τ κ).1))
        (fun idx => ∏ r : Fin d, c_J (fun κ => idx κ r))) := by
    rw [coordTensor_eq_flatObj]
    exact kronPow_iso_flat (K := k₁) c_J d
  have hRest_flat : MME.TensorObj.Restrict
      (flatObj k₁ (fun κ => Fin d → Fin (Nat.choose b (τ κ).1))
        (fun idx => ∏ r : Fin d, c_J (fun κ => idx κ r)))
      (MME.TensorObj.kron (MME.TensorObj.diagObj k₁ ν N_max)
        (flatObj k₁ (fun κ => Fin d → βS κ)
          (fun idx => ∏ r : Fin d, cS (fun κ => idx κ r)))) :=
    hJpow_iso.2.trans (hRest.trans (kron_restrict_compat (MME.TensorObj.Restrict.refl _) hSpow_iso.1))
  obtain ⟨f, hf⟩ := hRest_flat
  let liftH : (∀ κ' : Fin ν, Fin (M_κ κ' + 1)) → (Fin ν → Fin (M_bd + 1)) :=
    fun h κ' => ⟨(h κ').1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp (h κ').2) (hM_le κ'))⟩
  have hnodup : hsList.Nodup := Finset.nodup_toList H_set_k₁
  have hget_inj : Function.Injective hsList.get := List.nodup_iff_injective_get.mp hnodup
  let L : ∀ κ : Fin ν, Fin N_max →
      ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
        (∀ r : Fin d, StrictPart (h r κ).1) →
        (∀ r : Fin d, StrictPart (h r κ).1) →
        (Fin d → Fin (Nat.choose b (τ κ).1)) → k₁ := fun κ s h w0κ w1κ idxκ =>
    if hmem : ∀ r : Fin d, ∃ q : Fin hsList.length, hsList.get q = liftH (h r) then
      let gκ : Fin d → βS κ := fun r =>
        ⟨(hmem r).choose, by
          have heq : (hsList.get (hmem r).choose κ).1 = (h r κ).1 :=
            congrArg Fin.val (congrFun (hmem r).choose_spec κ)
          exact (heq.symm ▸ w0κ r, heq.symm ▸ w1κ r)⟩
      f κ (Pi.single s (1 : k₁) ⊗ₜ[k₁] Pi.single gκ (1 : k₁)) idxκ
    else 0
  refine ⟨L, fun idx => ?_⟩
  have heval := congrArg (PiTensorProduct.lift (coordEval (K := k₁) idx)) hf
  rw [lift_coordEval_flatObj] at heval
  rw [← heval]
  have hLHS :
      PiTensorProduct.lift (coordEval (K := k₁) idx)
        (PiTensorProduct.map f
          (MME.TensorObj.kron (MME.TensorObj.diagObj k₁ ν N_max)
            (flatObj k₁ (fun κ => Fin d → βS κ)
              (fun g => ∏ r : Fin d, cS (fun κ => g κ r)))).t) =
      ∑ s : Fin N_max,
        ∑ g : ∀ κ : Fin ν, Fin d → βS κ,
          (∏ r : Fin d, cS (fun κ => g κ r)) *
            (∏ κ : Fin ν, f κ (Pi.single s (1 : k₁) ⊗ₜ[k₁] Pi.single (g κ) (1 : k₁)) (idx κ)) := by
    let f' : ∀ κ : Fin ν, ((Fin N_max → k₁) ⊗[k₁] ((Fin d → βS κ) → k₁)) →ₗ[k₁]
        ((Fin d → Fin (Nat.choose b (τ κ).1)) → k₁) := f
    let t1 : PiTensorProduct k₁ (fun _ : Fin ν => Fin N_max → k₁) :=
      ∑ s : Fin N_max, tprod k₁ (fun _ => Pi.single s (1 : k₁))
    let t2 : PiTensorProduct k₁ (fun κ : Fin ν => (Fin d → βS κ) → k₁) :=
      ∑ g : ∀ κ : Fin ν, Fin d → βS κ,
        (∏ r : Fin d, cS (fun κ => g κ r)) •
          tprod k₁ (s := fun κ => (Fin d → βS κ) → k₁) (fun κ => Pi.single (g κ) (1 : k₁))
    have ht1 : (MME.TensorObj.diagObj k₁ ν N_max).t = t1 := rfl
    have ht2 : (flatObj k₁ (fun κ => Fin d → βS κ)
        (fun g => ∏ r : Fin d, cS (fun κ => g κ r))).t = t2 := by
      dsimp only [flatObj, t2]
      refine Finset.sum_congr rfl fun g _ => ?_
      congr 2; funext κ; exact pi_single_congr_dec _ _ (g κ) 1
    have hgoal : PiTensorProduct.lift (coordEval (K := k₁) idx)
        (PiTensorProduct.map f' (MME.interchange t1 t2)) =
      ∑ s : Fin N_max,
        ∑ g : ∀ κ : Fin ν, Fin d → βS κ,
          (∏ r : Fin d, cS (fun κ => g κ r)) *
            (∏ κ : Fin ν, f κ (Pi.single s (1 : k₁) ⊗ₜ[k₁] Pi.single (g κ) (1 : k₁)) (idx κ)) := by
      dsimp only [t1, t2]
      rw [map_sum MME.interchange, LinearMap.sum_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_smul, map_smul, map_smul, interchange_tprod', PiTensorProduct.map_tprod,
          PiTensorProduct.lift.tprod]
      rfl
    have hmap : PiTensorProduct.map f
        (MME.TensorObj.kron (MME.TensorObj.diagObj k₁ ν N_max)
          (flatObj k₁ (fun κ => Fin d → βS κ)
            (fun g => ∏ r : Fin d, cS (fun κ => g κ r)))).t =
        PiTensorProduct.map f' (MME.interchange t1 t2) :=
      congrArg (PiTensorProduct.map f') (congrArg₂ (fun a b => MME.interchange a b) ht1 ht2)
    rw [hmap, hgoal]
  rw [hLHS]
  refine Finset.sum_congr rfl fun s _ => ?_
  let toG : (Σ q : Fin d → Fin hsList.length,
      (∀ κ : Fin ν, ∀ r : Fin d, StrictPart ((hsList.get (q r)) κ).1) ×
      (∀ κ : Fin ν, ∀ r : Fin d, StrictPart ((hsList.get (q r)) κ).1)) →
      (∀ κ : Fin ν, Fin d → βS κ) :=
    fun ⟨q, w0, w1⟩ κ r => ⟨q r, (w0 κ r, w1 κ r)⟩
  have htoG_inj : Function.Injective toG := by
    rintro ⟨q₁, w0₁, w1₁⟩ ⟨q₂, w0₂, w1₂⟩ heq
    have hq : q₁ = q₂ := funext fun r =>
      congrArg Sigma.fst (congrFun (congrFun heq ⟨0, by omega⟩) r)
    subst hq
    congr 1; apply Prod.ext
    · funext κ r
      exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj (congrFun (congrFun heq κ) r)).2)
    · funext κ r
      exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (congrFun (congrFun heq κ) r)).2)
  have hg_collapse :
      (∑ g : ∀ κ : Fin ν, Fin d → βS κ,
        (∏ r : Fin d, cS (fun κ => g κ r)) *
          (∏ κ : Fin ν, f κ (Pi.single s (1 : k₁) ⊗ₜ[k₁] Pi.single (g κ) (1 : k₁)) (idx κ))) =
      ∑ q : Fin d → Fin hsList.length,
        ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart ((hsList.get (q r)) κ).1,
          ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart ((hsList.get (q r)) κ).1,
            (∏ κ : Fin ν,
              f κ (Pi.single s (1 : k₁) ⊗ₜ[k₁] Pi.single (fun r => ⟨q r, (w₀ κ r, w₁ κ r)⟩) (1 : k₁)) (idx κ)) *
            (∏ r : Fin d,
              pfaffianList (cauchyPairEntry z)
                (cauchyVerts (m := fun κ => ((hsList.get (q r)) κ).1) (fun κ => w₀ κ r)) *
              pfaffianList (cauchyPairEntry z)
                (cauchyVerts (m := fun κ => ((hsList.get (q r)) κ).1) (fun κ => w₁ κ r))) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image toG))]
    · rw [Finset.sum_image (fun a _ b _ h => htoG_inj h), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun w₁ _ => ?_
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [cS, foldrCoeff, toG, castListFiber]
      rw [dif_pos (fun _ => rfl)]
    · intro g _ hnot
      suffices h0 : ∏ r : Fin d, cS (fun κ => g κ r) = 0 by rw [h0, zero_mul]
      by_contra hne
      have hall : ∀ r : Fin d, ∀ κ : Fin ν, (g κ r).1 = (g ⟨0, by omega⟩ r).1 := by
        intro r
        have hr : cS (fun κ => g κ r) ≠ 0 := fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ r) h0)
        dsimp only [cS, foldrCoeff] at hr
        split_ifs at hr with h
        · exact h
        · exact (hr rfl).elim
      apply hnot
      refine Finset.mem_image.mpr
        ⟨⟨fun r => (g ⟨0, by omega⟩ r).1,
          (fun κ r => (castListFiber (α := fun h => StrictPart (h κ).1 × StrictPart (h κ).1)
              (hall r κ) (g κ r).2).1,
           fun κ r => (castListFiber (α := fun h => StrictPart (h κ).1 × StrictPart (h κ).1)
              (hall r κ) (g κ r).2).2)⟩,
         Finset.mem_univ _, ?_⟩
      funext κ r
      dsimp only [toG, castListFiber]
      exact sigma_cast_eq
        (P := fun q : Fin hsList.length => StrictPart ((hsList.get q) κ).1 × StrictPart ((hsList.get q) κ).1)
        (hall r κ) (g κ r).2
  rw [hg_collapse]
  let qToH : (Fin d → Fin hsList.length) → (Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1)) :=
    fun q r κ' =>
      ⟨((hsList.get (q r)) κ').1, Nat.lt_succ_of_le (hH_bound (hsList.get (q r))
        (Finset.mem_toList.mp (List.get_mem _ _)) κ')⟩
  have hqToH_lift : ∀ q r, liftH (qToH q r) = hsList.get (q r) := fun q r =>
    funext fun κ' => Fin.ext rfl
  have hqToH_inj : Function.Injective qToH := fun q₁ q₂ heq => funext fun r =>
    hget_inj (by rw [← hqToH_lift q₁ r, ← hqToH_lift q₂ r, heq])
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image qToH))]
  · rw [Finset.sum_image (fun a _ b _ h => hqToH_inj h)]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun w₁ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun κ _ => ?_
    have hmem : ∀ r : Fin d, ∃ q' : Fin hsList.length, hsList.get q' = liftH (qToH q r) :=
      fun r => ⟨q r, (hqToH_lift q r).symm⟩
    have hch : ∀ r : Fin d, (hmem r).choose = q r := fun r =>
      hget_inj ((hmem r).choose_spec.trans (hqToH_lift q r))
    dsimp only [L]
    rw [dif_pos hmem]
    have hgeq : (fun r : Fin d =>
        (⟨(hmem r).choose, by
          have heq : (hsList.get (hmem r).choose κ).1 = (qToH q r κ).1 :=
            congrArg Fin.val (congrFun (hmem r).choose_spec κ)
          exact (heq.symm ▸ w₀ κ r, heq.symm ▸ w₁ κ r)⟩ : βS κ)) =
        (fun r : Fin d => ⟨q r, (w₀ κ r, w₁ κ r)⟩) := by
      have hpair : ∀ (q₁ q₂ : Fin hsList.length) (hq : q₁ = q₂)
          (a : StrictPart ((hsList.get q₂) κ).1) (b : StrictPart ((hsList.get q₂) κ).1)
          (heq : ((hsList.get q₁) κ).1 = ((hsList.get q₂) κ).1),
          (⟨q₁, (heq.symm ▸ a, heq.symm ▸ b)⟩ : βS κ) = ⟨q₂, (a, b)⟩ := by
        rintro q₁ q₂ rfl a b _; rfl
      funext r
      exact hpair (hmem r).choose (q r) (hch r) (w₀ κ r) (w₁ κ r) (by rw [hch r])
    rw [hgeq]
  · intro h _ hnot
    refine Finset.sum_eq_zero fun w₀ _ => Finset.sum_eq_zero fun w₁ _ => ?_
    have hno : ¬ ∀ r : Fin d, ∃ q : Fin hsList.length, hsList.get q = liftH (h r) := by
      intro hall
      apply hnot
      refine Finset.mem_image.mpr ⟨fun r => (hall r).choose, Finset.mem_univ _, ?_⟩
      funext r κ'
      have h1 := congrArg Fin.val (congrFun (hall r).choose_spec κ')
      exact Fin.ext h1
    have hprod0 : (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) ?_
      dsimp only [L]
      rw [dif_neg hno]
    rw [hprod0, zero_mul]

private lemma part4b_planting_uniform
    (p : ℕ) [Fact (Nat.Prime p)]
    (hEmbed :
      ∀ (d : ℕ) (hd : 1 < d) (P : Price (AlgebraicClosure (ZMod p)) d hd),
        ∃ (X : SpectralSpace (AlgebraicClosure (ZMod p)))
          (instS : SquaredMidpointSpace X.carrier),
          @SquaredMidpointSpace.seg X.carrier _ instS = X.seg ∧
          ∃ ι : Fin d → X.carrier,
            ∀ T : MME.TensorObj (AlgebraicClosure (ZMod p)) d, T.t ≠ 0 →
              (X.price hd ι).eval T = P.eval T)
    (ν : ℕ) (hν : 1 < ν) (b : ℕ) (hb_big : (80 * ν ^ 2) ^ 2 + 1 ≤ b)
    (hL1_at_b :
      ∀ (X : SpectralSpace (AlgebraicClosure (ZMod p)))
        [SquaredMidpointSpace X.carrier],
        SquaredMidpointSpace.seg = X.seg →
        ∀ (x : Fin ν → X.carrier), (∀ i j : Fin ν, dist (x i) (x j) ≤ 1) →
        ∀ (u' : Fin ν → ℝ), (∀ i : Fin ν, 2 * Real.log 2 / (ν : ℝ) ≤ u' i ∧ u' i ≤ 4 * Real.log 2) →
        ∀ (zF : Fin ν → AlgebraicClosure (ZMod p)), Function.Injective zF →
          let M_bd : ℕ := Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
          let H_set : Finset (Fin ν → Fin (M_bd + 1)) :=
            Finset.univ.filter (fun h =>
              (cauchyTensorObj (AlgebraicClosure (ZMod p)) zF (fun i => (h i).1)).t ≠ 0 ∧
              ∀ i : Fin ν, normWidth b (h i).1 ≤ u' i)
          let A_N : MME.TensorObj (AlgebraicClosure (ZMod p)) ν :=
            (H_set.toList.map (fun h =>
              cauchyTensorObj (AlgebraicClosure (ZMod p)) zF (fun i => (h i).1))).foldr
              MME.TensorObj.add MME.TensorObj.zeroObj
          H_set.Nonempty ∧ A_N.t ≠ 0 ∧
          |(X.price hν x).eval A_N / (b : ℝ) -
            sInf { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin ν, u' i * dist o' (x i) }| ≤
            Real.log 2 / (2 * (ν : ℝ)))
    (k₁ : Type) [Field k₁] [Fintype k₁] [Algebra (ZMod p) k₁]
    (z : Fin ν → k₁) (hz : Function.Injective z) :
    ∃ N_max : ℕ, 1 ≤ N_max ∧
      ∀ (τ : Fin ν → Fin (b + 1)) (u : Fin ν → ℝ),
        (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) →
        (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
        ∀ (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → k₁) (d : ℕ), 1 ≤ d →
          let M_κ : Fin ν → ℕ := fun κ =>
            Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
          ∃ L : ∀ κ : Fin ν, Fin N_max →
              ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
                (∀ r : Fin d, StrictPart (h r κ).1) →
                (∀ r : Fin d, StrictPart (h r κ).1) →
                (Fin d → Fin (Nat.choose b (τ κ).1)) → k₁,
            ∀ idx : ∀ κ : Fin ν, Fin d → Fin (Nat.choose b (τ κ).1),
              (∏ r : Fin d, c_J (fun κ => idx κ r)) =
                ∑ s : Fin N_max,
                  ∑ h : Fin d → ∀ κ : Fin ν, Fin (M_κ κ + 1),
                    ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                      ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                        (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                        (∏ r : Fin d,
                          pfaffianList (cauchyPairEntry z)
                            (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                          pfaffianList (cauchyPairEntry z)
                            (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r))) := by
  let M_bd : ℕ := Nat.ceil (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
  let FinSpec : Type :=
    Σ (τ : Fin ν → Fin (b + 1)),
      (Fin ν → Fin (M_bd + 1)) × ((∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → k₁)
  let ValidSpec : FinSpec → Prop := fun spec =>
    ∃ u : Fin ν → ℝ,
      (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
      (∀ κ : Fin ν, (Nat.choose b (spec.1 κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
      (∀ κ : Fin ν, Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2) =
        (spec.2.1 κ).1)
  let N_of : FinSpec → ℕ := fun spec =>
    if h : ValidSpec spec then
      (planting_single_comparison p hEmbed ν hν b hb_big hL1_at_b k₁ z hz
        spec.1 h.choose h.choose_spec.1 h.choose_spec.2.1 spec.2.2).choose
    else 1
  let N_max : ℕ := Finset.univ.sup N_of + 1
  refine ⟨N_max, by omega, ?_⟩
  intro τ u hu_rng hu_ch c_J d hd M_κ
  have hM_le : ∀ κ : Fin ν, M_κ κ ≤ M_bd := by
    intro κ
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlc_pos : 0 < lambdaConst := by unfold lambdaConst; positivity
    have hle1 : (b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst ≤
        (b : ℝ) * (4 * Real.log 2) / lambdaConst := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hlc_pos)
      have hu2 : 2 * Real.log 2 * u κ ≤ 4 * Real.log 2 := by
        have := (hu_rng κ).2; nlinarith
      exact mul_le_mul_of_nonneg_left hu2 (Nat.cast_nonneg _)
    have hnn1 : 0 ≤ (b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst := by
      have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
      have hu_nn : 0 ≤ u κ := le_trans (by positivity) (hu_rng κ).1
      positivity
    have hsq : 2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2 ≤
        2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2 := by
      nlinarith
    exact Nat.floor_le_of_le (hsq.trans (Nat.le_ceil _))
  let spec : FinSpec := ⟨τ, fun κ => ⟨M_κ κ, Nat.lt_succ_of_le (hM_le κ)⟩, c_J⟩
  have hvalid : ValidSpec spec := ⟨u, hu_rng, hu_ch, fun _ => rfl⟩
  have hN_spec := (planting_single_comparison p hEmbed ν hν b hb_big hL1_at_b k₁ z hz
    spec.1 hvalid.choose hvalid.choose_spec.1 hvalid.choose_spec.2.1 spec.2.2).choose_spec
  let C_spec := N_of spec
  have hC_le : C_spec ≤ N_max := by
    have h1 : N_of spec ≤ Finset.univ.sup N_of := Finset.le_sup (f := N_of) (Finset.mem_univ spec)
    omega
  have hM_eq : (fun κ => Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * hvalid.choose κ) / lambdaConst) ^ 2)) = M_κ :=
    funext fun κ => hvalid.choose_spec.2.2 κ
  let H_set_k₁ : Finset (Fin ν → Fin (M_bd + 1)) :=
    Finset.univ.filter (fun h =>
      (cauchyTensorObj k₁ z (fun i => (h i).1)).t ≠ 0 ∧ ∀ i : Fin ν, (h i).1 ≤ M_κ i)
  have hRest_C : MME.TensorObj.Restrict
      (kronPow (coordTensor k₁ (fun κ => Nat.choose b (τ κ).1) c_J) d)
      (MME.TensorObj.kron (MME.TensorObj.diagObj k₁ ν C_spec)
        (kronPow ((H_set_k₁.toList.map fun h =>
          MME.TensorObj.kron (cauchyTensorObj k₁ z (fun κ => (h κ).1))
            (cauchyTensorObj k₁ z (fun κ => (h κ).1))).foldr
          MME.TensorObj.add MME.TensorObj.zeroObj) d)) := by
    have h1 := hN_spec.2 d hd
    have hC_eq : C_spec = (planting_single_comparison p hEmbed ν hν b hb_big hL1_at_b k₁ z hz
        spec.1 hvalid.choose hvalid.choose_spec.1 hvalid.choose_spec.2.1 spec.2.2).choose := by
      simp only [C_spec, N_of, dif_pos hvalid]
    rw [hC_eq]
    simpa only [H_set_k₁, ← hM_eq, spec] using h1
  have hRest_N : MME.TensorObj.Restrict
      (kronPow (coordTensor k₁ (fun κ => Nat.choose b (τ κ).1) c_J) d)
      (MME.TensorObj.kron (MME.TensorObj.diagObj k₁ ν N_max)
        (kronPow ((H_set_k₁.toList.map fun h =>
          MME.TensorObj.kron (cauchyTensorObj k₁ z (fun κ => (h κ).1))
            (cauchyTensorObj k₁ z (fun κ => (h κ).1))).foldr
          MME.TensorObj.add MME.TensorObj.zeroObj) d)) :=
    hRest_C.trans (kron_restrict_compat (diagObj_restrict_mono hν hC_le)
      (MME.TensorObj.Restrict.refl _))
  exact unpack_planting_restrict hν z τ c_J M_bd M_κ hM_le H_set_k₁
    (fun h hh => (Finset.mem_filter.mp hh).2.2) hRest_N

end SimpleOmega94

/-! ## Top-level `solution` theorem matching `SimpleOmega94.local_conc_step2` -/

open SimpleOmega94 in
theorem solution
    (p : ℕ) [Fact (Nat.Prime p)]
    (hEmbed :
      ∀ (d : ℕ) (hd : 1 < d) (P : Price (AlgebraicClosure (ZMod p)) d hd),
        ∃ (X : SpectralSpace (AlgebraicClosure (ZMod p)))
          (instS : SquaredMidpointSpace X.carrier),
          @SquaredMidpointSpace.seg X.carrier _ instS = X.seg ∧
          ∃ ι : Fin d → X.carrier,
            ∀ T : MME.TensorObj (AlgebraicClosure (ZMod p)) d, T.t ≠ 0 →
              (X.price hd ι).eval T = P.eval T)
    (hL1Energy :
      ∀ (k : ℕ) (hk : 1 < k) (Δ₀ u_min u_max ε : ℝ),
        0 ≤ Δ₀ → 0 < u_min → u_min ≤ u_max → 0 < ε →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧
          ∀ (X : SpectralSpace (AlgebraicClosure (ZMod p)))
            [SquaredMidpointSpace X.carrier],
            SquaredMidpointSpace.seg = X.seg →
            ∀ (x : Fin k → X.carrier), (∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀) →
            ∀ (u : Fin k → ℝ), (∀ i : Fin k, u_min ≤ u i ∧ u i ≤ u_max) →
            ∀ (z : Fin k → AlgebraicClosure (ZMod p)), Function.Injective z →
            ∀ (N : ℕ), N₀ ≤ N →
              let M_bd : ℕ := Nat.ceil (2 * ((N : ℝ) * u_max / lambdaConst) ^ 2)
              let H_set : Finset (Fin k → Fin (M_bd + 1)) :=
                Finset.univ.filter (fun h =>
                  (cauchyTensorObj (AlgebraicClosure (ZMod p)) z (fun i => (h i).1)).t ≠ 0 ∧
                  ∀ i : Fin k, normWidth N (h i).1 ≤ u i)
              let A_N : MME.TensorObj (AlgebraicClosure (ZMod p)) k :=
                (H_set.toList.map (fun h =>
                  cauchyTensorObj (AlgebraicClosure (ZMod p)) z (fun i => (h i).1))).foldr
                  MME.TensorObj.add MME.TensorObj.zeroObj
              H_set.Nonempty ∧
              A_N.t ≠ 0 ∧
              |(X.price hk x).eval A_N / (N : ℝ) -
                sInf { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin k, u i * dist o' (x i) }| ≤ ε) :
    -- (1) Bit-coding and dimension bounds from `lambda_dim_growth`
    (∃ C_bit : ℕ, 1 ≤ C_bit ∧
      (∀ r m : ℕ, strictPartPowDim r m ≤ 2 ^ (3 * Nat.sqrt (r * m) + 3)) ∧
      (∀ q : ℕ, ∃ m : ℕ, m % 2 = 0 ∧ (q = 0 → m = 0) ∧ m ≤ C_bit * (q ^ 2 + 1) ∧
        2 ^ q ≤ strictPartDim m) ∧
      (∀ (m : ℕ) (I : StrictPart m), I.1.card ^ 2 ≤ m)) ∧
    -- (2) Pfaffian planting span over any field `K`
    (∀ (K : Type) [Field K] (s M_gen : ℕ), 1 ≤ s → 1 ≤ M_gen →
      let ν := s * M_gen
      ∀ (z : Fin s → K) (ξ : Fin ν → K),
        Function.Injective z → Function.Injective ξ → (∀ i κ, z i ≠ ξ κ) →
        ∀ (h : Fin s → ℕ), (∀ i, h i < 2 * M_gen) → (∑ i : Fin s, h i) % 2 = 0 →
        ∀ (L : (∀ i : Fin s, StrictPart (h i)) → K),
          ∃ α : Finset (Fin ν) → K,
            (∀ T : Finset (Fin ν), α T ≠ 0 →
              T.card ≤ (∑ i : Fin s, Nat.sqrt (h i)) ∧ T.card % 2 = 0) ∧
            ∀ I : ∀ i : Fin s, StrictPart (h i),
              L I = ∑ T : Finset (Fin ν), α T *
                pfaffianList (cauchyPairEntry (Fin.append z ξ))
                  (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                    (List.finRange s).flatMap fun i =>
                      ((I i).1.sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) ∧
    -- (3) Fixed constant-size finite extension `k₁ / ZMod p` with `M_pts` distinct points
    (∀ M_pts : ℕ,
      ∃ (k₁ : Type) (_instF : Field k₁) (_instFin : Fintype k₁) (_instAlg : Algebra (ZMod p) k₁)
        (pts : Fin M_pts → k₁),
        Function.Injective pts ∧ Module.finrank (ZMod p) k₁ ≤ Nat.log p (M_pts + 2) + 2) ∧
    -- (4) Planting comparison over any finite extension `k₁ / ZMod p`
    (∀ (ν : ℕ), 1 < ν →
      ∃ b₀ : ℕ, 1 ≤ b₀ ∧
        ∀ (b : ℕ), b₀ ≤ b →
          -- (4a) Elementary binomial weights
          (∀ (τ : Fin ν → Fin (b + 1)) (N_gen : ℕ), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
            let u : Fin ν → ℝ := fun κ =>
              (1 : ℝ) / (ν : ℝ) +
                min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
                  (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
            (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
            (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
            (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ)) ∧
          -- (4b) Uniform planting comparison over `k₁`
          (∀ (k₁ : Type) [Field k₁] [Fintype k₁] [Algebra (ZMod p) k₁]
              (z : Fin ν → k₁), Function.Injective z →
            ∃ N_max : ℕ, 1 ≤ N_max ∧
              ∀ (τ : Fin ν → Fin (b + 1)) (u : Fin ν → ℝ),
                (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) →
                (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
                ∀ (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → k₁) (d : ℕ), 1 ≤ d →
                  let M_κ : Fin ν → ℕ := fun κ =>
                    Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
                  ∃ L : ∀ κ : Fin ν, Fin N_max →
                      ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
                        (∀ r : Fin d, StrictPart (h r κ).1) →
                        (∀ r : Fin d, StrictPart (h r κ).1) →
                        (Fin d → Fin (Nat.choose b (τ κ).1)) → k₁,
                    ∀ idx : ∀ κ : Fin ν, Fin d → Fin (Nat.choose b (τ κ).1),
                      (∏ r : Fin d, c_J (fun κ => idx κ r)) =
                        ∑ s : Fin N_max,
                          ∑ h : Fin d → ∀ κ : Fin ν, Fin (M_κ κ + 1),
                            ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                              ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                                (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                                (∏ r : Fin d,
                                  pfaffianList (cauchyPairEntry z)
                                    (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                                  pfaffianList (cauchyPairEntry z)
                                    (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r))))) := by
  refine ⟨part1_bit_coding, part2_planting_span, part3_finite_field p, ?_⟩
  intro ν hν
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hν_ge1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast (by omega : 1 ≤ ν)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have humin_le : 2 * Real.log 2 / (ν : ℝ) ≤ 4 * Real.log 2 := by
    rw [div_le_iff₀ hν_pos]; nlinarith
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := hL1Energy ν hν 1 (2 * Real.log 2 / (ν : ℝ)) (4 * Real.log 2)
    (Real.log 2 / (2 * (ν : ℝ))) zero_le_one (by positivity) humin_le (by positivity)
  refine ⟨max N₀ ((80 * ν ^ 2) ^ 2 + 1), le_trans hN₀_pos (le_max_left _ _), fun b hb => ?_⟩
  have hb_N0 : N₀ ≤ b := le_trans (le_max_left _ _) hb
  have hb_big : (80 * ν ^ 2) ^ 2 + 1 ≤ b := le_trans (le_max_right _ _) hb
  have hb1 : 1 ≤ b := le_trans hN₀_pos hb_N0
  refine ⟨part4a_binom_weights ν hν b hb1, ?_⟩
  intro k₁ _ _ _ z hz
  exact part4b_planting_uniform p hEmbed ν hν b hb_big
    (fun X instS hseg x hx u' hu' zF hzF => @hN₀ X instS hseg x hx u' hu' zF hzF b hb_N0)
    k₁ z hz

