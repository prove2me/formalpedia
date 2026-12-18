-- Prove2me | solution 1 for CertRandQROM.theorem_7_1_certifiable_min_entropy
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:50:10.450518+00:00
-- url     : https://prove2.me/submissions/70147f5a-372a-4165-b3fc-e4d404687034

import Mathlib
import Definitions.hex_bb.hex_ea.Def_CommitOpen_Benign_Model
import Definitions.hex_84.hex_25.Def_CertRandQROM_code
import Definitions.hex_7d.hex_63.Def_ErasureQTanner_noisyProb
import Definitions.hex_98.hex_49.Def_CertRandQROM_biasP
import Definitions.hex_52.hex_e0.Def_CertRandQROM_Event1
import Theorems.hex_94.hex_ff.Thm_CertRandQROM_lemma_7_3_low_entropy_heavy
import Theorems.hex_f9.hex_e0.Thm_CertRandQROM_lemma_7_4_no_heavy_correct
import Theorems.hex_ce.hex_b8.Thm_CertRandQROM_lemma_7_7_events
import Theorems.hex_25.hex_b0.Thm_CertRandQROM_lemma_5_2_code_family

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CertRandQROM
open Filter

namespace Thm71Proof

/-- `n(λ) = 2^{⌊log λ⌋} − 1` for `λ ≥ 2`. -/
lemma nPar_eq (F : ℕ → Type) [∀ l, Fintype (F l)]
    (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l)) (l : ℕ) (hl : 2 ≤ l) :
    nPar F l = 2 ^ Nat.log 2 l - 1 := by
  unfold nPar NPar mPar
  rw [hF l hl]
  set k := Nat.log 2 l
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
    have e : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
    have h3 : 1 ≤ 2 ^ k * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [e]
    zify [h1, h3]
    ring
  rw [h2, Nat.mul_div_cancel _ (by positivity)]

/-- `n(λ) ≥ λ/4` for `λ ≥ 4`. -/
lemma nPar_ge (F : ℕ → Type) [∀ l, Fintype (F l)]
    (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l)) (l : ℕ) (hl : 4 ≤ l) :
    (l : ℝ) / 4 ≤ (nPar F l : ℝ) := by
  rw [nPar_eq F hF l (by omega)]
  set k := Nat.log 2 l with hk
  have hlt : l < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) l
  have hk2 : 2 ≤ k := by
    rw [hk]
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
  have h1 : 1 ≤ 2 ^ k := by omega
  rw [Nat.cast_sub h1]
  push_cast
  have : (l : ℝ) < 2 * 2 ^ k := by
    have := hlt
    rw [pow_succ] at this
    exact_mod_cast (by omega : l < 2 * 2 ^ k)
  have h4' : (4 : ℝ) ≤ 2 ^ k := by exact_mod_cast h4
  linarith

/-- Basic bounds on the bias. -/
lemma biasP_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < biasP n ∧ biasP n ≤ 1 / 2 ∧ 1 / (80 * Real.sqrt n) ≤ biasP n := by
  unfold biasP
  have hsq : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have hlog : 0 ≤ Real.logb 2 (40 * Real.sqrt n) := by
    apply Real.logb_nonneg (by norm_num)
    linarith
  have hlog1 : 1 ≤ Real.logb 2 (40 * Real.sqrt n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num
    linarith
  set e := ⌈Real.logb 2 (40 * Real.sqrt n)⌉₊ with he
  refine ⟨by positivity, ?_, ?_⟩
  · have he1 : 1 ≤ e := by
      rw [he, Nat.one_le_ceil_iff]
      linarith
    calc (1 / 2 : ℝ) ^ e ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) he1
      _ = 1 / 2 := by norm_num
  · have hce : (e : ℝ) < Real.logb 2 (40 * Real.sqrt n) + 1 := Nat.ceil_lt_add_one hlog
    have h2e : (2 : ℝ) ^ (e : ℝ) ≤ 2 ^ (Real.logb 2 (40 * Real.sqrt n) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hce.le
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_one, Real.rpow_natCast] at h2e
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- `(1 − p)^x ≤ e^{−px}`. -/
lemma one_sub_rpow_le (p x : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    (1 - p) ^ x ≤ Real.exp (-(p * x)) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  calc (1 - p) ^ x ≤ (Real.exp (-p)) ^ x :=
        Real.rpow_le_rpow (by linarith) h1 hx
    _ = Real.exp (-(p * x)) := by
        rw [← Real.exp_mul]
        ring_nf

lemma one_sub_pow_le (p : ℝ) (k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ k ≤ Real.exp (-(p * k)) := by
  have := one_sub_rpow_le p k hp0 hp1 (Nat.cast_nonneg k)
  rwa [Real.rpow_natCast] at this

/-- The asymptotic comparison `A x^c log x + B log x + D ≤ √x / 1600` for large `x`. -/
lemma eventually_le_sqrt (A B D c : ℝ) (hc : c < 1 / 2) :
    ∀ᶠ x : ℝ in atTop, A * (x ^ c * Real.log x) + B * Real.log x + D ≤ Real.sqrt x / 1600 := by
  have h1 : (fun x : ℝ => x ^ c * Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) := by
    have hl := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 - c by linarith)
    have h2 := (Asymptotics.isBigO_refl (fun x : ℝ => x ^ c) atTop).mul_isLittleO hl
    refine h2.congr' (Eventually.of_forall fun x => rfl) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_add hx]
    ring_nf
  have h3 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h4 : (fun _ : ℝ => D) =o[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) := by
    apply Asymptotics.isLittleO_const_left.mpr
    right
    have := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    exact tendsto_norm_atTop_atTop.comp this
  have hsum : (fun x : ℝ => A * (x ^ c * Real.log x) + B * Real.log x + D) =o[atTop]
      (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
    ((h1.const_mul_left A).add (h3.const_mul_left B)).add h4
  have hb := hsum.bound (show (0 : ℝ) < 1 / 1600 by norm_num)
  filter_upwards [hb, eventually_gt_atTop 0] with x hx hx0
  rw [Real.sqrt_eq_rpow]
  have hpos : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos] at hx
  have := le_abs_self (A * (x ^ c * Real.log x) + B * Real.log x + D)
  linarith


lemma noisyWeight_nonneg {ι : Type} [Fintype ι] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ι → Bool) : 0 ≤ ErasureQTanner.noisyWeight p x := by
  unfold ErasureQTanner.noisyWeight
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

lemma noisyProb_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (E : (ι → Bool) → Prop) : 0 ≤ ErasureQTanner.noisyProb p E := by
  unfold ErasureQTanner.noisyProb ErasureQTanner.noisyExp
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg (noisyWeight_nonneg p hp0 hp1 x)
  dsimp only
  split_ifs <;> norm_num

/-- Union bound for `noisyProb`. -/
lemma noisyProb_le_add {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (E E1 E2 : (ι → Bool) → Prop) (h : ∀ x, E x → E1 x ∨ E2 x) :
    ErasureQTanner.noisyProb p E ≤ ErasureQTanner.noisyProb p E1 + ErasureQTanner.noisyProb p E2 := by
  unfold ErasureQTanner.noisyProb ErasureQTanner.noisyExp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hw := noisyWeight_nonneg p hp0 hp1 x
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  dsimp only
  by_cases hE : E x
  · rw [if_pos hE]
    rcases h x hE with h1 | h2
    · rw [if_pos h1]
      split_ifs <;> norm_num
    · rw [if_pos h2]
      split_ifs <;> norm_num
  · rw [if_neg hE]
    split_ifs <;> norm_num

end Thm71Proof

open Thm71Proof

/-- **Theorem 7.1 (Certifiable Min-Entropy)** (arXiv:2608.31112, p.38). -/
theorem solution (F : ℕ → Type) [∀ l, Field (F l)]
    [∀ l, Fintype (F l)] [∀ l, DecidableEq (F l)]
    (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l))
    (γ : ∀ l, F l) (hγ : ∀ l, 2 ≤ l → orderOf (γ l) = Fintype.card (F l) - 1)
    (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1 / 2)
    (Q : ℕ → ℕ) (hQ : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, (Q l : ℝ) ≤ (2 : ℝ) ^ (ε * (l : ℝ) ^ c))
    (W : ℕ → Type) [∀ l, Fintype (W l)] [∀ l, DecidableEq (W l)] (Qa : ℕ → ℕ)
    (hQa : ∀ l, Qa l ≤ Q l)
    (A : ∀ l, QueryAlg (Dom F l) (W l) (Option (Fin (nPar F l) → Alph F l)) (Qa l)) (t : ℕ) :
    ∃ ν : ℕ → ℝ, CommitOpen.Benign.Negligible ν ∧ ∀ l : ℕ,
      ErasureQTanner.noisyProb (biasP (nPar F l))
          (fun h => Event1 (code F γ l) (A l) ((l : ℝ) ^ t)⁻¹ ⌈(l : ℝ) ^ c / 3⌉₊ h) ≤ ν l := by
  classical
  refine ⟨fun l => ErasureQTanner.noisyProb (biasP (nPar F l))
    (fun h => Event1 (code F γ l) (A l) ((l : ℝ) ^ t)⁻¹ ⌈(l : ℝ) ^ c / 3⌉₊ h), ?_,
    fun l => le_refl _⟩
  -- list recoverability (Lemma 5.2) and the bad-oracle bound (Lemma 7.4)
  obtain ⟨C₀, hC₀, hlist⟩ := (lemma_5_2_code_family F hF γ hγ).2.2.2.2 c hc₀ hc₁
  obtain ⟨l₁, hl₁⟩ := eventually_atTop.mp hlist
  set L : ℕ → ℕ := fun l => ⌊(2 : ℝ) ^ (C₀ * (l : ℝ) ^ c * Real.logb 2 l)⌋₊ with hLdef
  set α : ℕ → ℝ := fun l => ((l : ℝ) ^ t)⁻¹ * ((2 : ℝ) ^ ⌈(l : ℝ) ^ c / 3⌉₊)⁻¹ with hαdef
  obtain ⟨l₀, hl₀⟩ := lemma_7_4_no_heavy_correct F hF γ hγ c hc₀ hc₁ t α (fun l => le_refl _) Q hQ
    L ⟨l₁, hl₁⟩
  intro c'
  have hev := eventually_le_sqrt (C₀ + 1) (t + c' + 1) 3 c hc₁
  obtain ⟨X, hX⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max (max l₀ X) 4, fun l hl => ?_⟩
  have hl0 : l₀ ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl
  have hlX : X ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl
  have hl4 : 4 ≤ l := le_trans (le_max_right _ _) hl
  have hlr : (4 : ℝ) ≤ l := by exact_mod_cast hl4
  have hlpos : (0 : ℝ) < l := by linarith
  have hasym := hX l hlX
  -- parameters
  set n := nPar F l with hn
  have hnl : (l : ℝ) / 4 ≤ (n : ℝ) := nPar_ge F hF l hl4
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  set p := biasP n with hp
  obtain ⟨hp0, hp12, hp80⟩ := biasP_bounds n hn1
  have hp1 : p ≤ 1 := by linarith
  set s := ⌈(n : ℝ) / 10⌉₊ with hs
  have hs1 : 1 ≤ s := by
    rw [hs, Nat.one_le_ceil_iff]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hsn : s ≤ n := by
    rw [hs]
    apply Nat.ceil_le.mpr
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hαpos : 0 < α l := by
    simp only [hαdef]
    positivity
  have hα1 : α l ≤ 1 := by
    simp only [hαdef]
    have h1 : ((l : ℝ) ^ t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have h2 : ((2 : ℝ) ^ ⌈(l : ℝ) ^ c / 3⌉₊)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc ((l : ℝ) ^ t)⁻¹ * ((2 : ℝ) ^ ⌈(l : ℝ) ^ c / 3⌉₊)⁻¹ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  -- step 1: union bound
  have hstep1 : ErasureQTanner.noisyProb p
      (fun h => Event1 (code F γ l) (A l) ((l : ℝ) ^ t)⁻¹ ⌈(l : ℝ) ^ c / 3⌉₊ h) ≤
      ErasureQTanner.noisyProb p (fun h => ¬ Event2 (code F γ l) (A l) (α l) s h) +
      ErasureQTanner.noisyProb p (fun h => ∃ x, Event3 (code F γ l) (A l) (α l) s h x) := by
    apply noisyProb_le_add p hp0.le hp1
    intro h h1
    by_cases h2 : Event2 (code F γ l) (A l) (α l) s h
    · right
      exact lemma_7_7_events (code F γ l) (A l) h ((l : ℝ) ^ t)⁻¹ (by positivity)
        ⌈(l : ℝ) ^ c / 3⌉₊ s h1 h2
    · left
      exact h2
  -- step 2: Lemma 7.4
  have hstep2 := hl₀ l hl0 (W l) (Option (Fin (nPar F l) → Alph F l)) (Qa l) (hQa l) (A l)
  -- step 3: Lemma 7.3
  have hstep3 : ErasureQTanner.noisyProb p
      (fun h => ∃ x, Event3 (code F γ l) (A l) (α l) s h x) ≤ (α l)⁻¹ * (2 * (1 - p) ^ s) := by
    have h73 := lemma_7_3_low_entropy_heavy (code F γ l) (A l) (α l) p hαpos hα1 hp0
      (by linarith) s hs1 hsn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h73 (inv_nonneg.mpr hαpos.le))
    unfold ErasureQTanner.noisyProb ErasureQTanner.noisyExp
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    have hw := noisyWeight_nonneg p hp0.le hp1 h
    dsimp only
    split_ifs with hex
    · obtain ⟨x₀, hx₀⟩ := hex
      have hterm : ∀ x, 0 ≤ (if Event3 (code F γ l) (A l) (α l) s h x then
          outProb (A l) h (some x) else 0) := by
        intro x
        split_ifs with hx
        · exact le_trans hαpos.le hx.2.1
        · exact le_refl 0
      have hsum : α l ≤ ∑ x, (if Event3 (code F γ l) (A l) (α l) s h x then
          outProb (A l) h (some x) else 0) := by
        calc α l ≤ (if Event3 (code F γ l) (A l) (α l) s h x₀ then
              outProb (A l) h (some x₀) else 0) := by rw [if_pos hx₀]; exact hx₀.2.1
          _ ≤ _ := Finset.single_le_sum (f := fun x => if Event3 (code F γ l) (A l) (α l) s h x
              then outProb (A l) h (some x) else 0) (fun x _ => hterm x) (Finset.mem_univ x₀)
      have : 1 ≤ (α l)⁻¹ * ∑ x, (if Event3 (code F γ l) (A l) (α l) s h x then
          outProb (A l) h (some x) else 0) := by
        rw [inv_mul_eq_div, le_div_iff₀ hαpos]
        linarith
      calc ErasureQTanner.noisyWeight p h * 1 ≤ ErasureQTanner.noisyWeight p h *
            ((α l)⁻¹ * ∑ x, (if Event3 (code F γ l) (A l) (α l) s h x then
              outProb (A l) h (some x) else 0)) := mul_le_mul_of_nonneg_left this hw
        _ = (α l)⁻¹ * (ErasureQTanner.noisyWeight p h * ∑ x, (if Event3 (code F γ l) (A l)
              (α l) s h x then outProb (A l) h (some x) else 0)) := by ring
    · rw [mul_zero]
      apply mul_nonneg (inv_nonneg.mpr hαpos.le)
      apply mul_nonneg hw
      apply Finset.sum_nonneg
      intro x _
      split_ifs with hx
      · exact le_trans hαpos.le hx.2.1
      · exact le_refl 0
  -- step 4: elementary bounds
  have hsqn : Real.sqrt l / 2 ≤ Real.sqrt n := by
    have : Real.sqrt ((l : ℝ) / 4) ≤ Real.sqrt n := Real.sqrt_le_sqrt hnl
    rwa [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      at this
  have hsqnpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hnn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hpn : Real.sqrt n / 80 ≤ p * n := by
    have := mul_le_mul_of_nonneg_right hp80 (Nat.cast_nonneg n)
    calc Real.sqrt n / 80 = (Real.sqrt n * Real.sqrt n) / (80 * Real.sqrt n) := by
          field_simp
      _ = 1 / (80 * Real.sqrt n) * n := by rw [hnn]; ring
      _ ≤ p * n := this
  have hT1 : (1 - p) ^ (4 * (n : ℝ) / 5) ≤ Real.exp (-(Real.sqrt l / 200)) := by
    refine (one_sub_rpow_le p _ hp0.le hp1 (by positivity)).trans ?_
    apply Real.exp_le_exp.mpr
    nlinarith
  have hT2 : (1 - p) ^ s ≤ Real.exp (-(Real.sqrt l / 1600)) := by
    refine (one_sub_pow_le p s hp0.le hp1).trans ?_
    apply Real.exp_le_exp.mpr
    have hs10 : (n : ℝ) / 10 ≤ s := Nat.le_ceil _
    have : p * (n / 10) ≤ p * s := mul_le_mul_of_nonneg_left hs10 hp0.le
    nlinarith
  have hlogl : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hloglpos : 0 < Real.log l := lt_of_lt_of_le hlog2 hlogl
  have hlc : 0 ≤ (l : ℝ) ^ c := Real.rpow_nonneg hlpos.le c
  have hL : (L l : ℝ) ≤ Real.exp (C₀ * ((l : ℝ) ^ c * Real.log l)) := by
    simp only [hLdef]
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos (by norm_num), Real.logb]
    congr 1
    field_simp
  have hαinv : (α l)⁻¹ ≤ Real.exp (t * Real.log l + ((l : ℝ) ^ c / 3 + 1) * Real.log 2) := by
    simp only [hαdef]
    rw [mul_inv, inv_inv, inv_inv, Real.exp_add]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [← Real.exp_log (pow_pos hlpos t), Real.log_pow]
    · have hce : (⌈(l : ℝ) ^ c / 3⌉₊ : ℝ) ≤ (l : ℝ) ^ c / 3 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      calc (2 : ℝ) ^ ⌈(l : ℝ) ^ c / 3⌉₊ = Real.exp (⌈(l : ℝ) ^ c / 3⌉₊ * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
        _ ≤ Real.exp (((l : ℝ) ^ c / 3 + 1) * Real.log 2) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hce hlog2.le)
  have htarget : ((l : ℝ) ^ c')⁻¹ = Real.exp (-(c' * Real.log l)) := by
    have : (l : ℝ) ^ c' = Real.exp (c' * Real.log l) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hlpos c')]
    rw [this, Real.exp_neg]
  have hν0 : 0 ≤ ErasureQTanner.noisyProb p
      (fun h => Event1 (code F γ l) (A l) ((l : ℝ) ^ t)⁻¹ ⌈(l : ℝ) ^ c / 3⌉₊ h) :=
    noisyProb_nonneg p hp0.le hp1 _
  show |ErasureQTanner.noisyProb p
      (fun h => Event1 (code F γ l) (A l) ((l : ℝ) ^ t)⁻¹ ⌈(l : ℝ) ^ c / 3⌉₊ h)| ≤ ((l : ℝ) ^ c')⁻¹
  rw [abs_of_nonneg hν0, htarget]
  -- the two terms
  have hE1 : (L l : ℝ) * (1 - p) ^ (4 * (n : ℝ) / 5) ≤ Real.exp (-(c' * Real.log l)) / 2 := by
    calc (L l : ℝ) * (1 - p) ^ (4 * (n : ℝ) / 5)
        ≤ Real.exp (C₀ * ((l : ℝ) ^ c * Real.log l)) * Real.exp (-(Real.sqrt l / 200)) :=
          mul_le_mul hL hT1 (by positivity) (by positivity)
      _ = Real.exp (C₀ * ((l : ℝ) ^ c * Real.log l) - Real.sqrt l / 200) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-(c' * Real.log l) - Real.log 2) := by
          apply Real.exp_le_exp.mpr
          have hX1 : 0 ≤ (l : ℝ) ^ c * Real.log l := mul_nonneg hlc hloglpos.le
          have hsq0 : 0 ≤ Real.sqrt l := Real.sqrt_nonneg _
          have ht0 : 0 ≤ (t : ℝ) * Real.log l := mul_nonneg (Nat.cast_nonneg t) hloglpos.le
          linarith
      _ = Real.exp (-(c' * Real.log l)) / 2 := by
          rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have hE2 : (α l)⁻¹ * (2 * (1 - p) ^ s) ≤ Real.exp (-(c' * Real.log l)) / 2 := by
    calc (α l)⁻¹ * (2 * (1 - p) ^ s)
        ≤ Real.exp (t * Real.log l + ((l : ℝ) ^ c / 3 + 1) * Real.log 2) *
            (2 * Real.exp (-(Real.sqrt l / 1600))) :=
          mul_le_mul hαinv (mul_le_mul_of_nonneg_left hT2 (by norm_num)) (by positivity)
            (by positivity)
      _ = Real.exp (t * Real.log l + ((l : ℝ) ^ c / 3 + 1) * Real.log 2 + Real.log 2 +
            -(Real.sqrt l / 1600)) := by
          simp only [Real.exp_add]
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          ring
      _ ≤ Real.exp (-(c' * Real.log l) - Real.log 2) := by
          apply Real.exp_le_exp.mpr
          have h1 : (l : ℝ) ^ c / 3 * Real.log 2 ≤ (l : ℝ) ^ c * Real.log l := by
            have : Real.log 2 / 3 ≤ Real.log l := by linarith
            have := mul_le_mul_of_nonneg_left this hlc
            linarith
          have hX1 : 0 ≤ (l : ℝ) ^ c * Real.log l := mul_nonneg hlc hloglpos.le
          have h2 : 0 ≤ C₀ * ((l : ℝ) ^ c * Real.log l) := mul_nonneg hC₀.le hX1
          linarith
      _ = Real.exp (-(c' * Real.log l)) / 2 := by
          rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have hcomb := hstep1.trans (add_le_add hstep2 hstep3)
  linarith
