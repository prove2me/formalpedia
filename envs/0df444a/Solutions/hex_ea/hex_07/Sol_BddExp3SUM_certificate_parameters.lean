-- Prove2me | solution 1 for BddExp3SUM.certificate_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:04:37.231163+00:00
-- url     : https://prove2.me/submissions/e515d935-b1c5-45db-99a4-eb842c864a66

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Definitions.hex_92.hex_9c.Def_BddExp3SUM_Profiles

open BddExp3SUM
open scoped BigOperators

theorem solution {M n : ℕ} (hM : 2 ≤ M) (hn : 16 ≤ n) (hR : M ≤ R M n) (s : ℕ → ℕ)
    (hs : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ s M) :
    ((n : ℝ) ^ η M / 2 ≤ R M n ∧ (R M n : ℝ) ≤ (n : ℝ) ^ η M) ∧
    ((R M n : ℝ) ^ α / 2 ≤ σ M n ∧ (σ M n : ℝ) ≤ (R M n : ℝ) ^ α ∧
      (R M n : ℝ) ^ α ≤ √(R M n : ℝ)) ∧
    (∃ ℓ : ℕ, IsLeast {ℓ : ℕ | ∀ d ∈ Dvs M, s d * R M n ≤ d ^ ℓ * σ M n} ℓ) ∧
    ∀ ℓ : ℕ, IsLeast {ℓ : ℕ | ∀ d ∈ Dvs M, s d * R M n ≤ d ^ ℓ * σ M n} ℓ →
      1 ≤ ℓ ∧
      (∃ e ∈ Dvs M, (e : ℝ) ^ ℓ < e * s e * R M n / σ M n) ∧
      (1 / 4 : ℝ) * Real.logb M n ≤ ℓ ∧
      ∀ e ∈ Dvs M, ∀ p : ℕ, p.Prime → p ∣ e →
        let q := Nat.log p (R M n)
        1 ≤ q ∧ (R M n : ℝ) / M < (p ^ q : ℕ) ∧ p ^ q ≤ R M n ∧
        (q : ℝ) ≤ η M * Real.logb 2 n ∧
        η M * Real.logb 2 n ≤ (1 / 8 : ℝ) * Real.logb M n ∧ q ≤ ℓ := by
  classical
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hM0 : (0 : ℝ) < M := by linarith
  have hR1 : (1 : ℝ) < R M n := by exact_mod_cast (show 1 < R M n by omega)
  have hR0 : (0 : ℝ) < R M n := by linarith
  have hlogn : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) hn1
  have hboundC : Real.logb 2 M ≤ (C M : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) hM0).2
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) M
  have hC0 : (0 : ℝ) < C M := lt_of_lt_of_le (Real.logb_pos (by norm_num) hM1) hboundC
  have hη : 0 < η M := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  have hη₁ : η M ≤ 1 / (8 * (C M : ℝ)) := min_le_right _ _
  have hetaLog : η M * Real.logb 2 n ≤ (1 / 8 : ℝ) * Real.logb M n := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogM : 0 < Real.log M := Real.log_pos hM1
    have hl := (div_le_iff₀ hlog2).mp (show Real.log M / Real.log 2 ≤ C M from hboundC)
    have hηmul := (le_div_iff₀ (show (0 : ℝ) < 8 * C M by positivity)).mp hη₁
    have hηsmall : η M * Real.log M ≤ Real.log 2 / 8 := by
      have h₁ := mul_le_mul_of_nonneg_left hl hη.le
      have h₂ := mul_le_mul_of_nonneg_right hηmul hlog2.le
      nlinarith only [h₁, h₂]
    unfold Real.logb
    have h := mul_le_mul_of_nonneg_right hηsmall (Real.log_pos hn1).le
    calc
      _ = (η M * Real.log M * Real.log n) / (Real.log 2 * Real.log M) := by
        field_simp
      _ ≤ (Real.log 2 / 8 * Real.log n) / (Real.log 2 * Real.log M) :=
        div_le_div_of_nonneg_right h (mul_pos hlog2 hlogM).le
      _ = _ := by field_simp
  let x := η M * Real.logb 2 n
  have hx : 0 ≤ x := mul_nonneg hη.le hlogn.le
  have hnexp : (2 : ℝ) ^ x = (n : ℝ) ^ η M := by
    dsimp [x]
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hn0]
  have hR₁ : (n : ℝ) ^ η M / 2 ≤ R M n := by
    rw [← hnexp]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.lt_floor_add_one x).le
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_one] at h
    simpa [R, hExp, x] using h
  have hR₂ : (R M n : ℝ) ≤ (n : ℝ) ^ η M := by
    rw [← hnexp]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.floor_le hx)
    rw [Real.rpow_natCast] at h
    simpa [R, hExp, x] using h
  have ha0 : 0 ≤ α := by norm_num [α, γ]
  have ha1 : α ≤ (1 / 2 : ℝ) := by norm_num [α, γ]
  let f := (R M n : ℝ) ^ α
  have hf : 1 ≤ f := Real.one_le_rpow hR1.le ha0
  have hs₁n : 1 ≤ σ M n := Nat.le_floor (by simpa using hf)
  have hs0 : (0 : ℝ) < σ M n := by exact_mod_cast (show 0 < σ M n by omega)
  have hs₁ : f / 2 ≤ σ M n := by
    have h₁ : (1 : ℝ) ≤ σ M n := by exact_mod_cast hs₁n
    have h₂ := Nat.lt_floor_add_one f
    change f < (σ M n : ℝ) + 1 at h₂
    linarith
  have hs₂ : (σ M n : ℝ) ≤ f := Nat.floor_le (by linarith only [hf])
  have hs₃ : f ≤ √(R M n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hR1.le ha1
  have hsR : (σ M n : ℝ) ≤ R M n := hs₂.trans <|
    (Real.rpow_le_rpow_of_exponent_le hR1.le (show α ≤ 1 by linarith only [ha1])).trans_eq (Real.rpow_one _)
  have hdiv (d : ℕ) (hd : d ∈ Dvs M) : d ∣ M ∧ 2 ≤ d := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hd
    exact ⟨(Nat.mem_divisors.mp h₁).1, h₂⟩
  have hm : M ∈ Dvs M :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl M, by omega⟩, hM⟩
  let P := fun ℓ : ℕ => ∀ d ∈ Dvs M, s d * R M n ≤ d ^ ℓ * σ M n
  have hp : ∃ ℓ, P ℓ := by
    let b := ∑ d ∈ Dvs M, s d * R M n
    have hpow : ∀ i : ℕ, i ≤ (2 : ℕ) ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have hz : 0 < (2 : ℕ) ^ i := pow_pos (by decide) _
        rw [pow_succ]
        omega
    refine ⟨b, ?_⟩
    intro d hd
    calc
      s d * R M n ≤ b := Finset.single_le_sum (fun i _ => Nat.zero_le (s i * R M n)) hd
      _ ≤ (2 : ℕ) ^ b := hpow b
      _ ≤ d ^ b := Nat.pow_le_pow_left (hdiv d hd).2 b
      _ ≤ d ^ b * σ M n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨⟨hR₁,hR₂⟩, ⟨hs₁,hs₂,hs₃⟩, ⟨Nat.find hp, Nat.find_spec hp, ?_⟩, ?_⟩
  · intro i hi
    exact Nat.find_min' hp hi
  · intro ℓ hℓ
    have hmval : (s M : ℝ) * R M n ≤ (M : ℝ) ^ ℓ * σ M n := by
      exact_mod_cast (hℓ.1 M hm)
    have hpower : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) ^ ℓ := by
      have h₁ := mul_le_mul_of_nonneg_right hs hR0.le
      have h₂ := mul_le_mul_of_nonneg_left hsR (by positivity : 0 ≤ (M : ℝ) ^ ℓ)
      exact le_of_mul_le_mul_right (h₁.trans (hmval.trans h₂)) hR0
    have hlogℓ : (1 / 4 : ℝ) * Real.logb M n ≤ ℓ := by
      have h := (Real.logb_le_logb hM1 (by positivity) (by positivity)).2 hpower
      rw [Real.logb_rpow_eq_mul_logb_of_pos hn0, ← Real.rpow_natCast, Real.logb_rpow hM0 (ne_of_gt hM1)] at h
      exact h
    have hℓ1 : 1 ≤ ℓ := by
      have hh : 0 < (1 / 4 : ℝ) * Real.logb M n := mul_pos (by norm_num) (Real.logb_pos hM1 hn1)
      have hh' : (0 : ℝ) < ℓ := hh.trans_le hlogℓ
      exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast (ne_of_gt hh'))
    have hbad : ¬ P (ℓ - 1) := fun hh => by
      have hle := hℓ.2 hh
      omega
    change ¬ (∀ d ∈ Dvs M, s d * R M n ≤ d ^ (ℓ - 1) * σ M n) at hbad
    push Not at hbad
    obtain ⟨e, he, heval⟩ := hbad
    have hcert : (e : ℝ) ^ ℓ < e * s e * R M n / σ M n := by
      have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0 < e from lt_of_lt_of_le (by decide) (hdiv e he).2)
      have heval' : (e : ℝ) ^ (ℓ - 1) * σ M n < (s e : ℝ) * R M n := by exact_mod_cast heval
      apply (lt_div_iff₀ hs0).2
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
      nlinarith only [mul_lt_mul_of_pos_left heval' he0]
    refine ⟨hℓ1, ⟨e,he,hcert⟩, hlogℓ, ?_⟩
    intro d hd p hpp hpd
    dsimp only
    let q := Nat.log p (R M n)
    have hpM := Nat.le_of_dvd (by omega : 0 < M) (dvd_trans hpd (hdiv d hd).1)
    have hpR := hpM.trans hR
    have hq1 : 1 ≤ q := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hpR)
    have hqR : p ^ q ≤ R M n := Nat.pow_log_le_self p (by omega)
    have hqmin : (R M n : ℝ) / M < (p ^ q : ℕ) := by
      apply (div_lt_iff₀ hM0).2
      have hnat := (Nat.lt_pow_succ_log_self hpp.one_lt (R M n)).trans_le
        (show p ^ (q + 1) ≤ p ^ q * M by rw [pow_succ]; exact Nat.mul_le_mul_left _ hpM)
      exact_mod_cast hnat
    have ht : (2 : ℕ) ^ q ≤ (2 : ℕ) ^ hExp M n :=
      (Nat.pow_le_pow_left hpp.two_le q).trans hqR
    have hqtop : q ≤ hExp M n := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp ht
    have hqlog : (q : ℝ) ≤ η M * Real.logb 2 n :=
      (show (q : ℝ) ≤ hExp M n by exact_mod_cast hqtop).trans (Nat.floor_le hx)
    have hqℓ : q ≤ ℓ := by
      have hlog0 : 0 ≤ Real.logb M n := (Real.logb_pos hM1 hn1).le
      have heq : (q : ℝ) ≤ ℓ := by linarith only [hqlog, hetaLog, hlogℓ, hlog0]
      exact_mod_cast heq
    exact ⟨hq1, hqmin, hqR, hqlog, hetaLog, hqℓ⟩

