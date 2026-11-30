-- Prove2me | solution 1 for FoundationsML.MultiClass.worst_case_rademacher_bound_from_covering_numbers_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:11.465568+00:00
-- url     : https://prove2.me/submissions/5882bac6-2f20-4306-bc92-66089f5289d8

import Mathlib
import Theorems.hex_fc.hex_fc.Thm_FoundationsML_MultiClass_rademacher_dudley_chaining_linf_covers

open Finset

namespace T5SAux

lemma sqrt_le_tele (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt t ≤ 2 / 3 * ((t + 1) * Real.sqrt (t + 1) - t * Real.sqrt t) := by
  set u := Real.sqrt t with hu
  set v := Real.sqrt (t + 1) with hv
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = t := Real.sq_sqrt ht
  have hv2 : v ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
  have huv : u ≤ v := Real.sqrt_le_sqrt (by linarith)
  rw [← hu2]
  -- (2/3)(v^3-u^3) - u ≥ 0 using v^2-u^2=1
  have h1 : v ^ 2 - u ^ 2 = 1 := by rw [hu2, hv2]; ring
  nlinarith [mul_nonneg hu0 hv0, mul_nonneg (sub_nonneg.2 huv) (add_nonneg hu0 hv0),
    mul_nonneg (sub_nonneg.2 huv) hu0, mul_nonneg (sub_nonneg.2 huv) hv0]

lemma tele_sum (b : ℝ) (hb : -1 ≤ b) (N : ℕ) :
    ∑ k ∈ Icc 1 N, Real.sqrt (k + b) ≤
      2 / 3 * ((N + 1 + b) * Real.sqrt (N + 1 + b)) := by
  induction N with
  | zero =>
    simp
    have : 0 ≤ 1 + b := by linarith
    positivity
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h := sqrt_le_tele ((N + 1 : ℕ) + b) (by push_cast; linarith)
    push_cast at h ih ⊢
    have e : (N : ℝ) + 1 + b + 1 = N + 1 + 1 + b := by ring
    rw [e] at h
    linarith

lemma rpow_32 (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num),
    Real.rpow_one]

lemma rpow_32_nonneg (x : ℝ) : 0 ≤ x ^ (3 / 2 : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · exact Real.rpow_nonneg hx _
  · rw [Real.rpow_def_of_neg hx]
    have : Real.cos (3 / 2 * Real.pi) = 0 := by
      rw [show 3 / 2 * Real.pi = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
        neg_zero]
    rw [this, mul_zero]

end T5SAux

open T5SAux

theorem solution {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (F : Set (Fin n → ℝ)) (hF : F.Nonempty)
    (L R B : ℝ) (hL : 0 < L) (hR : 0 < R) (hB : 0 ≤ B)
    (hBpsi : ∀ f ∈ F, Real.sqrt ((1 / n) * ∑ i, f i ^ 2) ≤ 2 * Real.exp 1 * B * n * c * L)
    (hcov : ∀ ε > 4 * L * R, ∃ C : Finset (Fin n → ℝ), ∀ f ∈ F, ∃ g ∈ C, ∀ i, |f i - g i| ≤ ε)
    (hlog : let Ncov : ℝ → ℕ := fun δ => sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ f ∈ F, ∃ g ∈ C, ∀ i, |f i - g i| ≤ δ}
      ∀ ε > 4 * L * R, Real.log (Ncov ε) ≤
        16 * n * c * L ^ 2 * R ^ 2 / ε ^ 2 * Real.log (2 * Real.exp 1 * B * n * c * L / ε)) :
    (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        (⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Fin n → ℝ) i) ≤
      16 * L * Real.sqrt (c * Real.log 2) * R *
        (1 + Real.logb 2 (B * n * Real.sqrt c / R) ^ (3 / 2 : ℝ)) := by
  classical
  dsimp only at hlog
  set C := 2 * Real.exp 1 * B * n * c * L with hC
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt (c : ℝ) with hs
  set t := Real.sqrt (Real.log 2) with ht
  have hs2 : s ^ 2 = c := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hc1
  have ht2 : t ^ 2 = Real.log 2 := Real.sq_sqrt hlog2.le
  have ht1 : 1 / 2 ≤ t := by
    rw [ht]; apply Real.le_sqrt_of_sq_le; norm_num; linarith
  have hst : Real.sqrt (c * Real.log 2) = s * t := Real.sqrt_mul (by linarith) _
  rw [hst]
  set εN := 16 * L * (s * t) * R with hεN
  have hεNpos : 0 < εN := by positivity
  have hεN4 : 4 * L * R < εN := by
    rw [hεN]; nlinarith [mul_pos hL hR, mul_le_mul hs1 ht1 (by norm_num) (by linarith)]
  -- choose N minimal
  let P : ℕ → Prop := fun N => ∀ f ∈ F, Real.sqrt ((1 / n) * ∑ i, f i ^ 2) ≤ 2 ^ N * εN
  have hPex : ∃ N, P N := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C / εN) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨N, fun f hf => (hBpsi f hf).trans ?_⟩
    rw [div_lt_iff₀ hεNpos] at hN; exact hN.le
  set N := Nat.find hPex with hNdef
  have hPN : P N := Nat.find_spec hPex
  let ε : ℕ → ℝ := fun k => 2 ^ (N - k) * εN
  have hanti : Antitone ε := by
    intro k k' hkk'
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hεNpos.le
  have hεpos : ∀ k, 0 ≤ ε k := fun k => by positivity
  have hε0 : ∀ f ∈ F, Real.sqrt ((1 / n) * ∑ i, f i ^ 2) ≤ ε 0 := by
    intro f hf; simpa [ε] using hPN f hf
  have hεk : ∀ k, εN ≤ ε k := fun k => le_mul_of_one_le_left hεNpos.le (one_le_pow₀ (by norm_num))
  have hcov' : ∀ k ∈ Icc 1 N, ∃ C : Finset (Fin n → ℝ), ∀ f ∈ F, ∃ g ∈ C, ∀ i, |f i - g i| ≤ ε k :=
    fun k _ => hcov (ε k) (lt_of_lt_of_le hεN4 (hεk k))
  have hD := FoundationsML.MultiClass.rademacher_dudley_chaining_linf_covers hn F hF ε hanti hεpos
    hε0 N hcov'
  dsimp only at hD
  refine hD.trans ?_
  have hεN_eq : ε N = εN := by simp [ε]
  rw [hεN_eq]
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · rw [hN0]; simp
    have := rpow_32_nonneg (Real.logb 2 (B * n * s / R))
    nlinarith
  -- N ≥ 1: minimality gives ε 0 < 2 C
  have hmin : ¬ P (N - 1) := Nat.find_min hPex (by omega)
  have hε0C : ε 0 < 2 * C := by
    simp only [P, not_forall, not_le] at hmin
    obtain ⟨f, hf, hlt⟩ := hmin
    have h1 := (hlt.trans_le (hBpsi f hf))
    have : ε 0 = 2 * (2 ^ (N - 1) * εN) := by
      have hp : (2:ℝ) ^ (N - 0) = 2 * 2 ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
      show 2 ^ (N - 0) * εN = _
      rw [hp]; ring
    rw [this]; linarith
  have hε0pos : 0 < ε 0 := lt_of_lt_of_le hεNpos (hεk 0)
  have hCpos : 0 < C := by linarith
  set b := Real.log (C / ε 0) / Real.log 2 with hb
  have hb1 : -1 ≤ b := by
    rw [hb, le_div_iff₀ hlog2]
    have : 1 / 2 < C / ε 0 := by rw [lt_div_iff₀ hε0pos]; linarith
    have h2 := Real.log_lt_log (by norm_num) this
    rw [one_div, Real.log_inv] at h2; linarith
  -- term bound
  have hterm : ∀ k ∈ Icc 1 N, (ε k + ε (k - 1)) * Real.sqrt (Real.log
      (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧ ∀ f ∈ F, ∃ g ∈ C, ∀ i, |f i - g i| ≤ ε k} : ℕ) / n)
      ≤ 12 * s * L * R * t * Real.sqrt (k + b) := by
    intro k hk
    rw [mem_Icc] at hk
    have hkpos : 0 < ε k := lt_of_lt_of_le hεNpos (hεk k)
    have he1 : ε (k - 1) = 2 * ε k := by
      have hp : (2:ℝ) ^ (N - (k - 1)) = 2 * 2 ^ (N - k) := by rw [← pow_succ']; congr 1; omega
      show 2 ^ (N - (k - 1)) * εN = 2 * (2 ^ (N - k) * εN)
      rw [hp]; ring
    have he0 : ε 0 = 2 ^ k * ε k := by
      have hp : (2:ℝ) ^ (N - 0) = 2 ^ k * 2 ^ (N - k) := by rw [← pow_add]; congr 1; omega
      show 2 ^ (N - 0) * εN = 2 ^ k * (2 ^ (N - k) * εN)
      rw [hp]; ring
    have hlogk : Real.log (C / ε k) = Real.log 2 * (k + b) := by
      have : C / ε k = (C / ε 0) * 2 ^ k := by rw [he0]; field_simp
      rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow, hb]
      field_simp; ring
    have hl := hlog (ε k) (lt_of_lt_of_le hεN4 (hεk k))
    set Nc := Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
      ∀ f ∈ F, ∃ g ∈ C, ∀ i, |f i - g i| ≤ ε k} : ℕ)
    have hnpos : (0 : ℝ) < n := by linarith
    have h2 : Nc / n ≤ (4 * s * L * R / ε k) ^ 2 * Real.log (C / ε k) := by
      rw [div_le_iff₀ hnpos]
      have : (4 * s * L * R / ε k) ^ 2 * Real.log (C / ε k) * n =
          16 * n * c * L ^ 2 * R ^ 2 / ε k ^ 2 * Real.log (C / ε k) := by
        rw [← hs2]; field_simp; ring
      rw [this]; exact hl
    have h3 : Real.sqrt (Nc / n) ≤ (4 * s * L * R / ε k) * (t * Real.sqrt (k + b)) := by
      refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hlogk,
        Real.sqrt_mul hlog2.le]
    rw [he1]
    calc (ε k + 2 * ε k) * Real.sqrt (Nc / n) ≤ (ε k + 2 * ε k) *
          ((4 * s * L * R / ε k) * (t * Real.sqrt (k + b))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 12 * s * L * R * t * Real.sqrt (k + b) := by field_simp; ring
  have hsum := sum_le_sum hterm
  rw [← mul_sum] at hsum
  have htele := tele_sum b hb1 N
  set x := (N + 1 + b : ℝ) with hx
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hxlog : x = Real.logb 2 (2 * C / εN) := by
    have : 2 * C / εN = (C / ε 0) * 2 ^ (N + 1) := by
      simp only [ε, Nat.sub_zero]; field_simp; ring
    rw [this, Real.logb, Real.log_mul (by positivity) (by positivity), Real.log_pow, hx, hb]
    push_cast; field_simp; ring
  have hargle : 2 * C / εN ≤ B * n * s / R := by
    have e : 2 * C / εN = (Real.exp 1 / (4 * t)) * (B * n * s / R) := by
      rw [hC, hεN, ← hs2]; field_simp; ring
    have ht8 : (0.83 : ℝ) ≤ t := by
      rw [ht]; apply Real.le_sqrt_of_sq_le; norm_num; linarith
    have he : Real.exp 1 / (4 * t) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      have := Real.exp_one_lt_d9; linarith
    rw [e]
    calc Real.exp 1 / (4 * t) * (B * n * s / R) ≤ 1 * (B * n * s / R) :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ = B * n * s / R := one_mul _
  have hxle : x ≤ Real.logb 2 (B * n * s / R) := by
    rw [hxlog]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity) hargle
  have hg : x * Real.sqrt x ≤ Real.logb 2 (B * n * s / R) ^ (3 / 2 : ℝ) := by
    rw [← rpow_32 x hx0]; exact Real.rpow_le_rpow hx0 hxle (by norm_num)
  have hpos : 0 ≤ 12 * s * L * R * t := by positivity
  calc 2 * ∑ k ∈ Icc 1 N, (ε k + ε (k - 1)) * Real.sqrt (Real.log
        (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧ ∀ f ∈ F, ∃ g ∈ C, ∀ i, |f i - g i| ≤ ε k} : ℕ) / n) + εN
      ≤ 2 * (12 * s * L * R * t * (2 / 3 * (x * Real.sqrt x))) + εN := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left htele hpos)
    _ = εN * (1 + x * Real.sqrt x) := by rw [hεN]; ring
    _ ≤ εN * (1 + Real.logb 2 (B * n * s / R) ^ (3 / 2 : ℝ)) := by gcongr
