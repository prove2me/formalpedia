-- Prove2me | solution 1 for Helfgott.norm_S_sub_coprime_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-11T08:25:57.126351+00:00
-- url     : https://prove2.me/submissions/9014376f-00f5-4b4d-9d9d-a7261755befe

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
import Definitions.hex_e4.hex_43.Def_Helfgott_cP_book
open MeasureTheory Set
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

open Helfgott (coprimePart cP)
open TernaryGoldbach.Helfgott (etaPlus S summable_etaPlus)
open TernaryGoldbach (e expTsum)

-- summable_cP / S_etaPlus_eq_expTsum（ArcChars 30-33，cP 已 open）
theorem summable_cP {x : ℝ} (hx : 0 < x) : Summable fun n => ‖cP x n‖ := by
  simpa [cP] using summable_etaPlus hx

theorem S_etaPlus_eq_expTsum (x α : ℝ) : S etaPlus x α = expTsum (cP x) α := rfl

theorem norm_mul_e (z : ℂ) (t : ℝ) : ‖z * TernaryGoldbach.e t‖ = ‖z‖ := by
  rw [norm_mul, TernaryGoldbach.norm_e, mul_one]

theorem exp_ge_taylor {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i / i.factorial ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx n

theorem exp_nat_ge (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

theorem exp_split_ge (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (2.7182818283 : ℝ) ^ k * ∑ i ∈ Finset.range n, u ^ i / i.factorial ≤ Real.exp (k + u) := by
  rw [Real.exp_add]
  exact mul_le_mul (exp_nat_ge k) (exp_ge_taylor hu n) (Finset.sum_nonneg fun i _ => by positivity)
    (Real.exp_pos _).le

theorem log_3e5_le : Real.log 300000 ≤ 12.62 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := exp_split_ge 12 (u := 0.62) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h ⊢; linarith

/-- `t e^{-ct}` is decreasing for `t ≥ 1/c`. -/

theorem cube_mul_exp_le' (t : ℝ) (ht : 0 ≤ t) :
    t ^ 3 * Real.exp (-t / 2) ≤ 384 * Real.exp (-t / 4) := by
  have h := Real.pow_div_factorial_le_exp (x := t / 4) (by positivity) 3
  norm_num [Nat.factorial] at h
  have e1 : Real.exp (-t / 4) = Real.exp (t / 4) * Real.exp (-t / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1]
  have := Real.exp_pos (-t / 2)
  nlinarith

theorem tsum_exp_neg_quarter_le : ∑' n : ℕ, Real.exp (-(n : ℝ) / 4) ≤ 5 := by
  have h := tsum_geometric_of_lt_one (r := Real.exp (-1 / 4)) (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by norm_num))
  have e : ∀ n : ℕ, Real.exp (-(n : ℝ) / 4) = Real.exp (-1 / 4) ^ n := fun n => by
    rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [e, h]
  have : Real.exp (-1 / 4) ≤ 0.8 := by
    have := Real.add_one_le_exp (1 / 4)
    have h2 : Real.exp (-1 / 4) = (Real.exp (1 / 4))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [h2, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem summable_exp_neg_quarter : Summable fun n : ℕ => Real.exp (-(n : ℝ) / 4) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 0 (show (0:ℝ) < 1 / 4 by norm_num)
  refine h.congr fun n => ?_
  simp only [pow_zero, one_mul]; ring_nf

/-- **The terms with `(n, q) > 1`**: for `x ≥ 10⁴` and `x² ≤ 2^K`,
`Σ_{(n,q)>1} Λ(n) |η₊(n/x)| ≤ 1.94 K log q + 1`. -/

theorem sqrt_x_ge {x : ℝ} (hx : 4.9e26 ≤ x) : 2.2135e13 ≤ √x :=
  Real.le_sqrt_of_sq_le (by nlinarith)

/-- A `K` with `x² ≤ 2^K` and `1.94 K log(3·10⁵) + 1 ≤ 10⁻¹⁵ x`. -/

theorem exists_K {x : ℝ} (hx : 4.9e26 ≤ x) :
    ∃ K : ℕ, x ^ 2 ≤ 2 ^ K ∧ 1.94 * K * Real.log 300000 + 1 ≤ 1e-15 * x := by
  have hx0 : 0 < x := by linarith
  set s := √(√x) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs4 : s ^ 4 = x := by
    rw [hs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hx0.le]
  have hsge : 4.7e6 ≤ s := by
    by_contra h; push Not at h
    have : s ^ 4 < (4.7e6) ^ 4 := pow_lt_pow_left₀ h hs0 (by norm_num)
    rw [hs4] at this; norm_num at this; linarith
  have hlogx : Real.log x ≤ 4 * s := by
    rw [← hs4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    push_cast; linarith
  have hlog2 : 0.693 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog3 := log_3e5_le
  have hlogxnn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set L := Real.logb 2 (x ^ 2)
  have hL : L = 2 * Real.log x / Real.log 2 := by
    simp only [L, Real.logb, Real.log_pow]; push_cast; ring
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  refine ⟨⌈L⌉₊, ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ L = x ^ 2 := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    calc x ^ 2 = (2 : ℝ) ^ L := h1.symm
      _ ≤ (2 : ℝ) ^ (⌈L⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil L)
      _ = 2 ^ ⌈L⌉₊ := Real.rpow_natCast 2 _
  · have hK : (⌈L⌉₊ : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL0).le
    have hL' : L ≤ 11.55 * s := by
      rw [hL, div_le_iff₀ (by linarith)]; nlinarith
    have hK0 : (0 : ℝ) ≤ ⌈L⌉₊ := Nat.cast_nonneg _
    have hl3 : 0 ≤ Real.log 300000 := Real.log_nonneg (by norm_num)
    have h1 : 1.94 * (⌈L⌉₊ : ℝ) * Real.log 300000 ≤ 1.94 * (11.55 * s + 1) * 12.62 := by
      have := mul_le_mul (show 1.94 * (⌈L⌉₊ : ℝ) ≤ 1.94 * (11.55 * s + 1) by linarith) hlog3 hl3
        (by positivity)
      linarith
    have hs3 : (4.7e6 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hsge 3
    have : 1e-15 * x = 1e-15 * (s * s ^ 3) := by rw [← hs4]; ring
    rw [this]
    nlinarith

theorem sum_noncoprime_etaPlus_le {x : ℝ} (hx : 1e4 ≤ x) {q K : ℕ} (hq : 1 ≤ q)
    (hK : x ^ 2 ≤ 2 ^ K) :
    ∑' n, ‖cP x n - coprimePart q (cP x) n‖ ≤ 1.94 * K * Real.log q + 1 := by
  have hx0 : 0 < x := by linarith
  set g : ℕ → ℝ := fun n => ‖cP x n - coprimePart q (cP x) n‖ with hg
  set g₁ : ℕ → ℝ := fun n => if n ∈ (q ^ K).divisors then 1.94 * Λ n else 0
  set g₂ : ℕ → ℝ := fun n => 3.15 * 384 / x * Real.exp (-(n : ℝ) / 4)
  have hs₁ : Summable g₁ := summable_of_ne_finset_zero (s := (q ^ K).divisors)
    (fun n hn => by simp only [g₁, hn, ite_false])
  have hs₂ : Summable g₂ := summable_exp_neg_quarter.mul_left _
  have hpt : ∀ n, g n ≤ g₁ n + g₂ n := by
    intro n
    have hg2 : 0 ≤ g₂ n := by positivity
    have hg1 : 0 ≤ g₁ n := by
      simp only [g₁]; split_ifs
      · exact mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    by_cases hc : Nat.Coprime n q
    · have : g n = 0 := by
        simp only [hg, coprimePart]; rw [if_pos hc, sub_self, norm_zero]
      rw [this]; linarith
    have hgn : g n = Λ n * |etaPlus (n / x)| := by
      simp only [hg, coprimePart, hc, ite_false, sub_zero, cP, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hgn]
    by_cases hΛ : Λ n = 0
    · rw [hΛ, zero_mul]; linarith
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hΛ
      · exact h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    by_cases hny : (n : ℝ) ≤ x ^ 2
    · obtain ⟨p, k, hp, hk, rfl⟩ :=
        (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      have hpq : p ∣ q := by
        by_contra h
        exact hc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
      have hkK : k ≤ K := by
        have h1 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num)
          (by exact_mod_cast hp.two_le) k
        have h2 : (2 : ℝ) ^ k ≤ 2 ^ K := by push_cast at hny; linarith
        exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 h2
      have hdvd : p ^ k ∣ q ^ K := (pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hkK)
      have hmem : p ^ k ∈ (q ^ K).divisors :=
        Nat.mem_divisors.2 ⟨hdvd, pow_ne_zero _ (by omega)⟩
      have : g₁ (p ^ k) = 1.94 * Λ (p ^ k) := by simp only [g₁, hmem, ite_true]
      rw [this]
      have := TernaryGoldbach.Helfgott.abs_etaPlus_le_A (t := ((p ^ k : ℕ) : ℝ) / x) (by positivity)
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := p ^ k)]
    · push Not at hny
      have hu : 0 ≤ (n : ℝ) / x := by positivity
      have h1 : |etaPlus (n / x)| ≤ 3.15 * ((n / x) * Real.exp (-((n : ℝ) / x) ^ 2 / 2)) := by
        have := TernaryGoldbach.MajorArcs.abs_etaPlus_le_gauss ((n : ℝ) / x)
        have hnn : 0 ≤ (n : ℝ) / x * Real.exp (-(1 / 2) * ((n : ℝ) / x) ^ 2) := by positivity
        rw [abs_of_nonneg hnn, show -(1 / 2) * ((n : ℝ) / x) ^ 2 = -((n : ℝ) / x) ^ 2 / 2
          by ring] at this
        exact this
      have hsq : (n : ℝ) ≤ ((n : ℝ) / x) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
      have h2 : Real.exp (-((n : ℝ) / x) ^ 2 / 2) ≤ Real.exp (-(n : ℝ) / 2) :=
        Real.exp_le_exp.2 (by linarith)
      have hΛn : Λ n ≤ n := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self hn0.le)
      have h3 := cube_mul_exp_le' n hn0.le
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      calc Λ n * |etaPlus (n / x)| ≤ n * (3.15 * ((n / x) * Real.exp (-(n : ℝ) / 2))) := by
            refine mul_le_mul hΛn (h1.trans ?_) (abs_nonneg _) hn0.le
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu) (by norm_num)
        _ = 3.15 / x * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 2)) := by field_simp
        _ ≤ 3.15 / x * ((n : ℝ) ^ 3 * Real.exp (-(n : ℝ) / 2)) := by
            gcongr
            nlinarith
        _ ≤ 3.15 / x * (384 * Real.exp (-(n : ℝ) / 4)) := by gcongr
        _ = g₂ n := by simp only [g₂]; ring
        _ ≤ g₁ n + g₂ n := by linarith
  have hs : Summable g := (hs₁.add hs₂).of_nonneg_of_le (fun n => norm_nonneg _) hpt
  calc ∑' n, g n ≤ ∑' n, (g₁ n + g₂ n) := Summable.tsum_le_tsum hpt hs (hs₁.add hs₂)
    _ = ∑' n, g₁ n + ∑' n, g₂ n := hs₁.tsum_add hs₂
    _ ≤ 1.94 * K * Real.log q + 1 := by
        have e1 : ∑' n, g₁ n = 1.94 * (K * Real.log q) := by
          rw [tsum_eq_sum (s := (q ^ K).divisors) (fun n hn => by simp only [g₁, hn, ite_false])]
          rw [Finset.sum_congr rfl (g := fun n => 1.94 * Λ n) (fun n hn => by simp only [g₁, hn, ite_true]),
            ← Finset.mul_sum, ArithmeticFunction.vonMangoldt_sum]
          push_cast; rw [Real.log_pow]
        have e2 : ∑' n, g₂ n ≤ 1 := by
          simp only [g₂]
          rw [tsum_mul_left]
          have hsum := tsum_exp_neg_quarter_le
          have h0 : 0 ≤ ∑' n : ℕ, Real.exp (-(n : ℝ) / 4) := tsum_nonneg fun n => (Real.exp_pos _).le
          have : 3.15 * 384 / x ≤ 3.15 * 384 / 1e4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
          nlinarith
        linarith

/-! ## Bombieri's identity: the principal and non-principal parts -/

theorem coprime_split {x : ℝ} (hx : 4.9e26 ≤ x) {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) :
    ∑' n, ‖cP x n - coprimePart q (cP x) n‖ ≤ 1e-15 * x := by
  obtain ⟨K, hK, hD⟩ := exists_K hx
  refine (sum_noncoprime_etaPlus_le (by linarith) hq1 hK).trans ?_
  have h1 : Real.log q ≤ Real.log 300000 :=
    Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast hq)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  nlinarith

theorem norm_expTsum_le_tsum {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) (α : ℝ) :
    ‖expTsum a α‖ ≤ ∑' n, ‖a n‖ := by
  unfold expTsum
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · exact ha.congr fun n => by rw [norm_mul_e]
  · congr 1; ext n; rw [norm_mul_e]

theorem expTsum_sub {a b : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (α : ℝ) : expTsum (a - b) α = expTsum a α - expTsum b α := by
  unfold expTsum
  have s1 : Summable fun n : ℕ => a n * e (n * α) :=
    Summable.of_norm (ha.congr fun n => by rw [norm_mul_e])
  have s2 : Summable fun n : ℕ => b n * e (n * α) :=
    Summable.of_norm (hb.congr fun n => by rw [norm_mul_e])
  rw [← s1.tsum_sub s2]; congr 1; ext n; simp only [Pi.sub_apply]; ring

/-- **The coprime split**: `Σ_{(n,q)>1} Λ(n)|η₊(n/x)| ≤ 10⁻¹⁵ x` for `q ≤ 3·10⁵`, `x ≥ 4.9·10²⁶`. -/

theorem norm_coprimePart_le (q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ‖coprimePart q c n‖ ≤ ‖c n‖ := by
  unfold coprimePart; split_ifs <;> simp

theorem summable_sub_coprimePart {x : ℝ} (hx : 0 < x) (q : ℕ) :
    Summable fun n => ‖(cP x - coprimePart q (cP x)) n‖ :=
  ((summable_cP hx).add ((summable_cP hx).of_nonneg_of_le (fun _n => norm_nonneg _)
    (norm_coprimePart_le q (cP x)))).of_nonneg_of_le (fun _n => norm_nonneg _)
    fun _n => norm_sub_le _ _

/-- For `ψ` mod `q` and `aₙ` supported on `(n, q) = 1`, `S_ψ = S_{χ}` with `χ` the primitive
character inducing `ψ`. -/

theorem solution {x : ℝ} (hx : 4.9e26 ≤ x) {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 300000)
    (α : ℝ) : ‖S etaPlus x α - expTsum (coprimePart q (cP x)) α‖ ≤ 1e-15 * x := by
  have hx0 : 0 < x := by linarith
  have hc := summable_cP hx0
  have ha : Summable fun n => ‖coprimePart q (cP x) n‖ :=
    hc.of_nonneg_of_le (fun n => norm_nonneg _) (norm_coprimePart_le q (cP x))
  rw [S_etaPlus_eq_expTsum, ← expTsum_sub hc ha]
  exact (norm_expTsum_le_tsum (summable_sub_coprimePart hx0 q) α).trans (coprime_split hx hq1 hq)
