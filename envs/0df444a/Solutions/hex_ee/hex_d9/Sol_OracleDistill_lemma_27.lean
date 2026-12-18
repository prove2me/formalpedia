-- Prove2me | solution 1 for OracleDistill.lemma_27
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:34:28.821494+00:00
-- url     : https://prove2.me/submissions/4ac20dc0-db3c-4eab-8d54-550e437bf723

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L27

open Real

lemma choose_step (n k r : ℕ) (hk : k + 1 ≤ r) (hr : 2 * r ≤ n) :
    (n.choose k : ℝ) ≤ ((r : ℝ) / ((n : ℝ) - r + 1)) * n.choose (k + 1) := by
  have h1 := Nat.choose_succ_right_eq n k
  have hnk : k < n := by omega
  have h1' : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = n.choose k * ((n : ℝ) - k) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h1
    push_cast [Nat.cast_sub hnk.le] at this
    linarith
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
  have hpos : (0 : ℝ) < (n : ℝ) - r + 1 := by linarith
  have hnk' : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hnk
    linarith
  have hc : (0 : ℝ) ≤ n.choose (k + 1) := by positivity
  have hkr : ((k : ℝ) + 1) ≤ r := by exact_mod_cast hk
  have key : ((k : ℝ) + 1) * ((n : ℝ) - r + 1) ≤ r * ((n : ℝ) - k) := by nlinarith
  have h2 : (n.choose k : ℝ) * ((n : ℝ) - r + 1) * ((n : ℝ) - k) ≤
      r * n.choose (k + 1) * ((n : ℝ) - k) := by
    calc (n.choose k : ℝ) * ((n : ℝ) - r + 1) * ((n : ℝ) - k)
        = (n.choose k * ((n : ℝ) - k)) * ((n : ℝ) - r + 1) := by ring
      _ = n.choose (k + 1) * (((k : ℝ) + 1) * ((n : ℝ) - r + 1)) := by rw [← h1']; ring
      _ ≤ n.choose (k + 1) * (r * ((n : ℝ) - k)) := mul_le_mul_of_nonneg_left key hc
      _ = _ := by ring
  have h3 : (n.choose k : ℝ) * ((n : ℝ) - r + 1) ≤ r * n.choose (k + 1) :=
    le_of_mul_le_mul_right h2 hnk'
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact h3

lemma choose_geom (n r : ℕ) (hr : 2 * r ≤ n) :
    ∀ i, i ≤ r → (n.choose (r - i) : ℝ) ≤ ((r : ℝ) / ((n : ℝ) - r + 1)) ^ i * n.choose r := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h := choose_step n (r - (i + 1)) r (by omega) hr
    rw [show r - (i + 1) + 1 = r - i by omega] at h
    have hq : (0 : ℝ) ≤ (r : ℝ) / ((n : ℝ) - r + 1) := by
      have hrn : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
      apply div_nonneg (by positivity); linarith
    calc (n.choose (r - (i + 1)) : ℝ) ≤ ((r : ℝ) / ((n : ℝ) - r + 1)) * n.choose (r - i) := h
      _ ≤ ((r : ℝ) / ((n : ℝ) - r + 1)) * (((r : ℝ) / ((n : ℝ) - r + 1)) ^ i * n.choose r) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hq
      _ = _ := by ring

lemma part1 (n r : ℕ) (hr1 : 1 ≤ r) (hr : 2 * r ≤ n) :
    (n.choose r : ℝ) ≤ Mr n r ∧
      (Mr n r : ℝ) ≤ ((n : ℝ) - r + 1) / ((n : ℝ) - 2 * r + 1) * n.choose r := by
  have hrn : (2 * r : ℝ) ≤ n := by exact_mod_cast hr
  constructor
  · unfold Mr
    push_cast
    exact Finset.single_le_sum (f := fun j => (n.choose j : ℝ)) (fun j _ => by positivity)
      (Finset.self_mem_range_succ r)
  · set q : ℝ := (r : ℝ) / ((n : ℝ) - r + 1) with hq
    have hpos : (0 : ℝ) < (n : ℝ) - r + 1 := by linarith
    have hpos2 : (0 : ℝ) < (n : ℝ) - 2 * r + 1 := by linarith
    have hq0 : 0 ≤ q := div_nonneg (by positivity) hpos.le
    have hq1 : q < 1 := by
      rw [hq, div_lt_one hpos]; linarith
    have hsum : (Mr n r : ℝ) = ∑ i ∈ Finset.range (r + 1), (n.choose (r - i) : ℝ) := by
      unfold Mr
      push_cast
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      congr 2
    rw [hsum]
    have hb : ∑ i ∈ Finset.range (r + 1), (n.choose (r - i) : ℝ) ≤
        ∑ i ∈ Finset.range (r + 1), q ^ i * n.choose r := by
      apply Finset.sum_le_sum
      intro i hi
      exact choose_geom n r hr i (by simp at hi; omega)
    have h1q : 0 < 1 - q := by linarith
    have hg : ∑ i ∈ Finset.range (r + 1), q ^ i ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq1.ne]
      have e : (q ^ (r + 1) - 1) / (q - 1) = (1 - q ^ (r + 1)) / (1 - q) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [e]
      apply div_le_div_of_nonneg_right _ h1q.le
      have := pow_nonneg hq0 (r + 1)
      linarith
    have hinv : 1 / (1 - q) = ((n : ℝ) - r + 1) / ((n : ℝ) - 2 * r + 1) := by
      rw [hq]
      field_simp
      ring
    calc ∑ i ∈ Finset.range (r + 1), (n.choose (r - i) : ℝ)
        ≤ ∑ i ∈ Finset.range (r + 1), q ^ i * n.choose r := hb
      _ = (∑ i ∈ Finset.range (r + 1), q ^ i) * n.choose r := by rw [Finset.sum_mul]
      _ ≤ (1 / (1 - q)) * n.choose r := mul_le_mul_of_nonneg_right hg (by positivity)
      _ = _ := by rw [hinv]

lemma part2 (r : ℕ) (hr : 1 ≤ r) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    c₁ * (n : ℝ) ^ r ≤ Mr n r ∧ (Mr n r : ℝ) ≤ c₂ * (n : ℝ) ^ r := by
  refine ⟨1 / (2 ^ r * (r.factorial : ℝ)), r + 1, by positivity, by positivity, 2 * r,
    fun n hn => ⟨?_, ?_⟩⟩
  · have h1 := (part1 n r hr hn).1
    have h2 : ((n + 1 - r : ℕ) : ℝ) ^ r / (r.factorial : ℝ) ≤ n.choose r :=
      Nat.pow_le_choose r n
    have h3 : (n : ℝ) / 2 ≤ ((n + 1 - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have : (2 * r : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h4 : ((n : ℝ) / 2) ^ r ≤ ((n + 1 - r : ℕ) : ℝ) ^ r := pow_le_pow_left₀ (by positivity) h3 r
    calc 1 / (2 ^ r * (r.factorial : ℝ)) * (n : ℝ) ^ r = ((n : ℝ) / 2) ^ r / r.factorial := by
          rw [div_pow]; field_simp
      _ ≤ ((n + 1 - r : ℕ) : ℝ) ^ r / r.factorial :=
          div_le_div_of_nonneg_right h4 (by positivity)
      _ ≤ n.choose r := h2
      _ ≤ Mr n r := h1
  · unfold Mr
    push_cast
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    calc ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) ≤ ∑ j ∈ Finset.range (r + 1), (n : ℝ) ^ r := by
          apply Finset.sum_le_sum
          intro j hj
          have e1 : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
          have e2 : (n : ℝ) ^ j ≤ (n : ℝ) ^ r :=
            pow_le_pow_right₀ hn1 (by simp at hj; omega)
          linarith
      _ = ((r : ℝ) + 1) * (n : ℝ) ^ r := by simp

lemma Mr_upper (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    (Mr n r : ℝ) ≤ Real.exp r * ((n : ℝ) / r) ^ r := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set t : ℝ := (r : ℝ) / n with ht
  have ht0 : 0 < t := div_pos hr0 hn
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hn]; exact_mod_cast hrn
  have hsum : (Mr n r : ℝ) * t ^ r ≤ (1 + t) ^ n := by
    unfold Mr
    push_cast
    rw [Finset.sum_mul]
    have hb : (1 + t) ^ n = ∑ j ∈ Finset.range (n + 1), t ^ j * (n.choose j : ℝ) := by
      rw [add_comm, add_pow]
      apply Finset.sum_congr rfl
      intro j _
      rw [one_pow, mul_one]
    rw [hb]
    calc ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * t ^ r
        ≤ ∑ j ∈ Finset.range (r + 1), t ^ j * (n.choose j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have : t ^ r ≤ t ^ j := pow_le_pow_of_le_one ht0.le ht1 (by simp at hj; omega)
          have hc : (0 : ℝ) ≤ n.choose j := by positivity
          nlinarith
      _ ≤ ∑ j ∈ Finset.range (n + 1), t ^ j * (n.choose j : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_subset_range.mpr (by omega)
          · intro j _ _; positivity
  have hexp : (1 + t) ^ n ≤ Real.exp r := by
    have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc (1 + t) ^ n ≤ Real.exp t ^ n := pow_le_pow_left₀ (by linarith) h1 n
      _ = Real.exp (n * t) := by rw [Real.exp_nat_mul]
      _ = Real.exp r := by rw [ht]; field_simp
  have htr : 0 < t ^ r := pow_pos ht0 r
  have : (Mr n r : ℝ) ≤ Real.exp r / t ^ r := by
    rw [le_div_iff₀ htr]; linarith
  calc (Mr n r : ℝ) ≤ Real.exp r / t ^ r := this
    _ = Real.exp r * ((n : ℝ) / r) ^ r := by
      rw [ht, div_pow, div_pow]; field_simp

lemma Mr_lower (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    (((n : ℝ) - r) / r) ^ r ≤ Mr n r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h2 : ((n + 1 - r : ℕ) : ℝ) ^ r / (r.factorial : ℝ) ≤ n.choose r :=
    Nat.pow_le_choose r n
  have hf : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have h3 : (n : ℝ) - r ≤ ((n + 1 - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hnr : (0 : ℝ) ≤ (n : ℝ) - r := by
    have : (r : ℝ) ≤ n := by exact_mod_cast hrn
    linarith
  have hc : (n.choose r : ℝ) ≤ Mr n r := by
    unfold Mr; push_cast
    exact Finset.single_le_sum (f := fun j => (n.choose j : ℝ)) (fun j _ => by positivity)
      (Finset.self_mem_range_succ r)
  calc (((n : ℝ) - r) / r) ^ r = ((n : ℝ) - r) ^ r / (r : ℝ) ^ r := by rw [div_pow]
    _ ≤ ((n + 1 - r : ℕ) : ℝ) ^ r / (r : ℝ) ^ r :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hnr h3 r) (by positivity)
    _ ≤ ((n + 1 - r : ℕ) : ℝ) ^ r / (r.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    _ ≤ n.choose r := h2
    _ ≤ Mr n r := hc

lemma part3 (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hrn : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (Mr n (r n)) / ((r n : ℝ) * Real.log ((n : ℝ) / r n)))
      atTop (𝓝 1) := by
  have hev1 : ∀ᶠ n in atTop, 1 ≤ r n := hr.eventually_ge_atTop 1
  have hev2 : ∀ᶠ n in atTop, (r n : ℝ) / n < 1 / 2 :=
    hrn.eventually (eventually_lt_nhds (by norm_num))
  have hev3 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hpos : ∀ᶠ n in atTop, 0 < (r n : ℝ) / n := by
    filter_upwards [hev1, hev3] with n h1 h3
    have : (0 : ℝ) < r n := by exact_mod_cast (by omega : 0 < r n)
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hu : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrn, hpos⟩
  have hx : Tendsto (fun n : ℕ => (n : ℝ) / r n) atTop atTop := by
    have := tendsto_inv_nhdsGT_zero.comp hu
    refine this.congr ?_
    intro n
    simp [Function.comp, inv_div]
  have hlx : Tendsto (fun n : ℕ => Real.log ((n : ℝ) / r n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hx
  have hup : Tendsto (fun n : ℕ => 1 + 1 / Real.log ((n : ℝ) / r n)) atTop (𝓝 1) := by
    have := tendsto_inv_atTop_zero.comp hlx
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add this
    simpa [Function.comp] using h2
  have hlow : Tendsto (fun n : ℕ => 1 + Real.log (1 - (r n : ℝ) / n) / Real.log ((n : ℝ) / r n))
      atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 1 - (r n : ℝ) / n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrn
    have h1 : Tendsto (fun n : ℕ => Real.log (1 - (r n : ℝ) / n)) atTop (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
      rw [Real.log_one] at this
      exact this
    have h3 := h1.div_atTop hlx
    have h4 := (tendsto_const_nhds (x := (1 : ℝ))).add h3
    simpa using h4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards [hev1, hev2, hev3] with n h1 h2 h3
    have hr0 : (0 : ℝ) < r n := by exact_mod_cast (by omega : 0 < r n)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hrn' : (r n : ℝ) < n / 2 := by
      rw [div_lt_iff₀ hn0] at h2; linarith
    have hrle : r n ≤ n := by
      have : (r n : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hx2 : 2 < (n : ℝ) / r n := by rw [lt_div_iff₀ hr0]; linarith
    have hlogx : 0 < Real.log ((n : ℝ) / r n) := Real.log_pos (by linarith)
    have hu1 : 0 < 1 - (r n : ℝ) / n := by linarith
    have hML := Mr_lower n (r n) h1 hrle
    have hbase : 0 < ((n : ℝ) - r n) / r n := by apply div_pos _ hr0; linarith
    have heq : ((n : ℝ) - r n) / r n = ((n : ℝ) / r n) * (1 - (r n : ℝ) / n) := by
      field_simp
    have key : (r n : ℝ) * (Real.log ((n : ℝ) / r n) + Real.log (1 - (r n : ℝ) / n)) ≤
        Real.log (Mr n (r n)) := by
      have := Real.log_le_log (pow_pos hbase _) hML
      rw [Real.log_pow, heq, Real.log_mul (by positivity) hu1.ne'] at this
      exact this
    calc 1 + Real.log (1 - (r n : ℝ) / n) / Real.log ((n : ℝ) / r n)
        = ((r n : ℝ) * (Real.log ((n : ℝ) / r n) + Real.log (1 - (r n : ℝ) / n))) /
            ((r n : ℝ) * Real.log ((n : ℝ) / r n)) := by
          field_simp
      _ ≤ _ := div_le_div_of_nonneg_right key (by positivity)
  · filter_upwards [hev1, hev2, hev3] with n h1 h2 h3
    have hr0 : (0 : ℝ) < r n := by exact_mod_cast (by omega : 0 < r n)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hrn' : (r n : ℝ) < n / 2 := by
      rw [div_lt_iff₀ hn0] at h2; linarith
    have hrle : r n ≤ n := by
      have : (r n : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hx2 : 2 < (n : ℝ) / r n := by rw [lt_div_iff₀ hr0]; linarith
    have hlogx : 0 < Real.log ((n : ℝ) / r n) := Real.log_pos (by linarith)
    have hMU := Mr_upper n (r n) h1 hrle
    have hMpos : (0 : ℝ) < Mr n (r n) := by
      have := Mr_lower n (r n) h1 hrle
      have hb : 0 < ((n : ℝ) - r n) / r n := by apply div_pos _ hr0; linarith
      linarith [pow_pos hb (r n)]
    have key : Real.log (Mr n (r n)) ≤ (r n : ℝ) + (r n : ℝ) * Real.log ((n : ℝ) / r n) := by
      have := Real.log_le_log hMpos hMU
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at this
      exact this
    calc Real.log (Mr n (r n)) / ((r n : ℝ) * Real.log ((n : ℝ) / r n))
        ≤ ((r n : ℝ) + (r n : ℝ) * Real.log ((n : ℝ) / r n)) /
            ((r n : ℝ) * Real.log ((n : ℝ) / r n)) := div_le_div_of_nonneg_right key (by positivity)
      _ = 1 + 1 / Real.log ((n : ℝ) / r n) := by field_simp; ring

lemma fact_upper (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Nat.sub_add_cancel hn] at h
  rw [Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpos : 0 < Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  rw [div_le_iff₀ hpos] at h
  have hs : Real.sqrt (2 * n) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) n
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  calc (n.factorial : ℝ) ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n) := h
    _ = Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
      rw [hs]; field_simp

/-- `n^n/(k^k m^m)` with `m = n − k`. -/
noncomputable def Bq (n k : ℕ) : ℝ := (n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))

lemma Bq_pos (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) : 0 < Bq n k := by
  unfold Bq
  have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  positivity

lemma choose_lower (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    (Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2) *
      Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) * Bq n k ≤ n.choose k := by
  have hm : 1 ≤ n - k := by omega
  set m := n - k with hmdef
  have hnkm : n = k + m := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Nat.cast_choose ℝ hkn.le, ← hmdef]
  have hL := Stirling.le_factorial_stirling n
  have hUk := fact_upper k hk
  have hUm := fact_upper m hm
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hmf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [le_div_iff₀ (by positivity)]
  have e1 : (Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2) *
      Real.sqrt ((n : ℝ) / ((k : ℝ) * (m : ℝ))) * Bq n k *
      ((Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) *
        (Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m)) =
      Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by
    unfold Bq
    rw [← hmdef]
    have hsq : Real.sqrt ((n : ℝ) / ((k : ℝ) * (m : ℝ))) * (Real.sqrt k * Real.sqrt m) =
        Real.sqrt n := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have hs2 : Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
      Real.sqrt_mul (by positivity) n
    have he : Real.exp 1 ^ n = Real.exp 1 ^ k * Real.exp 1 ^ m := by rw [hnkm, pow_add]
    rw [hs2, div_pow, div_pow, div_pow, he]
    have hE : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    field_simp
    rw [← hsq]
    ring
  calc (Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2) *
      Real.sqrt ((n : ℝ) / ((k : ℝ) * (m : ℝ))) * Bq n k * ((k.factorial : ℝ) * m.factorial)
      ≤ (Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2) *
        Real.sqrt ((n : ℝ) / ((k : ℝ) * (m : ℝ))) * Bq n k *
        ((Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) *
          (Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m)) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul hUk hUm (by positivity) (by positivity))
        have := Bq_pos n k hk hkn
        positivity
    _ = Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := e1
    _ ≤ n.factorial := hL

lemma choose_upper (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    (n.choose k : ℝ) ≤ (Real.exp 1 / (2 * Real.pi)) *
      Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) * Bq n k := by
  have hm : 1 ≤ n - k := by omega
  set m := n - k with hmdef
  have hnkm : n = k + m := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Nat.cast_choose ℝ hkn.le, ← hmdef]
  have hU := fact_upper n (by omega)
  have hLk := Stirling.le_factorial_stirling k
  have hLm := Stirling.le_factorial_stirling m
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hmf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ (by positivity)]
  have e1 : (Real.exp 1 / (2 * Real.pi)) *
      Real.sqrt ((n : ℝ) / ((k : ℝ) * (m : ℝ))) * Bq n k *
      ((Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) *
        (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m)) =
      Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
    unfold Bq
    rw [← hmdef]
    have hsq : Real.sqrt ((n : ℝ) / ((k : ℝ) * (m : ℝ))) * (Real.sqrt k * Real.sqrt m) =
        Real.sqrt n := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have hsk : Real.sqrt (2 * Real.pi * k) = Real.sqrt (2 * Real.pi) * Real.sqrt k :=
      Real.sqrt_mul (by positivity) k
    have hsm : Real.sqrt (2 * Real.pi * m) = Real.sqrt (2 * Real.pi) * Real.sqrt m :=
      Real.sqrt_mul (by positivity) m
    have hpi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have he : Real.exp 1 ^ n = Real.exp 1 ^ k * Real.exp 1 ^ m := by rw [hnkm, pow_add]
    rw [hsk, hsm, div_pow, div_pow, div_pow, he]
    have hE : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hP : (0 : ℝ) < Real.pi := Real.pi_pos
    field_simp
    rw [← hsq, Real.sq_sqrt (by positivity)]
    ring
  calc (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := hU
    _ = (Real.exp 1 / (2 * Real.pi)) *
      Real.sqrt ((n : ℝ) / ((k : ℝ) * (m : ℝ))) * Bq n k *
      ((Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) *
        (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m)) := e1.symm
    _ ≤ (Real.exp 1 / (2 * Real.pi)) *
      Real.sqrt ((n : ℝ) / ((k : ℝ) * (m : ℝ))) * Bq n k * ((k.factorial : ℝ) * m.factorial) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul hLk hLm (by positivity) (by positivity))
        have := Bq_pos n k hk hkn
        positivity

lemma Bq_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    Bq n k = (2 : ℝ) ^ ((n : ℝ) * H2 ((k : ℝ) / n)) := by
  have hpos := Bq_pos n k hk hkn
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hpos]
  congr 1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hkm : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hkn.le]
  unfold Bq H2 Real.binEntropy
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  have h1 : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by rw [hkm]; field_simp
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [h1, inv_div, inv_div, Real.log_div hn0.ne' hk0.ne', Real.log_div hn0.ne' hm0.ne']
  field_simp
  rw [hkm]
  push_cast [Nat.cast_sub hkn.le]
  ring

lemma H2_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) : H2 x ≤ H2 y := by
  unfold H2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hl2.le
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by linarith⟩ ⟨by linarith, by linarith⟩ hxy

lemma H2_lip {α x : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) (hx1 : α / 2 ≤ x) (hx2 : x ≤ α) :
    H2 α - H2 x ≤ (Real.log (2 / α) / Real.log 2) * (α - x) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : ContinuousOn (fun y => Real.binEntropy y / Real.log 2) (Set.Icc (α / 2) α) :=
    (Real.binEntropy_continuous.div_const _).continuousOn
  have hdiff : DifferentiableOn ℝ (fun y => Real.binEntropy y / Real.log 2)
      (interior (Set.Icc (α / 2) α)) := by
    intro y hy
    rw [interior_Icc] at hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have hy1 : y ≠ 1 := by linarith [hy.2]
    exact ((Real.differentiableAt_binEntropy hy0 hy1).div_const _).differentiableWithinAt
  have hder : ∀ y ∈ interior (Set.Icc (α / 2) α),
      deriv (fun y => Real.binEntropy y / Real.log 2) y ≤ Real.log (2 / α) / Real.log 2 := by
    intro y hy
    rw [interior_Icc] at hy
    rw [deriv_div_const, Real.deriv_binEntropy]
    apply div_le_div_of_nonneg_right _ hl2.le
    have hy0 : 0 < y := by linarith [hy.1]
    have h1 : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith [hy.2]) (by linarith)
    have h2 : Real.log (α / 2) ≤ Real.log y := Real.log_le_log (by positivity) hy.1.le
    have h3 : Real.log (2 / α) = -Real.log (α / 2) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have key := (convex_Icc (α / 2) α).image_sub_le_mul_sub_of_deriv_le hcont hdiff hder x
    ⟨hx1, hx2⟩ α ⟨by linarith, le_refl α⟩ hx2
  exact key

lemma part4 (α : ℝ) (hα0 : 0 < α) (hα : α < 1 / 2) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c₁ * (2 : ℝ) ^ ((n : ℝ) * H2 α) / Real.sqrt n ≤ Mr n (Nat.floor (α * n)) ∧
      (Mr n (Nat.floor (α * n)) : ℝ) ≤ c₂ * (2 : ℝ) ^ ((n : ℝ) * H2 α) / Real.sqrt n := by
  set L := Real.log (2 / α) / Real.log 2 with hL
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL0 : 0 ≤ L := by
    apply div_nonneg _ hl2.le
    apply Real.log_nonneg
    rw [le_div_iff₀ hα0]; linarith
  have h12 : 0 < 1 - 2 * α := by linarith
  have h1α : 0 < 1 - α := by linarith
  refine ⟨Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt α * (2 : ℝ) ^ L),
    (2 / (1 - 2 * α)) * (Real.exp 1 / (2 * Real.pi)) * Real.sqrt (2 / (α * (1 - α))),
    by positivity, by positivity, ⌈2 / α⌉₊ + 1, fun n hn => ?_⟩
  have hn' : (2 / α) < n := by
    have h1 := Nat.le_ceil (2 / α)
    have h2 : ((⌈2 / α⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn'
  have hαn : 2 < α * n := by
    rw [div_lt_iff₀ hα0] at hn'; linarith
  set k := Nat.floor (α * n) with hk
  have hk_le : (k : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have hk_gt : α * n - 1 < k := Nat.sub_one_lt_floor _
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < k := by linarith
    exact_mod_cast this.le
  have hk2 : α * n / 2 ≤ (k : ℝ) := by linarith
  have h2k : 2 * k ≤ n := by
    have : (2 * k : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hkn : k < n := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hmcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hkn.le]
  have hm_low : (1 - α) * n ≤ ((n - k : ℕ) : ℝ) := by rw [hmcast]; nlinarith
  have hm_up : ((n - k : ℕ) : ℝ) ≤ n := by rw [hmcast]; linarith
  have hm0 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  set S := Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) with hS
  have hS_low : 1 / (Real.sqrt α * Real.sqrt n) ≤ S := by
    have e : 1 / (Real.sqrt α * Real.sqrt n) = Real.sqrt (1 / (α * n)) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul hα0.le]
    rw [e, hS]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ α * n * n := mul_le_mul hk_le hm_up hm0.le (by positivity)
    nlinarith
  have hS_up : S ≤ Real.sqrt (2 / (α * (1 - α))) / Real.sqrt n := by
    have e : Real.sqrt (2 / (α * (1 - α))) / Real.sqrt n =
        Real.sqrt (2 / (α * (1 - α)) / n) := by
      rw [Real.sqrt_div' _ hn0.le]
    rw [e, hS]
    apply Real.sqrt_le_sqrt
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : α * n / 2 * ((1 - α) * n) ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) :=
      mul_le_mul hk2 hm_low (by positivity) hk0.le
    nlinarith
  -- the entropy factor
  have hx1 : α / 2 ≤ (k : ℝ) / n := by rw [le_div_iff₀ hn0]; linarith
  have hx2 : (k : ℝ) / n ≤ α := by rw [div_le_iff₀ hn0]; linarith
  have hBq := Bq_eq n k hk1 hkn
  have hE_up : (2 : ℝ) ^ ((n : ℝ) * H2 ((k : ℝ) / n)) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 α) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hn0.le
    exact H2_mono (by positivity) hx2 hα.le
  have hE_low : (2 : ℝ) ^ ((n : ℝ) * H2 α) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ ((n : ℝ) * H2 ((k : ℝ) / n)) := by
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hlip := H2_lip hα0 hα hx1 hx2
    have hnx : (n : ℝ) * (α - (k : ℝ) / n) ≤ 1 := by
      have : (n : ℝ) * (α - (k : ℝ) / n) = α * n - k := by field_simp
      rw [this]; linarith
    have hnx0 : 0 ≤ α - (k : ℝ) / n := by linarith
    have : (n : ℝ) * (H2 α - H2 ((k : ℝ) / n)) ≤ L := by
      calc (n : ℝ) * (H2 α - H2 ((k : ℝ) / n)) ≤ (n : ℝ) * (L * (α - (k : ℝ) / n)) :=
            mul_le_mul_of_nonneg_left hlip hn0.le
        _ = L * ((n : ℝ) * (α - (k : ℝ) / n)) := by ring
        _ ≤ L * 1 := mul_le_mul_of_nonneg_left hnx hL0
        _ = L := mul_one L
    nlinarith
  have hP := Real.pi_pos
  constructor
  · have hcl := choose_lower n k hk1 hkn
    have hMr := (part1 n k hk1 h2k).1
    rw [← hS, hBq] at hcl
    have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hE2 : (2 : ℝ) ^ ((n : ℝ) * H2 α) / (2 : ℝ) ^ L ≤ (2 : ℝ) ^ ((n : ℝ) * H2 ((k : ℝ) / n)) := by
      rw [div_le_iff₀ h2L]; linarith
    calc Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt α * (2 : ℝ) ^ L) *
          (2 : ℝ) ^ ((n : ℝ) * H2 α) / Real.sqrt n
        = (Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2) * (1 / (Real.sqrt α * Real.sqrt n)) *
            ((2 : ℝ) ^ ((n : ℝ) * H2 α) / (2 : ℝ) ^ L) := by
          field_simp
      _ ≤ (Real.sqrt (2 * Real.pi) / Real.exp 1 ^ 2) * S *
            (2 : ℝ) ^ ((n : ℝ) * H2 ((k : ℝ) / n)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hS_low (by positivity)) hE2
            (by positivity) (by positivity)
      _ ≤ n.choose k := hcl
      _ ≤ Mr n k := hMr
  · have hcu := choose_upper n k hk1 hkn
    have hMr := (part1 n k hk1 h2k).2
    rw [← hS, hBq] at hcu
    have hrat : ((n : ℝ) - k + 1) / ((n : ℝ) - 2 * k + 1) ≤ 2 / (1 - 2 * α) := by
      have hd : 0 < (n : ℝ) - 2 * k + 1 := by
        have : (2 * k : ℝ) ≤ n := by exact_mod_cast h2k
        linarith
      rw [div_le_div_iff₀ hd h12]
      nlinarith
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    calc (Mr n k : ℝ) ≤ ((n : ℝ) - k + 1) / ((n : ℝ) - 2 * k + 1) * n.choose k := hMr
      _ ≤ (2 / (1 - 2 * α)) * ((Real.exp 1 / (2 * Real.pi)) * S *
            (2 : ℝ) ^ ((n : ℝ) * H2 ((k : ℝ) / n))) := by
          apply mul_le_mul hrat hcu (by positivity) (by positivity)
      _ ≤ (2 / (1 - 2 * α)) * ((Real.exp 1 / (2 * Real.pi)) *
            (Real.sqrt (2 / (α * (1 - α))) / Real.sqrt n) * (2 : ℝ) ^ ((n : ℝ) * H2 α)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul (mul_le_mul_of_nonneg_left hS_up (by positivity)) hE_up
            (by positivity) (by positivity)
      _ = (2 / (1 - 2 * α)) * (Real.exp 1 / (2 * Real.pi)) * Real.sqrt (2 / (α * (1 - α))) *
            (2 : ℝ) ^ ((n : ℝ) * H2 α) / Real.sqrt n := by ring

end L27

/-- **Lemma 27** (Asymptotics of `M_r`; arXiv:2609.31596v1, Lemma 27, p. 69). Let
`M_r = ∑_{j=0}^r C(n,j)` with `1 ≤ r ≤ n/2`. Then `C(n,r) ≤ M_r ≤ ((n−r+1)/(n−2r+1)) C(n,r)` (D24),
and consequently `M_r = Θ(n^r)` for `r` a constant; `M_r = (n/r)^{(1+o(1))r}` for `r = ω(1)` and
`r = o(n)`; `M_r = Θ(2^{nH(α)}/√n)` for `r = ⌊αn⌋` with constant `α ∈ (0, 1/2)` (D25), where the
implicit constants depend only on `r` in the first case and only on `α` in the third.
Encoding: `Θ` as explicit two-sided constants for all large `n`; the middle regime as
`ln M_r / (r ln(n/r)) → 1` along every sequence `r(n) → ∞` with `r(n)/n → 0`. -/
theorem solution :
    (∀ n r : ℕ, 1 ≤ r → 2 * r ≤ n →
      (n.choose r : ℝ) ≤ Mr n r ∧
        (Mr n r : ℝ) ≤ ((n : ℝ) - r + 1) / ((n : ℝ) - 2 * r + 1) * n.choose r) ∧
    (∀ r : ℕ, 1 ≤ r → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c₁ * (n : ℝ) ^ r ≤ Mr n r ∧ (Mr n r : ℝ) ≤ c₂ * (n : ℝ) ^ r) ∧
    (∀ r : ℕ → ℕ, Tendsto r atTop atTop →
      Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Real.log (Mr n (r n)) / ((r n : ℝ) * Real.log ((n : ℝ) / r n)))
        atTop (𝓝 1)) ∧
    (∀ α : ℝ, 0 < α → α < 1 / 2 → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c₁ * (2 : ℝ) ^ ((n : ℝ) * H2 α) / Real.sqrt n ≤ Mr n (Nat.floor (α * n)) ∧
      (Mr n (Nat.floor (α * n)) : ℝ) ≤ c₂ * (2 : ℝ) ^ ((n : ℝ) * H2 α) / Real.sqrt n) :=
  ⟨fun n r hr h2 => L27.part1 n r hr h2, fun r hr => L27.part2 r hr,
    fun r hr hrn => L27.part3 r hr hrn, fun α h0 h1 => L27.part4 α h0 h1⟩
