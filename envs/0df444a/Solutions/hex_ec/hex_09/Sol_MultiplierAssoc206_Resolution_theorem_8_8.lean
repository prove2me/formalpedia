-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.theorem_8_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:58.585158+00:00
-- url     : https://prove2.me/submissions/4c6d3487-dfa1-42c3-835b-0f8da9c5d360

import Theorems.hex_e7.hex_da.Thm_MultiplierAssoc206_Resolution_theorem_5_4
import Theorems.hex_ce.hex_81.Thm_MultiplierAssoc206_Resolution_theorem_5_6
import Theorems.hex_10.hex_41.Thm_MultiplierAssoc206_Resolution_lemma_7_3
import Theorems.hex_30.hex_40.Thm_MultiplierAssoc206_Resolution_lemma_8_7
import Theorems.hex_b3.hex_9b.Thm_MultiplierAssoc206_Resolution_Infra_assoc_refutable

open MultiplierAssoc206.Resolution
open Classical

namespace MainGlue88

/-- `(n / log n)^(1/4)` tends to infinity. -/
lemma t_large (T : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T ≤ ((n : ℝ) / Real.log n) ^ ((1 : ℝ) / 4) := by
  set T' : ℝ := max T 1 with hT'
  have hT'1 : 1 ≤ T' := le_max_right _ _
  refine ⟨⌈(2 * T' ^ 4) ^ 2⌉₊ + 3, fun n hn => ?_⟩
  have hn3 : (3 : ℝ) ≤ n := by
    have : (3 : ℕ) ≤ n := by omega
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog : Real.log n ≤ Real.sqrt n * 2 := by
    have h := Real.log_le_rpow_div (x := (n : ℝ)) hnpos.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]
    have : (n : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2) = (n : ℝ) ^ ((1 : ℝ) / 2) * 2 := by ring
    linarith
  have hsq : 2 * T' ^ 4 ≤ Real.sqrt n := by
    have h1 : (2 * T' ^ 4) ^ 2 ≤ (n : ℝ) := by
      have h2 : ((⌈(2 * T' ^ 4) ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by
        have : ⌈(2 * T' ^ 4) ^ 2⌉₊ ≤ n := by omega
        exact_mod_cast this
      exact (Nat.le_ceil _).trans h2
    rw [show (2 * T' ^ 4) = Real.sqrt ((2 * T' ^ 4) ^ 2) by
      rw [Real.sqrt_sq]; positivity]
    exact Real.sqrt_le_sqrt h1
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hratio : T' ^ 4 ≤ (n : ℝ) / Real.log n := by
    rw [le_div_iff₀ hlogpos]
    have hnsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hnpos.le).symm
    calc T' ^ 4 * Real.log n ≤ T' ^ 4 * (Real.sqrt n * 2) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (2 * T' ^ 4) * Real.sqrt n := by ring
      _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right hsq hsqpos.le
      _ = n := hnsq.symm
  have h4 : T' = (T' ^ 4) ^ ((1 : ℝ) / 4) := by
    rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    rw [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)]
  calc T ≤ T' := le_max_left _ _
    _ = (T' ^ 4) ^ ((1 : ℝ) / 4) := h4
    _ ≤ ((n : ℝ) / Real.log n) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hratio (by norm_num)

/-- The core consequence of the children: for `m` large and `n ≥ n₀(m)`,
`2^(c₆ m) ≤ Cst · size_Res(Assoc_n)`. -/
lemma core (Mul : (n : ℕ) → MulEncoding n) (hMul : StripLocal Mul) :
    ∃ (c₆ : ℝ), 0 < c₆ ∧ ∃ (Cst : ℕ) (M0 : ℕ) (C₃ : ℝ) (n₀ : ℕ → ℕ),
      (∀ m, (n₀ m : ℝ) ≤ C₃ * (m : ℝ) ^ 4 * Real.log ((m : ℝ) + 1)) ∧
      ∀ m n : ℕ, M0 ≤ m → n₀ m ≤ n →
        (2 : ℝ) ^ (c₆ * m) ≤ (Cst : ℝ) * (sizeRes (Assoc Mul n) : ℝ) := by
  obtain ⟨Δ, Γ, ε, hΓ, hε, m₄, h54⟩ := theorem_5_4
  obtain ⟨c₆, hc₆, m₆, h56⟩ := theorem_5_6 Δ Γ ε hΓ hε
  obtain ⟨C₃, h73⟩ := lemma_7_3
  obtain ⟨Cst, h87⟩ := lemma_8_7 Mul hMul Δ
  choose n₀ hn₀ hIM using h73
  refine ⟨c₆, hc₆, Cst, max (max m₄ m₆) (⌈1 / ε⌉₊ + 1), C₃, n₀, hn₀, ?_⟩
  intro m n hm hn
  have hm4 : m₄ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm6 : m₆ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hmε : ⌈1 / ε⌉₊ + 1 ≤ m := le_trans (le_max_right _ _) hm
  have hεm : 1 ≤ ε * m := by
    have h1 : 1 / ε ≤ (m : ℝ) := by
      have : ((⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ m)
      exact (Nat.le_ceil _).trans this
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨E, hdeg, hexp, hmatch⟩ := h54 m hm4
  have hNI : NoIsolated E := by
    intro w
    cases w with
    | inl u =>
      have h := hexp {u} (by simpa using hεm)
      simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h
      have hb : (boundary E {u}).Nonempty := by
        rw [← Finset.card_pos]
        have : (0 : ℝ) < (boundary E {u}).card := by linarith
        exact_mod_cast this
      obtain ⟨v, hv⟩ := hb
      simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hv
      have hamem : a ∈ ({a} : Finset (Fin (m + 1))) := Finset.mem_singleton_self a
      rw [← ha] at hamem
      simp only [Finset.mem_filter, Finset.mem_singleton] at hamem
      obtain ⟨hau, huv⟩ := hamem
      subst hau
      exact ⟨⟨(a, v), huv⟩, by
        rw [MultiplierAssoc206.Resolution.star, Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩⟩
    | inr v =>
      obtain ⟨M, hM, hcov⟩ := hmatch
      obtain ⟨hME, -⟩ := hM
      obtain ⟨e, he, hev⟩ := hcov v
      exact ⟨⟨e, hME he⟩, by
        rw [MultiplierAssoc206.Resolution.star, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hev⟩⟩
  obtain ⟨IM⟩ := hIM m (Fin (m + 1)) (Fin m) (by simp) (by simp) E
  -- an optimal refutation of Assoc_n
  have hne : {s : ℕ | ∃ π, IsRefutation (Assoc Mul n) π ∧ π.length = s}.Nonempty := by
    obtain ⟨π, hπ⟩ := Infra.assoc_refutable Mul hMul.1 n
    exact ⟨π.length, π, hπ, rfl⟩
  obtain ⟨π, hπ, hlen⟩ := Nat.sInf_mem hne
  obtain ⟨π', hπ', hlen'⟩ :=
    h87 m (Fin (m + 1)) (Fin m) (by simp) (by simp) E hdeg hNI (n₀ m) IM n hn π hπ
  have hspm : sizeRes (SPM E) ≤ π'.length := Nat.sInf_le ⟨π', hπ', rfl⟩
  have h56' := h56 m hm6 (Fin (m + 1)) (Fin m) (by simp) (by simp) E hdeg hexp hmatch
  have hsz : sizeRes (Assoc Mul n) = π.length := hlen.symm
  calc (2 : ℝ) ^ (c₆ * m) ≤ (sizeRes (SPM E) : ℝ) := h56'
    _ ≤ (π'.length : ℝ) := by exact_mod_cast hspm
    _ ≤ (Cst : ℝ) * π.length := by exact_mod_cast hlen'
    _ = (Cst : ℝ) * (sizeRes (Assoc Mul n) : ℝ) := by rw [hsz]

end MainGlue88

open MainGlue88 in
theorem solution (Mul : (n : ℕ) → MulEncoding n) (hMul : StripLocal Mul) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (2 : ℝ) ^ (c * ((n : ℝ) / Real.log n) ^ ((1 : ℝ) / 4)) ≤ (sizeRes (Assoc Mul n) : ℝ) := by
  obtain ⟨c₆, hc₆, Cst, M0, C₃, n₀, hn₀, hcore⟩ := core Mul hMul
  set A : ℝ := max C₃ 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  set c₀ : ℝ := 1 / (A + 1) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  have hc₀le : c₀ ≤ 1 := by rw [hc₀, div_le_one (by linarith)]; linarith
  have hAc : A * c₀ ^ 4 ≤ 1 := by
    have h1 : c₀ ^ 4 ≤ c₀ := by
      calc c₀ ^ 4 = c₀ * c₀ ^ 3 := by ring
        _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hc₀pos.le hc₀le) hc₀pos.le
        _ = c₀ := mul_one _
    have h2 : A * c₀ = A / (A + 1) := by rw [hc₀]; ring
    have h3 : A / (A + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc A * c₀ ^ 4 ≤ A * c₀ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ 1 := by rw [h2]; exact h3
  set K : ℝ := max (Cst : ℝ) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  set c : ℝ := c₆ * c₀ / 2 with hc
  have hcpos : 0 < c := by positivity
  -- thresholds on t = (n / log n)^(1/4)
  obtain ⟨N1, hN1⟩ := t_large ((M0 + 1) / c₀)
  obtain ⟨N2, hN2⟩ := t_large ((Real.logb 2 K + c₆) / c)
  refine ⟨c, hcpos, max (max N1 N2) 3, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  set t : ℝ := ((n : ℝ) / Real.log n) ^ ((1 : ℝ) / 4) with ht
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  have hq : 0 ≤ (n : ℝ) / Real.log n := div_nonneg (by linarith) hlogpos.le
  have ht0 : 0 ≤ t := Real.rpow_nonneg hq _
  have ht4 : t ^ 4 = (n : ℝ) / Real.log n := by
    rw [ht, show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hq (by norm_num)
  set m : ℕ := ⌊c₀ * t⌋₊ with hm
  have hmle : (m : ℝ) ≤ c₀ * t := Nat.floor_le (by positivity)
  have hmge : c₀ * t - 1 ≤ m := by
    have := Nat.lt_floor_add_one (c₀ * t); rw [← hm] at this; linarith
  -- m is large
  have hM0 : M0 ≤ m := by
    have h1 : (M0 + 1) / c₀ ≤ t := hN1 n hn1
    have h2 : (M0 : ℝ) + 1 ≤ c₀ * t := by
      rw [div_le_iff₀ hc₀pos] at h1; linarith
    have : (M0 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  -- n₀ m ≤ n
  have hnn : n₀ m ≤ n := by
    have hlogm : Real.log ((m : ℝ) + 1) ≤ Real.log n := by
      apply Real.log_le_log (by positivity)
      -- m ≤ t ≤ n^(1/4)... simpler: m^4 ≤ n / log n ≤ n
      have hm4 : (m : ℝ) ^ 4 ≤ (n : ℝ) / Real.log n := by
        calc (m : ℝ) ^ 4 ≤ (c₀ * t) ^ 4 := pow_le_pow_left₀ (by positivity) hmle 4
          _ = c₀ ^ 4 * t ^ 4 := by ring
          _ ≤ 1 * t ^ 4 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact pow_le_one₀ hc₀pos.le hc₀le
          _ = (n : ℝ) / Real.log n := by rw [one_mul, ht4]
      have hlog1 : 1 ≤ Real.log n := by
        have h3 : Real.exp 1 ≤ (n : ℝ) := by
          have := Real.exp_one_lt_d9; linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) h3
      have hdiv : (n : ℝ) / Real.log n ≤ n := div_le_self (by linarith) hlog1
      have hmn : (m : ℝ) ^ 4 ≤ n := hm4.trans hdiv
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · have : (m : ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
        linarith
      · have h2r : (2 : ℝ) ≤ m := by exact_mod_cast h2
        have h8 : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h2r 3
        have : (m : ℝ) ^ 4 = (m : ℝ) * (m : ℝ) ^ 3 := by ring
        nlinarith
    have h1 : (n₀ m : ℝ) ≤ A * (m : ℝ) ^ 4 * Real.log ((m : ℝ) + 1) := by
      have hpos : 0 ≤ (m : ℝ) ^ 4 * Real.log ((m : ℝ) + 1) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]))
      calc (n₀ m : ℝ) ≤ C₃ * (m : ℝ) ^ 4 * Real.log ((m : ℝ) + 1) := hn₀ m
        _ = C₃ * ((m : ℝ) ^ 4 * Real.log ((m : ℝ) + 1)) := by ring
        _ ≤ A * ((m : ℝ) ^ 4 * Real.log ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
        _ = A * (m : ℝ) ^ 4 * Real.log ((m : ℝ) + 1) := by ring
    have h2 : A * (m : ℝ) ^ 4 * Real.log ((m : ℝ) + 1) ≤ n := by
      have hm4 : (m : ℝ) ^ 4 ≤ c₀ ^ 4 * ((n : ℝ) / Real.log n) := by
        calc (m : ℝ) ^ 4 ≤ (c₀ * t) ^ 4 := pow_le_pow_left₀ (by positivity) hmle 4
          _ = c₀ ^ 4 * t ^ 4 := by ring
          _ = c₀ ^ 4 * ((n : ℝ) / Real.log n) := by rw [ht4]
      have hlm0 : 0 ≤ Real.log ((m : ℝ) + 1) :=
        Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      calc A * (m : ℝ) ^ 4 * Real.log ((m : ℝ) + 1)
          ≤ A * (c₀ ^ 4 * ((n : ℝ) / Real.log n)) * Real.log n := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hm4 (by linarith)) hlogm hlm0
            positivity
        _ = (A * c₀ ^ 4) * n := by field_simp
        _ ≤ 1 * n := mul_le_mul_of_nonneg_right hAc (by linarith)
        _ = n := one_mul _
    have : (n₀ m : ℝ) ≤ n := h1.trans h2
    exact_mod_cast this
  have hmain := hcore m n hM0 hnn
  -- final estimate
  have hsz0 : 0 ≤ (sizeRes (Assoc Mul n) : ℝ) := Nat.cast_nonneg _
  have hCK : (Cst : ℝ) * (sizeRes (Assoc Mul n) : ℝ) ≤ K * (sizeRes (Assoc Mul n) : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hsz0
  have ht2 : (Real.logb 2 K + c₆) / c ≤ t := hN2 n hn2
  have hct : Real.logb 2 K + c₆ ≤ c * t := by rw [div_le_iff₀ hcpos] at ht2; linarith
  -- 2^(c t) * K ≤ 2^(c₆ m)
  have hexp : c * t + Real.logb 2 K ≤ c₆ * m := by
    have h1 : c₆ * (c₀ * t - 1) ≤ c₆ * m := mul_le_mul_of_nonneg_left hmge hc₆.le
    have h2 : c₆ * (c₀ * t - 1) = 2 * (c * t) - c₆ := by rw [hc]; ring
    linarith
  have hKpos : 0 < K := by linarith
  have h2K : (2 : ℝ) ^ (Real.logb 2 K) = K := Real.rpow_logb (by norm_num) (by norm_num) hKpos
  have hpow : (2 : ℝ) ^ (c * t) * K ≤ (2 : ℝ) ^ (c₆ * m) := by
    calc (2 : ℝ) ^ (c * t) * K = (2 : ℝ) ^ (c * t) * (2 : ℝ) ^ (Real.logb 2 K) := by rw [h2K]
      _ = (2 : ℝ) ^ (c * t + Real.logb 2 K) := (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (c₆ * m) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hfin : (2 : ℝ) ^ (c * t) * K ≤ K * (sizeRes (Assoc Mul n) : ℝ) :=
    hpow.trans (hmain.trans hCK)
  have : (2 : ℝ) ^ (c * t) ≤ (sizeRes (Assoc Mul n) : ℝ) := by
    have h := hfin
    rw [mul_comm K] at h
    exact le_of_mul_le_mul_right h hKpos
  simpa [ht] using this
