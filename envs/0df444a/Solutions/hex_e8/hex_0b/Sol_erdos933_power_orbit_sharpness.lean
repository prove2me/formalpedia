-- Prove2me | solution 1 for erdos933_power_orbit_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:47:24.211716+00:00
-- url     : https://prove2.me/submissions/56846208-ee9f-4f78-8541-7b4faa57415c

import Mathlib

open Filter
open scoped Topology

theorem solution : atTop.limsup (fun n : ℕ ↦
      ((((2 ^ padicValNat 2 (n * (n + 1)) * 3 ^ padicValNat 3 (n * (n + 1)) : ℕ) : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) : EReal)) = ⊤ →
  ∀ C N : ℕ, ∃ a b u : ℕ, 0 < u ∧
    ((N ≤ 2 ^ a * u ∧ 3 ^ b ∣ 2 ^ a * u + 1 ∧ C * u * (a + Nat.log 2 u + 1) < 3 ^ b) ∨
     (N ≤ 3 ^ b * u ∧ 2 ^ a ∣ 3 ^ b * u + 1 ∧ C * u * (2 * b + Nat.log 2 u + 1) < 2 ^ a)) := by
  have pow_dvd_split : ∀ {p e n : ℕ}, p.Prime → p ^ e ∣ n * (n + 1) →
      p ^ e ∣ n ∨ p ^ e ∣ n + 1 := by
    intro p e n hp h
    by_cases hpn : p ∣ n
    · left
      have hpn1 : ¬ p ∣ n + 1 := by
        intro h'
        have : p ∣ 1 := (Nat.dvd_add_right hpn).1 h'
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
      exact ((Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn1))).dvd_of_dvd_mul_right h
    · right
      exact ((Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn))).dvd_of_dvd_mul_left h
  intro htop C N
  set f : ℕ → EReal := fun n ↦
    ((((2 ^ padicValNat 2 (n * (n + 1)) * 3 ^ padicValNat 3 (n * (n + 1)) : ℕ) : ℝ) /
      ((n : ℝ) * Real.log (n : ℝ))) : EReal) with hf
  have htop' : limsup f atTop = ⊤ := htop
  set R : ℝ := 5 * (C : ℝ) + 2 with hR
  have hfreq : ∃ᶠ n in atTop, ((R : ℝ) : EReal) < f n :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) (by rw [htop']; exact EReal.coe_lt_top R)
  obtain ⟨n, hRn, hn⟩ := (hfreq.and_eventually (eventually_ge_atTop (N + 3))).exists
  have hn3 : 3 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  -- `1 ≤ log n`
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hden : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos (by positivity) (by linarith)
  set s : ℕ := 2 ^ padicValNat 2 (n * (n + 1)) * 3 ^ padicValNat 3 (n * (n + 1)) with hs
  have hRs : R * (n : ℝ) * Real.log (n : ℝ) < (s : ℝ) := by
    have h' : R < (s : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := EReal.coe_lt_coe_iff.1 hRn
    rw [lt_div_iff₀ hden] at h'
    linarith
  have hCnn : (0 : ℝ) ≤ C := by positivity
  -- `s` exceeds `n + 1`
  have hbig : ((n : ℝ) + 1) < (s : ℝ) := by
    have : 2 * (n : ℝ) ≤ R * (n : ℝ) * Real.log (n : ℝ) := by
      have h2R : (2 : ℝ) ≤ R := by rw [hR]; linarith
      calc 2 * (n : ℝ) = 2 * (n : ℝ) * 1 := by ring
        _ ≤ R * (n : ℝ) * Real.log (n : ℝ) := by gcongr
    linarith
  have hpos : n * (n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have h2 : 2 ^ padicValNat 2 (n * (n + 1)) ∣ n ∨ 2 ^ padicValNat 2 (n * (n + 1)) ∣ n + 1 :=
    pow_dvd_split Nat.prime_two pow_padicValNat_dvd
  have h3 : 3 ^ padicValNat 3 (n * (n + 1)) ∣ n ∨ 3 ^ padicValNat 3 (n * (n + 1)) ∣ n + 1 :=
    pow_dvd_split Nat.prime_three pow_padicValNat_dvd
  have hcop : Nat.Coprime (2 ^ padicValNat 2 (n * (n + 1))) (3 ^ padicValNat 3 (n * (n + 1))) :=
    Nat.Coprime.pow _ _ (by norm_num)
  clear_value s
  generalize padicValNat 2 (n * (n + 1)) = a at h2 h3 hcop hs
  generalize padicValNat 3 (n * (n + 1)) = b at h2 h3 hcop hs
  -- `log` comparison helpers
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hbits : ∀ m : ℕ, 0 < m → m ≤ n → (Nat.log 2 m : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    intro m hm hmn
    have hpow : 2 ^ Nat.log 2 m ≤ n := le_trans (Nat.pow_log_le_self 2 (by omega)) hmn
    have hl : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    nlinarith
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · -- both on `n`: `s ∣ n`, contradiction
    exfalso
    have : s ≤ n := Nat.le_of_dvd hnpos (by rw [hs]; exact hcop.mul_dvd_of_dvd_of_dvd h2 h3)
    have : (s : ℝ) ≤ n := by exact_mod_cast this
    linarith
  · -- `2^k ∣ n`, `3^l ∣ n + 1`
    obtain ⟨u, hu⟩ := h2
    have hu0 : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; simp at hu; omega
      · exact h
    refine ⟨a, b, u, hu0, Or.inl ⟨by rw [← hu]; omega, by rw [← hu]; exact h3, ?_⟩⟩
    -- bit length bound
    have hk : (a : ℝ) + Nat.log 2 u ≤ 2 * Real.log (n : ℝ) := by
      have hpow : 2 ^ (a + Nat.log 2 u) ≤ n := by
        rw [pow_add, hu]
        exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
      have hl : ((a + Nat.log 2 u : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
      push_cast at hl
      nlinarith
    have hsplit : (s : ℝ) = (2 ^ a : ℝ) * (3 ^ b : ℝ) := by
      rw [hs]; push_cast; ring
    have hnu : (n : ℝ) = (2 ^ a : ℝ) * (u : ℝ) := by rw [hu]; push_cast; ring
    have h2pos : (0 : ℝ) < 2 ^ a := by positivity
    have hmain : R * (u : ℝ) * Real.log (n : ℝ) < (3 ^ b : ℝ) := by
      have e : (2 ^ a : ℝ) * (R * (u : ℝ) * Real.log (n : ℝ)) =
          R * (n : ℝ) * Real.log (n : ℝ) := by rw [hnu]; ring
      have : (2 ^ a : ℝ) * (R * (u : ℝ) * Real.log (n : ℝ)) <
          (2 ^ a : ℝ) * (3 ^ b : ℝ) := by rw [e, ← hsplit]; exact hRs
      exact lt_of_mul_lt_mul_left this h2pos.le
    have hureal : (0 : ℝ) ≤ u := by positivity
    have hfin : ((C * u * (a + Nat.log 2 u + 1) : ℕ) : ℝ) <
        ((3 ^ b : ℕ) : ℝ) := by
      push_cast
      calc (C : ℝ) * u * ((a : ℝ) + Nat.log 2 u + 1)
          ≤ (C : ℝ) * u * (5 * Real.log (n : ℝ)) := by gcongr; linarith
        _ ≤ R * (u : ℝ) * Real.log (n : ℝ) := by
            rw [hR]; nlinarith [mul_nonneg hureal (by linarith : (0 : ℝ) ≤ Real.log n)]
        _ < _ := hmain
    exact_mod_cast hfin
  · -- `3^l ∣ n`, `2^k ∣ n + 1`
    obtain ⟨u, hu⟩ := h3
    have hu0 : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; simp at hu; omega
      · exact h
    refine ⟨a, b, u, hu0, Or.inr ⟨by rw [← hu]; omega, by rw [← hu]; exact h2, ?_⟩⟩
    have hb : (b : ℝ) ≤ Real.log (n : ℝ) := by
      have hpow : 3 ^ b ≤ n := by
        rw [hu]; exact Nat.le_mul_of_pos_right _ hu0
      have hl : (b : ℝ) * Real.log 3 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
      nlinarith [Nat.cast_nonneg (α := ℝ) (b)]
    have hL : (Nat.log 2 u : ℝ) ≤ 2 * Real.log (n : ℝ) :=
      hbits u hu0 (by rw [hu]; exact Nat.le_mul_of_pos_left _ (by positivity))
    have hsplit : (s : ℝ) = (3 ^ b : ℝ) * (2 ^ a : ℝ) := by
      rw [hs]; push_cast; ring
    have hnu : (n : ℝ) = (3 ^ b : ℝ) * (u : ℝ) := by rw [hu]; push_cast; ring
    have h3pos : (0 : ℝ) < 3 ^ b := by positivity
    have hmain : R * (u : ℝ) * Real.log (n : ℝ) < (2 ^ a : ℝ) := by
      have e : (3 ^ b : ℝ) * (R * (u : ℝ) * Real.log (n : ℝ)) =
          R * (n : ℝ) * Real.log (n : ℝ) := by rw [hnu]; ring
      have : (3 ^ b : ℝ) * (R * (u : ℝ) * Real.log (n : ℝ)) <
          (3 ^ b : ℝ) * (2 ^ a : ℝ) := by rw [e, ← hsplit]; exact hRs
      exact lt_of_mul_lt_mul_left this h3pos.le
    have hureal : (0 : ℝ) ≤ u := by positivity
    have hfin : ((C * u * (2 * b + Nat.log 2 u + 1) : ℕ) : ℝ) <
        ((2 ^ a : ℕ) : ℝ) := by
      push_cast
      calc (C : ℝ) * u * (2 * (b : ℝ) + Nat.log 2 u + 1)
          ≤ (C : ℝ) * u * (5 * Real.log (n : ℝ)) := by gcongr; linarith
        _ ≤ R * (u : ℝ) * Real.log (n : ℝ) := by
            rw [hR]; nlinarith [mul_nonneg hureal (by linarith : (0 : ℝ) ≤ Real.log n)]
        _ < _ := hmain
    exact_mod_cast hfin
  · -- both on `n + 1`: `s ∣ n + 1`, contradiction
    exfalso
    have : s ≤ n + 1 := Nat.le_of_dvd (by omega) (by rw [hs]; exact hcop.mul_dvd_of_dvd_of_dvd h2 h3)
    have : (s : ℝ) ≤ n + 1 := by exact_mod_cast this
    linarith
