-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_min_ge_eight_seventy_one
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T03:09:41.577235+00:00
-- url     : https://prove2.me/submissions/8015f231-e5fe-4955-a24d-24d891bcfd7c

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0


lemma rc_min33 (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 33 ≤ m := by
  have hnot5 : m ≠ 5 := by
    intro hm5
    have hlt : syracuseStep^[1] m < m := by rw [hm5]; decide +kernel
    have hge := hmin 1
    omega
  have hnot3 : m ≠ 3 := by
    intro hm3
    have hlt : syracuseStep^[2] m < m := by rw [hm3]; decide +kernel
    have hge := hmin 2
    omega
  have hnot7 : m ≠ 7 := by
    intro hm7
    have hlt : syracuseStep^[5] m < m := by rw [hm7]; decide +kernel
    have hge := hmin 5
    omega
  have hnot9 : m ≠ 9 := by
    intro hm9
    have hlt : syracuseStep^[6] m < m := by rw [hm9]; decide +kernel
    have hge := hmin 6
    omega
  have hnot11 : m ≠ 11 := by
    intro hm11
    have hlt : syracuseStep^[4] m < m := by rw [hm11]; decide +kernel
    have hge := hmin 4
    omega
  have hnot13 : m ≠ 13 := by
    intro hm13
    have hlt : syracuseStep^[2] m < m := by rw [hm13]; decide +kernel
    have hge := hmin 2
    omega
  have hnot15 : m ≠ 15 := by
    intro hm15
    have hlt : syracuseStep^[5] m < m := by rw [hm15]; decide +kernel
    have hge := hmin 5
    omega
  have hnot17 : m ≠ 17 := by
    intro hm17
    have hlt : syracuseStep^[3] m < m := by rw [hm17]; decide +kernel
    have hge := hmin 3
    omega
  have hnot19 : m ≠ 19 := by
    intro hm19
    have hlt : syracuseStep^[6] m < m := by rw [hm19]; decide +kernel
    have hge := hmin 6
    omega
  have hnot21 : m ≠ 21 := by
    intro hm21
    have hlt : syracuseStep^[1] m < m := by rw [hm21]; decide +kernel
    have hge := hmin 1
    omega
  have hnot23 : m ≠ 23 := by
    intro hm23
    have hlt : syracuseStep^[4] m < m := by rw [hm23]; decide +kernel
    have hge := hmin 4
    omega
  have hnot25 : m ≠ 25 := by
    intro hm25
    have hlt : syracuseStep^[7] m < m := by rw [hm25]; decide +kernel
    have hge := hmin 7
    omega
  have hnot27 : m ≠ 27 := by
    intro hm27
    have hlt : syracuseStep^[41] m < m := by rw [hm27]; decide +kernel
    have hge := hmin 41
    omega
  have hnot29 : m ≠ 29 := by
    intro hm29
    have hlt : syracuseStep^[5] m < m := by rw [hm29]; decide +kernel
    have hge := hmin 5
    omega
  have hnot31 : m ≠ 31 := by
    intro hm31
    have hlt : syracuseStep^[39] m < m := by rw [hm31]; decide +kernel
    have hge := hmin 39
    omega
  rcases hmodd with ⟨k, hk⟩
  omega

lemma rc_min41X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 41 ≤ m := by
  have h33 : m ≠ 33 := by
    intro hm33
    have hlt : syracuseStep^[8] m < m := by rw [hm33]; decide +kernel
    have hge := hmin 8
    omega
  have h35 : m ≠ 35 := by
    intro hm35
    have hlt : syracuseStep^[3] m < m := by rw [hm35]; decide +kernel
    have hge := hmin 3
    omega
  have h37 : m ≠ 37 := by
    intro hm37
    have hlt : syracuseStep^[6] m < m := by rw [hm37]; decide +kernel
    have hge := hmin 6
    omega
  have h39 : m ≠ 39 := by
    intro hm39
    have hlt : syracuseStep^[11] m < m := by rw [hm39]; decide +kernel
    have hge := hmin 11
    omega
  have hbase : 33 ≤ m := rc_min33 m p hm hmne hmodd hmin
  rcases hmodd with ⟨k, hk⟩
  omega
lemma pm_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma pm_mul (n : ℕ) : 2 ^ (3 * n + 1).factorization 2 * syracuseStep n = 3 * n + 1 := by
  simpa [syracuseStep] using (ordProj_mul_ordCompl_eq_self (3 * n + 1) 2)

lemma m8_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma m8_four_dvd {n : ℕ} (h : 2 ≤ (3 * n + 1).factorization 2) : 4 ∣ 3 * n + 1 := by
  simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mpr h)

lemma m8_fact_eq_one {n : ℕ} (hm : n % 8 = 3 ∨ n % 8 = 7) :
    (3 * n + 1).factorization 2 = 1 := by
  have hodd : Odd n := by
    rcases hm with h | h
    · use (4 * (n / 8) + 1)
      omega
    · use (4 * (n / 8) + 3)
      omega
  have hvge := m8_fact_ge_one hodd
  have hnot4 : ¬ 4 ∣ 3 * n + 1 := by
    intro h4
    have hmod : (3 * n + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    rcases hm with h | h <;> omega
  have hvle : (3 * n + 1).factorization 2 ≤ 1 := by
    by_contra hnot
    have hv2 : 2 ≤ (3 * n + 1).factorization 2 := by omega
    exact hnot4 (m8_four_dvd hv2)
  omega

lemma m8_fact_one_iff (n : ℕ) (hnodd : Odd n) :
    (3 * n + 1).factorization 2 = 1 ↔ (n % 8 = 3 ∨ n % 8 = 7) := by
  constructor
  · intro hv
    have hvge := m8_fact_ge_one hnodd
    have hnot4val : ¬ 2 ≤ (3 * n + 1).factorization 2 := by omega
    have hnot4 : ¬ 4 ∣ 3 * n + 1 := by
      intro h4
      have hv2 : 2 ≤ (3 * n + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h4)
      exact hnot4val hv2
    have hmod : (3 * n + 1) % 4 ≠ 0 := by
      intro hz
      exact hnot4 (Nat.dvd_of_mod_eq_zero hz)
    rcases hnodd with ⟨k, hk⟩
    omega
  · exact m8_fact_eq_one


lemma rc_min43X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 43 ≤ m := by
  have hm41 : 41 ≤ m := rc_min41X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at h ⊢
        exact h
      have hmul := pm_mul m
      have hle : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega

lemma rc_min47X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 47 ≤ m := by
  have h43 : m ≠ 43 := by
    intro hm43
    have hlt : syracuseStep^[9] m < m := by rw [hm43]; decide +kernel
    have hge := hmin 9
    omega
  have hbase : 43 ≤ m := rc_min43X m p hm hmne hmodd hmin
  have hmod4 : m % 4 = 3 := by
    have hv1 : (3 * m + 1).factorization 2 = 1 := by
      have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
      have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
        intro hv2
        have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
          have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
          norm_num at hh ⊢
          exact hh
        have hmul := pm_mul m
        have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
        have hge : m ≤ syracuseStep m := by simpa using hmin 1
        omega
      omega
    have hm8 := (m8_fact_one_iff m hmodd).1 hv1
    rcases hm8 with h3 | h7 <;> omega
  omega


lemma rc_min75X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 75 ≤ m := by
  have hnot47 : m ≠ 47 := by
    intro hmv
    have hlt : syracuseStep^[38] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 38
    omega
  have hnot51 : m ≠ 51 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 7
    omega
  have hnot55 : m ≠ 55 := by
    intro hmv
    have hlt : syracuseStep^[41] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 41
    omega
  have hnot59 : m ≠ 59 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 10
    omega
  have hnot63 : m ≠ 63 := by
    intro hmv
    have hlt : syracuseStep^[39] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 39
    omega
  have hnot67 : m ≠ 67 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 8
    omega
  have hnot71 : m ≠ 71 := by
    intro hmv
    have hlt : syracuseStep^[37] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 37
    omega
  have hbase : 47 ≤ m := rc_min47X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega


lemma rc_min123X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 123 ≤ m := by
  have hnot75 : m ≠ 75 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 3
    omega
  have hnot79 : m ≠ 79 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 11
    omega
  have hnot83 : m ≠ 83 := by
    intro hmv
    have hlt : syracuseStep^[40] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 40
    omega
  have hnot87 : m ≠ 87 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 9
    omega
  have hnot91 : m ≠ 91 := by
    intro hmv
    have hlt : syracuseStep^[33] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 33
    omega
  have hnot95 : m ≠ 95 := by
    intro hmv
    have hlt : syracuseStep^[38] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 38
    omega
  have hnot99 : m ≠ 99 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 7
    omega
  have hnot103 : m ≠ 103 := by
    intro hmv
    have hlt : syracuseStep^[31] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 31
    omega
  have hnot107 : m ≠ 107 := by
    intro hmv
    have hlt : syracuseStep^[36] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 36
    omega
  have hnot111 : m ≠ 111 := by
    intro hmv
    have hlt : syracuseStep^[24] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 24
    omega
  have hnot115 : m ≠ 115 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 10
    omega
  have hnot119 : m ≠ 119 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 10
    omega
  have hbase : 75 ≤ m := rc_min75X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega


lemma rc_min171X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 171 ≤ m := by
  have hnot123 : m ≠ 123 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 15
    omega
  have hnot127 : m ≠ 127 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 15
    omega
  have hnot131 : m ≠ 131 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 8
    omega
  have hnot135 : m ≠ 135 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 13
    omega
  have hnot139 : m ≠ 139 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 13
    omega
  have hnot143 : m ≠ 143 := by
    intro hmv
    have hlt : syracuseStep^[37] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 37
    omega
  have hnot147 : m ≠ 147 := by
    intro hmv
    have hlt : syracuseStep^[42] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 42
    omega
  have hnot151 : m ≠ 151 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 3
    omega
  have hnot155 : m ≠ 155 := by
    intro hmv
    have hlt : syracuseStep^[30] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 30
    omega
  have hnot159 : m ≠ 159 := by
    intro hmv
    have hlt : syracuseStep^[18] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 18
    omega
  have hnot163 : m ≠ 163 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 6
    omega
  have hnot167 : m ≠ 167 := by
    intro hmv
    have hlt : syracuseStep^[23] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 23
    omega
  have hbase : 123 ≤ m := rc_min123X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega


lemma rc_min219X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 219 ≤ m := by
  have hnot171 : m ≠ 171 := by
    intro hmv
    have hlt : syracuseStep^[45] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 45
    omega
  have hnot175 : m ≠ 175 := by
    intro hmv
    have hlt : syracuseStep^[28] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 28
    omega
  have hnot179 : m ≠ 179 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 9
    omega
  have hnot183 : m ≠ 183 := by
    intro hmv
    have hlt : syracuseStep^[33] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 33
    omega
  have hnot187 : m ≠ 187 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 14
    omega
  have hnot191 : m ≠ 191 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 14
    omega
  have hnot195 : m ≠ 195 := by
    intro hmv
    have hlt : syracuseStep^[43] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 43
    omega
  have hnot199 : m ≠ 199 := by
    intro hmv
    have hlt : syracuseStep^[43] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 43
    omega
  have hnot203 : m ≠ 203 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 12
    omega
  have hnot207 : m ≠ 207 := by
    intro hmv
    have hlt : syracuseStep^[31] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 31
    omega
  have hnot211 : m ≠ 211 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 12
    omega
  have hnot215 : m ≠ 215 := by
    intro hmv
    have hlt : syracuseStep^[36] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 36
    omega
  have hbase : 171 ≤ m := rc_min171X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega


lemma rc_min267X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 267 ≤ m := by
  have hnot219 : m ≠ 219 := by
    intro hmv
    have hlt : syracuseStep^[17] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 17
    omega
  have hnot223 : m ≠ 223 := by
    intro hmv
    have hlt : syracuseStep^[24] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 24
    omega
  have hnot227 : m ≠ 227 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 2
    omega
  have hnot231 : m ≠ 231 := by
    intro hmv
    have hlt : syracuseStep^[46] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 46
    omega
  have hnot235 : m ≠ 235 := by
    intro hmv
    have hlt : syracuseStep^[46] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 46
    omega
  have hnot239 : m ≠ 239 := by
    intro hmv
    have hlt : syracuseStep^[17] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 17
    omega
  have hnot243 : m ≠ 243 := by
    intro hmv
    have hlt : syracuseStep^[34] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 34
    omega
  have hnot247 : m ≠ 247 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 15
    omega
  have hnot251 : m ≠ 251 := by
    intro hmv
    have hlt : syracuseStep^[22] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 22
    omega
  have hnot255 : m ≠ 255 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 15
    omega
  have hnot259 : m ≠ 259 := by
    intro hmv
    have hlt : syracuseStep^[44] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 44
    omega
  have hnot263 : m ≠ 263 := by
    intro hmv
    have hlt : syracuseStep^[27] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 27
    omega
  have hbase : 219 ≤ m := rc_min219X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega


theorem solution (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 871 ≤ m := by
  have hnot267 : m ≠ 267 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot271 : m ≠ 271 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot275 : m ≠ 275 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot279 : m ≠ 279 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot283 : m ≠ 283 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot287 : m ≠ 287 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot291 : m ≠ 291 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot295 : m ≠ 295 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot299 : m ≠ 299 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot303 : m ≠ 303 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot307 : m ≠ 307 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot311 : m ≠ 311 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot315 : m ≠ 315 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot319 : m ≠ 319 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot323 : m ≠ 323 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot327 : m ≠ 327 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot331 : m ≠ 331 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot335 : m ≠ 335 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot339 : m ≠ 339 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot343 : m ≠ 343 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot347 : m ≠ 347 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot351 : m ≠ 351 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot355 : m ≠ 355 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot359 : m ≠ 359 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot363 : m ≠ 363 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot367 : m ≠ 367 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot371 : m ≠ 371 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot375 : m ≠ 375 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot379 : m ≠ 379 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot383 : m ≠ 383 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot387 : m ≠ 387 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot391 : m ≠ 391 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot395 : m ≠ 395 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot399 : m ≠ 399 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot403 : m ≠ 403 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot407 : m ≠ 407 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot411 : m ≠ 411 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot415 : m ≠ 415 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot419 : m ≠ 419 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot423 : m ≠ 423 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot427 : m ≠ 427 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot431 : m ≠ 431 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot435 : m ≠ 435 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot439 : m ≠ 439 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot443 : m ≠ 443 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot447 : m ≠ 447 := by
    intro hmv
    have hlt : syracuseStep^[25] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 25)
  have hnot451 : m ≠ 451 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot455 : m ≠ 455 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot459 : m ≠ 459 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot463 : m ≠ 463 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot467 : m ≠ 467 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot471 : m ≠ 471 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot475 : m ≠ 475 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot479 : m ≠ 479 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot483 : m ≠ 483 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot487 : m ≠ 487 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot491 : m ≠ 491 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot495 : m ≠ 495 := by
    intro hmv
    have hlt : syracuseStep^[17] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 17)
  have hnot499 : m ≠ 499 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot503 : m ≠ 503 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot507 : m ≠ 507 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot511 : m ≠ 511 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot515 : m ≠ 515 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot519 : m ≠ 519 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot523 : m ≠ 523 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot527 : m ≠ 527 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot531 : m ≠ 531 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot535 : m ≠ 535 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot539 : m ≠ 539 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot543 : m ≠ 543 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot547 : m ≠ 547 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot551 : m ≠ 551 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot555 : m ≠ 555 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot559 : m ≠ 559 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot563 : m ≠ 563 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot567 : m ≠ 567 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot571 : m ≠ 571 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot575 : m ≠ 575 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot579 : m ≠ 579 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot583 : m ≠ 583 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot587 : m ≠ 587 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot591 : m ≠ 591 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot595 : m ≠ 595 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot599 : m ≠ 599 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot603 : m ≠ 603 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot607 : m ≠ 607 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot611 : m ≠ 611 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot615 : m ≠ 615 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot619 : m ≠ 619 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot623 : m ≠ 623 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot627 : m ≠ 627 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot631 : m ≠ 631 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot635 : m ≠ 635 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot639 : m ≠ 639 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 14)
  have hnot643 : m ≠ 643 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot647 : m ≠ 647 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot651 : m ≠ 651 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot655 : m ≠ 655 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot659 : m ≠ 659 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot663 : m ≠ 663 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot667 : m ≠ 667 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot671 : m ≠ 671 := by
    intro hmv
    have hlt : syracuseStep^[24] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 24)
  have hnot675 : m ≠ 675 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot679 : m ≠ 679 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot683 : m ≠ 683 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot687 : m ≠ 687 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot691 : m ≠ 691 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot695 : m ≠ 695 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot699 : m ≠ 699 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot703 : m ≠ 703 := by
    intro hmv
    have hlt : syracuseStep^[51] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 51)
  have hnot707 : m ≠ 707 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot711 : m ≠ 711 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot715 : m ≠ 715 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot719 : m ≠ 719 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot723 : m ≠ 723 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot727 : m ≠ 727 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot731 : m ≠ 731 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot735 : m ≠ 735 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot739 : m ≠ 739 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot743 : m ≠ 743 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot747 : m ≠ 747 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot751 : m ≠ 751 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot755 : m ≠ 755 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot759 : m ≠ 759 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot763 : m ≠ 763 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot767 : m ≠ 767 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot771 : m ≠ 771 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot775 : m ≠ 775 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot779 : m ≠ 779 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot783 : m ≠ 783 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot787 : m ≠ 787 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot791 : m ≠ 791 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot795 : m ≠ 795 := by
    intro hmv
    have hlt : syracuseStep^[17] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 17)
  have hnot799 : m ≠ 799 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot803 : m ≠ 803 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot807 : m ≠ 807 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot811 : m ≠ 811 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot815 : m ≠ 815 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot819 : m ≠ 819 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot823 : m ≠ 823 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot827 : m ≠ 827 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot831 : m ≠ 831 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot835 : m ≠ 835 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot839 : m ≠ 839 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot843 : m ≠ 843 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot847 : m ≠ 847 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot851 : m ≠ 851 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot855 : m ≠ 855 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot859 : m ≠ 859 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot863 : m ≠ 863 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot867 : m ≠ 867 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hbase : 267 ≤ m := rc_min267X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega
