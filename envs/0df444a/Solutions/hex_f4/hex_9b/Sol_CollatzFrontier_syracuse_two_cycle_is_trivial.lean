-- Prove2me | solution 1 for CollatzFrontier.syracuse_two_cycle_is_trivial
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T01:09:55.257154+00:00
-- url     : https://prove2.me/submissions/1687eccf-025e-48bb-bd07-c4992fcd4cdd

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

lemma pm_step_odd (n : ℕ) : Odd (syracuseStep n) := by
  have hnot : ¬ 2 ∣ syracuseStep n := by
    simpa [syracuseStep] using (not_dvd_ordCompl Nat.prime_two (by omega : 3 * n + 1 ≠ 0))
  exact (Nat.not_even_iff_odd).mp (by
    intro he
    rcases he with ⟨r, hr⟩
    apply hnot
    use r
    omega)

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



lemma rc_two_cycle_min_false (m y : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hy : syracuseStep m = y) (hle : m ≤ y) (hback : syracuseStep y = m) : False := by
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * y ≤ 3 * m + 1 := by rw [← hy]; nlinarith
      omega
    omega
  have h2y : 2 * y = 3 * m + 1 := by
    have hmul := pm_mul m
    rw [hv1] at hmul
    norm_num at hmul
    simpa [hy] using hmul
  have hygt : m < y := by nlinarith
  have hv2ge : 2 ≤ (3 * y + 1).factorization 2 := by
    have hyodd' : Odd y := by rw [← hy]; exact pm_step_odd m
    have hv2ge1 : 1 ≤ (3 * y + 1).factorization 2 := pm_fact_ge_one hyodd'
    have hvnot : ¬ (3 * y + 1).factorization 2 = 1 := by
      intro hv2
      have hmul := pm_mul y
      rw [hv2] at hmul
      norm_num at hmul
      have h2m : 2 * m = 3 * y + 1 := by simpa [hback] using hmul
      nlinarith
    omega
  have hmul2 := pm_mul y
  have heq : 9 * m + 5 = 2 ^ ((3 * y + 1).factorization 2 + 1) * m := by
    rw [pow_succ]
    nlinarith [h2y, hmul2]
  have hfac : (3 * y + 1).factorization 2 = 2 ∨ (3 * y + 1).factorization 2 = 3 ∨
      4 ≤ (3 * y + 1).factorization 2 := by omega
  rcases hfac with hv2 | hv2 | hv2
  · rw [hv2] at heq; norm_num at heq; omega
  · rw [hv2] at heq; norm_num at heq; omega
  · have hbig : 32 ≤ 2 ^ ((3 * y + 1).factorization 2 + 1) := by
      have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega : 5 ≤ (3 * y + 1).factorization 2 + 1)
      norm_num at hh ⊢
      exact hh
    nlinarith

theorem solution (m : ℕ) (hm : 0 < m) (hmodd : Odd m) (hcyc : syracuseStep^[2] m = m) : m = 1 := by
  let y := syracuseStep m
  have hyodd : Odd y := pm_step_odd m
  have hypos : 0 < y := by
    have hmul := pm_mul m
    have hne : syracuseStep m ≠ 0 := by
      intro hz
      rw [hz] at hmul
      omega
    have hp : 0 < syracuseStep m := Nat.pos_of_ne_zero hne
    simpa [y] using hp
  have hback : syracuseStep y = m := by simpa [y, Function.iterate_succ_apply'] using hcyc
  by_cases hm1 : m = 1
  · exact hm1
  · by_cases hle : m ≤ y
    · exfalso
      exact rc_two_cycle_min_false m y hm hm1 hmodd rfl hle hback
    · have hygt : y < m := Nat.lt_of_not_ge hle
      have hyback : syracuseStep^[2] y = y := by
        have h3 : syracuseStep^[3] m = y := by
          rw [show (3 : ℕ) = 2 + 1 by norm_num, Function.iterate_succ_apply', hcyc]
        dsimp [y]
        change syracuseStep^[3] m = syracuseStep m
        exact h3
      have hyne1 : y ≠ 1 := by
        intro hy1
        have hstep1 : syracuseStep 1 = 1 := by decide +kernel
        rw [hy1, hstep1] at hback
        omega
      exfalso
      exact rc_two_cycle_min_false y m hypos hyne1 hyodd hback (Nat.le_of_lt hygt) rfl
