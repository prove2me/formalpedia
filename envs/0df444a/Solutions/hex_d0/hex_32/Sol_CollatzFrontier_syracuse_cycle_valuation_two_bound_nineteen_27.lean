-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_valuation_two_bound_nineteen_27
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T02:51:15.359225+00:00
-- url     : https://prove2.me/submissions/7a56c9a3-b5c6-4892-a3c3-7a61a7cdb8d1

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0



lemma rc_ite_count (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (a b : ℕ) :
    (∏ i ∈ s, if p i then a else b) =
      a ^ (s.filter p).card * b ^ (s.filter (fun i => ¬ p i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      by_cases hp : p i
      · simp [Finset.filter_insert, hi, hp, ih, pow_succ]
        ring
      · simp [Finset.filter_insert, hi, hp, ih, pow_succ]
        ring

lemma pm_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma pm_mul (n : ℕ) : 2 ^ (3 * n + 1).factorization 2 * syracuseStep n = 3 * n + 1 := by
  simpa [syracuseStep] using (ordProj_mul_ordCompl_eq_self (3 * n + 1) 2)

lemma pm_step_odd (n : ℕ) : Odd (syracuseStep n) := by
  have hnot : ¬ 2 ∣ syracuseStep n := by
    simpa [syracuseStep] using (not_dvd_ordCompl Nat.prime_two (by omega : 3 * n + 1 ≠ 0))
  exact (Nat.not_even_iff_odd).mp (by
    intro he
    rcases he with ⟨r, hr⟩
    apply hnot
    use r
    omega)

lemma nondecreasing_valuation (x : ℕ) (hxodd : Odd x) (hx1 : 1 < x)
    (hle : syracuseStep x ≤ x) : 2 ≤ (3 * x + 1).factorization 2 := by
  have hvpos := pm_fact_ge_one hxodd
  by_contra hnot
  have hv1 : (3 * x + 1).factorization 2 = 1 := by omega
  have htwos : 2 * syracuseStep x = 3 * x + 1 := by simpa [hv1] using pm_mul x
  omega

lemma iterate_odd (m i : ℕ) (hmodd : Odd m) : Odd (syracuseStep^[i] m) := by
  induction i with
  | zero => simpa using hmodd
  | succ i ih => simpa [Function.iterate_succ_apply'] using (pm_step_odd (syracuseStep^[i] m))

lemma pred_of_min_valuation (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hpred : syracuseStep^[i] m = m) :
    2 ≤ (3 * syracuseStep^[i - 1] m + 1).factorization 2 := by
  have hmpos : 0 < m := by
    rcases hmodd with ⟨k, hk⟩
    omega
  have hxodd : Odd (syracuseStep^[i - 1] m) := iterate_odd m (i - 1) hmodd
  have hmx : m ≤ syracuseStep^[i - 1] m := hmin (i - 1)
  have hx1 : 1 < syracuseStep^[i - 1] m := by omega
  have hs : syracuseStep^[i] m = syracuseStep (syracuseStep^[i - 1] m) := by
    cases i with
    | zero => omega
    | succ k => simp [Function.iterate_succ_apply']
  have hT : syracuseStep (syracuseStep^[i - 1] m) = m := by
    simpa [hs] using hpred
  have hle : syracuseStep (syracuseStep^[i - 1] m) ≤ syracuseStep^[i - 1] m := by
    rw [hT]
    exact hmin (i - 1)
  exact nondecreasing_valuation (syracuseStep^[i - 1] m) hxodd hx1 hle

lemma pred_of_min_mod_four (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hpred : syracuseStep^[i] m = m) :
    (syracuseStep^[i - 1] m) % 4 = 1 := by
  let x := syracuseStep^[i - 1] m
  have hv : 2 ≤ (3 * x + 1).factorization 2 := by
    dsimp [x]
    exact pred_of_min_valuation m p i hmne hmodd hmin hi hpred
  have h4 : 4 ∣ 3 * x + 1 := by
    simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * x + 1 ≠ 0)).mpr hv)
  have hmod : (3 * x + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have hxodd : Odd x := by
    dsimp [x]
    exact iterate_odd m (i - 1) hmodd
  rcases hxodd with ⟨k, hk⟩
  omega


lemma prod_general (m p : ℕ) :
    (∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) * m =
      2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) * syracuseStep^[p] m := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      rw [pow_add]
      rw [Function.iterate_succ_apply']
      calc
        ((∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) *
              (3 * syracuseStep^[p] m + 1)) * m
            = ((∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) *
                (2 ^ (3 * syracuseStep^[p] m + 1).factorization 2 *
                  syracuseStep (syracuseStep^[p] m))) * m := by
                    exact congrArg (fun t => ((∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) * t) * m)
                      (pm_mul (syracuseStep^[p] m)).symm
        _ = (2 ^ (3 * syracuseStep^[p] m + 1).factorization 2 *
                syracuseStep (syracuseStep^[p] m)) *
                ((∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) * m) := by ring
        _ = (2 ^ (3 * syracuseStep^[p] m + 1).factorization 2 *
                syracuseStep (syracuseStep^[p] m)) *
                (2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
                  (∏ i ∈ Finset.range p, syracuseStep^[i] m) * syracuseStep^[p] m) := by rw [ih]
        _ = (2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
                2 ^ (3 * syracuseStep^[p] m + 1).factorization 2) *
                ((∏ i ∈ Finset.range p, syracuseStep^[i] m) * syracuseStep^[p] m) *
                syracuseStep (syracuseStep^[p] m) := by ring
        _ = (2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
                2 ^ (3 * syracuseStep^[p] m + 1).factorization 2) *
                (∏ i ∈ Finset.range (p + 1), syracuseStep^[i] m) *
                syracuseStep (syracuseStep^[p] m) := by
                    rw [Finset.prod_range_succ]

lemma prod_cycle (m p : ℕ) (hm : 0 < m) (hcyc : syracuseStep^[p] m = m) :
    (∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) =
      2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
  have h := prod_general m p
  rw [hcyc] at h
  exact Nat.eq_of_mul_eq_mul_right hm h

lemma prod_mod3_aux (m p : ℕ) :
    (∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) % 3 = 1 := by
  induction p with
  | zero => norm_num
  | succ p ih =>
      rw [Finset.prod_range_succ]
      simp [Nat.mul_mod, ih]

lemma prod_mod_three (m p : ℕ) (hm : 0 < m) (hcyc : syracuseStep^[p] m = m) :
    (2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
      (∏ i ∈ Finset.range p, syracuseStep^[i] m)) % 3 = 1 := by
  rw [← prod_cycle m p hm hcyc]
  exact prod_mod3_aux m p

lemma nodiv_cycle (m p : ℕ) (hm : 0 < m) (hcyc : syracuseStep^[p] m = m) :
    ∀ i ∈ Finset.range p, syracuseStep^[i] m % 3 ≠ 0 := by
  intro i hi hz
  have hmod := prod_mod_three m p hm hcyc
  have h3x : 3 ∣ syracuseStep^[i] m := Nat.dvd_of_mod_eq_zero hz
  have hdvdprod : syracuseStep^[i] m ∣ ∏ k ∈ Finset.range p, syracuseStep^[k] m := by
    exact Finset.dvd_prod_of_mem (fun k => syracuseStep^[k] m) hi
  have h3prod : 3 ∣ ∏ k ∈ Finset.range p, syracuseStep^[k] m := dvd_trans h3x hdvdprod
  have hzero : (2 ^ (∑ k ∈ Finset.range p, (3 * syracuseStep^[k] m + 1).factorization 2) *
      (∏ k ∈ Finset.range p, syracuseStep^[k] m)) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h3prod _)
  omega

lemma m8_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma m8_four_dvd {n : ℕ} (h : 2 ≤ (3 * n + 1).factorization 2) : 4 ∣ 3 * n + 1 := by
  simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mpr h)

lemma m8_eight_dvd {n : ℕ} (h : 3 ≤ (3 * n + 1).factorization 2) : 8 ∣ 3 * n + 1 := by
  simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mpr h)

lemma m8_mod_of_fact_ge_three {n : ℕ} (h : Odd n)
    (hv : 3 ≤ (3 * n + 1).factorization 2) : n % 8 = 5 := by
  have h8 := m8_eight_dvd hv
  have hmod : (3 * n + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  rcases h with ⟨k, hk⟩
  omega

lemma m8_fact_ge_three {n : ℕ} (hm : n % 8 = 5) :
    3 ≤ (3 * n + 1).factorization 2 := by
  have h8 : 8 ∣ 3 * n + 1 := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h8)

lemma m8_fact_eq_two {n : ℕ} (hm : n % 8 = 1) :
    (3 * n + 1).factorization 2 = 2 := by
  have h4 : 4 ∣ 3 * n + 1 := by omega
  have hvge : 2 ≤ (3 * n + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h4)
  have hnot8 : ¬ 8 ∣ 3 * n + 1 := by
    intro h8
    have hmod : (3 * n + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
    omega
  have hvle : (3 * n + 1).factorization 2 ≤ 2 := by
    by_contra hnot
    have hv3 : 3 ≤ (3 * n + 1).factorization 2 := by omega
    exact hnot8 (m8_eight_dvd hv3)
  omega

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

lemma m8_fact_two_iff (n : ℕ) (hnodd : Odd n) :
    (3 * n + 1).factorization 2 = 2 ↔ n % 8 = 1 := by
  constructor
  · intro hv
    have h4 : 4 ∣ 3 * n + 1 := m8_four_dvd (by omega)
    have hnot8 : ¬ 8 ∣ 3 * n + 1 := by
      intro h8
      have hv3 : 3 ≤ (3 * n + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h8)
      omega
    have hmod4 : (3 * n + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    have hmod8 : (3 * n + 1) % 8 ≠ 0 := by
      intro hz
      exact hnot8 (Nat.dvd_of_mod_eq_zero hz)
    rcases hnodd with ⟨k, hk⟩
    omega
  · exact m8_fact_eq_two

lemma m8_pow_ge_eight {v : ℕ} (hv : 3 ≤ v) : 8 ≤ 2 ^ v := by
  simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv : 2 ^ 3 ≤ 2 ^ v)



lemma rc_b1 (x : ℕ) (hodd : Odd x) (hf : (3 * x + 1).factorization 2 = 1) :
    3 * (3 * x + 1) ≤ 10 * x := by
  have h8 := (m8_fact_one_iff x hodd).mp hf
  rcases h8 with h | h <;> omega

lemma rc_bge2 (x : ℕ) (hodd : Odd x) (hx1 : x ≠ 1)
    (hf : 2 ≤ (3 * x + 1).factorization 2) : 5 * (3 * x + 1) ≤ 16 * x := by
  by_cases h2 : (3 * x + 1).factorization 2 = 2
  · have h8 := (m8_fact_two_iff x hodd).mp h2
    omega
  · have h3 : 3 ≤ (3 * x + 1).factorization 2 := by omega
    have h8 := m8_mod_of_fact_ge_three hodd h3
    omega

lemma rc_var_pos (m i : ℕ) (hm : 0 < m) : 0 < syracuseStep^[i] m := by
  induction i with
  | zero => simpa using hm
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hmul := pm_mul (syracuseStep^[i] m)
      by_contra hnot
      have hz : syracuseStep (syracuseStep^[i] m) = 0 := by omega
      rw [hz] at hmul
      omega


lemma rc_prod_three (s : Finset ℕ) (p1 p2 : ℕ → Prop) [DecidablePred p1] [DecidablePred p2]
    (a b c : ℕ) :
    (∏ i ∈ s, if p1 i then a else if p2 i then b else c) =
      a ^ (s.filter p1).card *
      b ^ (s.filter (fun i => ¬ p1 i ∧ p2 i)).card *
      c ^ (s.filter (fun i => ¬ p1 i ∧ ¬ p2 i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      by_cases h1 : p1 i
      · simp [Finset.filter_insert, hi, h1, ih, pow_succ]
        ring
      · by_cases h2 : p2 i
        · simp [Finset.filter_insert, hi, h1, h2, ih, pow_succ]
          ring
        · simp [Finset.filter_insert, hi, h1, h2, ih, pow_succ]
          ring

lemma rc_b2 (x : ℕ) (hodd : Odd x) (hx1 : x ≠ 1)
    (hf : (3 * x + 1).factorization 2 = 2) : 9 * (3 * x + 1) ≤ 28 * x := by
  have h8 := (m8_fact_two_iff x hodd).mp hf
  omega

lemma rc_b3 (x : ℕ) (hodd : Odd x) (hf : 3 ≤ (3 * x + 1).factorization 2) :
    5 * (3 * x + 1) ≤ 16 * x := by
  have h8 := m8_mod_of_fact_ge_three hodd hf
  omega

lemma rc_main3 (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    3 ^ A * 9 ^ B * 5 ^ C * 2 ^ (∑ i ∈ Finset.range p, f i) ≤
      10 ^ A * 28 ^ B * 16 ^ C := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  let K := ∑ i ∈ Finset.range p, f i
  have hpoint : ∀ i ∈ Finset.range p,
      (if f i = 1 then 3 else if f i = 2 then 9 else 5) *
          (3 * syracuseStep^[i] m + 1) ≤
        (if f i = 1 then 10 else if f i = 2 then 28 else 16) * syracuseStep^[i] m := by
    intro i hi
    have hodd := iterate_odd m i hmodd
    have hx1 : syracuseStep^[i] m ≠ 1 := by
      intro hx
      have hmi := hmin i
      omega
    have hfp : 1 ≤ f i := by
      dsimp [f]
      exact pm_fact_ge_one hodd
    by_cases hf1 : f i = 1
    · simp [hf1]
      dsimp [f] at hf1
      exact rc_b1 (syracuseStep^[i] m) hodd hf1
    · simp [hf1]
      by_cases hf2 : f i = 2
      · simp [hf2]
        dsimp [f] at hf2
        exact rc_b2 (syracuseStep^[i] m) hodd hx1 hf2
      · simp [hf2]
        have hf3 : 3 ≤ f i := by omega
        dsimp [f] at hf3
        exact rc_b3 (syracuseStep^[i] m) hodd hf3
  have hprod := Finset.prod_le_prod (fun i hi => Nat.zero_le _) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  rw [prod_cycle m p hm hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range p, syracuseStep^[i] m := by
    apply Finset.prod_pos
    intro i hi
    exact rc_var_pos m i hm
  have hprod' : ((∏ i ∈ Finset.range p, if f i = 1 then (3 : ℕ) else if f i = 2 then 9 else 5) * 2 ^ K) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
      (∏ i ∈ Finset.range p, if f i = 1 then (10 : ℕ) else if f i = 2 then 28 else 16) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [K, mul_assoc] using hprod
  have hcancel : (∏ i ∈ Finset.range p, if f i = 1 then (3 : ℕ) else if f i = 2 then 9 else 5) * 2 ^ K ≤
      (∏ i ∈ Finset.range p, if f i = 1 then (10 : ℕ) else if f i = 2 then 28 else 16) :=
    Nat.le_of_mul_le_mul_right hprod' hP
  have hd := rc_prod_three (Finset.range p) (fun i => f i = 1) (fun i => f i = 2) 3 9 5
  have hu := rc_prod_three (Finset.range p) (fun i => f i = 1) (fun i => f i = 2) 10 28 16
  rw [hd, hu] at hcancel
  simpa [A, B, C, K] using hcancel

lemma rc_final3 (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    3 ^ A * 9 ^ B * 5 ^ C ≤ 5 ^ A * 7 ^ B * 2 ^ C := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  let K := ∑ i ∈ Finset.range p, f i
  have hpoint2 : ∀ i ∈ Finset.range p,
      (if f i = 1 then 1 else if f i = 2 then 2 else 3) ≤ f i := by
    intro i hi
    have hodd := iterate_odd m i hmodd
    have hfp : 1 ≤ f i := by
      dsimp [f]
      exact pm_fact_ge_one hodd
    by_cases hf1 : f i = 1 <;> by_cases hf2 : f i = 2 <;> simp [hf1, hf2] <;> omega
  have hsum2 := Finset.sum_le_sum hpoint2
  have hsumg : (∑ i ∈ Finset.range p, (if f i = 1 then (1 : ℕ) else if f i = 2 then 2 else 3)) =
      p + B + 2 * C := by
    calc
      (∑ i ∈ Finset.range p, (if f i = 1 then (1 : ℕ) else if f i = 2 then 2 else 3))
          = ∑ i ∈ Finset.range p, (1 + (if ¬ f i = 1 ∧ f i = 2 then 1 else 0) +
              (if ¬ f i = 1 ∧ ¬ f i = 2 then 2 else 0)) := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases h1 : f i = 1 <;> by_cases h2 : f i = 2 <;> simp [h1, h2]
      _ = p + B + 2 * C := by
              have hb : (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) = B := by
                simpa [B] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p))
              have hc : (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (2 : ℕ) else 0) = 2 * C := by
                calc
                  (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (2 : ℕ) else 0)
                      = 2 * (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0) := by
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro i hi
                          by_cases hc : ¬ f i = 1 ∧ ¬ f i = 2 <;> simp [hc]
                  _ = 2 * C := by
                          rw [Finset.sum_boole (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)]
                          rfl
              simp [Finset.sum_add_distrib, B]
              rw [hc]
  have hK : p + B + 2 * C ≤ K := by
    rw [← hsumg]
    simpa [K] using hsum2
  have hpow : 2 ^ (p + B + 2 * C) ≤ 2 ^ K :=
    pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hK
  have hmain := rc_main3 m p hm hmne hmodd hcyc hmin
  have hmain' : 3 ^ A * 9 ^ B * 5 ^ C * 2 ^ K ≤ 10 ^ A * 28 ^ B * 16 ^ C := by
    simpa [f, A, B, C, K] using hmain
  have hstep : 3 ^ A * 9 ^ B * 5 ^ C * 2 ^ (p + B + 2 * C) ≤
      10 ^ A * 28 ^ B * 16 ^ C := le_trans (Nat.mul_le_mul_left _ hpow) hmain'
  have hABC : p + B + 2 * C = A + 2 * B + 3 * C := by
    have hpartition : A + B + C = p := by
      have hA : A = ∑ i ∈ Finset.range p, if f i = 1 then (1 : ℕ) else 0 := by
        simpa [A] using (Finset.sum_boole (fun i => f i = 1) (Finset.range p)).symm
      have hB : B = ∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0 := by
        simpa [B] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).symm
      have hC : C = ∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0 := by
        simpa [C] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).symm
      rw [hA, hB, hC]
      calc
        (∑ i ∈ Finset.range p, if f i = 1 then (1 : ℕ) else 0) +
            (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) +
            (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0)
            = ∑ i ∈ Finset.range p, ((if f i = 1 then (1 : ℕ) else 0) +
                (if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) +
                (if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0)) := by
                simp [Finset.sum_add_distrib]
        _ = ∑ i ∈ Finset.range p, (1 : ℕ) := by
                apply Finset.sum_congr rfl
                intro i hi
                by_cases h1 : f i = 1 <;> by_cases h2 : f i = 2 <;> simp [h1, h2]
        _ = p := by simp
    rw [← hpartition]
    ring
  rw [hABC] at hstep
  have hfacpos : 0 < 2 ^ A * 4 ^ B * 8 ^ C := by positivity
  have hrewrite : (2 ^ A * 4 ^ B * 8 ^ C) * (3 ^ A * 9 ^ B * 5 ^ C) ≤
      (2 ^ A * 4 ^ B * 8 ^ C) * (5 ^ A * 7 ^ B * 2 ^ C) := by
    calc
      (2 ^ A * 4 ^ B * 8 ^ C) * (3 ^ A * 9 ^ B * 5 ^ C)
          = 3 ^ A * 9 ^ B * 5 ^ C * 2 ^ (A + 2 * B + 3 * C) := by
              rw [pow_add, pow_add, pow_mul, pow_mul]
              norm_num
              ring
      _ ≤ 10 ^ A * 28 ^ B * 16 ^ C := hstep
      _ = (2 ^ A * 4 ^ B * 8 ^ C) * (5 ^ A * 7 ^ B * 2 ^ C) := by
              rw [show (10 : ℕ) = 2 * 5 by norm_num,
                  show (28 : ℕ) = 4 * 7 by norm_num,
                  show (16 : ℕ) = 8 * 2 by norm_num]
              rw [mul_pow, mul_pow, mul_pow]
              ring
  exact Nat.le_of_mul_le_mul_left hrewrite hfacpos

lemma rc_partition3 (m p : ℕ) (hmodd : Odd m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    A + B + C = p := by
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  have hfp : ∀ i ∈ Finset.range p, 1 ≤ f i := by
    intro i hi
    dsimp [f]
    exact pm_fact_ge_one (iterate_odd m i hmodd)
  have hA : A = ∑ i ∈ Finset.range p, if f i = 1 then (1 : ℕ) else 0 := by
    simpa [A] using (Finset.sum_boole (fun i => f i = 1) (Finset.range p)).symm
  have hB : B = ∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0 := by
    simpa [B] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).symm
  have hC : C = ∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0 := by
    simpa [C] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).symm
  change A + B + C = p
  rw [hA, hB, hC]
  calc
    (∑ i ∈ Finset.range p, if f i = 1 then (1 : ℕ) else 0) +
        (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) +
        (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0)
        = ∑ i ∈ Finset.range p, ((if f i = 1 then (1 : ℕ) else 0) +
            (if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) +
            (if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0)) := by simp [Finset.sum_add_distrib]
    _ = ∑ i ∈ Finset.range p, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hfi := hfp i hi
            by_cases h1 : f i = 1 <;> by_cases h2 : f i = 2 <;> simp [h1, h2] <;> omega
    _ = p := by simp

lemma rc_A_gt_C (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    C < A := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  have hpart : A + B + C = p := by
    simpa [f, A, B, C] using (rc_partition3 m p hmodd)
  have hword : 3 ^ A * 9 ^ B * 5 ^ C ≤ 5 ^ A * 7 ^ B * 2 ^ C := by
    simpa [f, A, B, C] using (rc_final3 m p hm hmne hmodd hcyc hmin)
  have hApos : 0 < A := by
    by_contra hna
    have hA0 : A = 0 := Nat.eq_zero_of_not_pos hna
    have hword0 : 9 ^ B * 5 ^ C ≤ 7 ^ B * 2 ^ C := by
      simpa [hA0] using hword
    have hBCpos : 0 < B ∨ 0 < C := by
      have : B + C = p := by omega
      omega
    have h7le9 : 7 ^ B ≤ 9 ^ B := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 7) (by norm_num : (7:ℕ) ≤ 9) B
    have h2le5 : 2 ^ C ≤ 5 ^ C := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 2) (by norm_num : (2:ℕ) ≤ 5) C
    have hle : 7 ^ B * 2 ^ C ≤ 9 ^ B * 5 ^ C := Nat.mul_le_mul h7le9 h2le5
    have hstrict : 7 ^ B * 2 ^ C < 9 ^ B * 5 ^ C := by
      rcases hBCpos with hBp | hCp
      · calc
          7 ^ B * 2 ^ C < 9 ^ B * 2 ^ C := Nat.mul_lt_mul_of_pos_right
            (pow_lt_pow_left₀ (by norm_num : (7:ℕ) < 9) (by norm_num : (0:ℕ) ≤ 7) (by omega : B ≠ 0))
            (pow_pos (by norm_num : (0:ℕ) < 2) C)
          _ ≤ 9 ^ B * 5 ^ C := Nat.mul_le_mul_left (9 ^ B) h2le5
      · calc
          7 ^ B * 2 ^ C ≤ 9 ^ B * 2 ^ C := Nat.mul_le_mul_right (2 ^ C) h7le9
          _ < 9 ^ B * 5 ^ C := Nat.mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ (by norm_num : (2:ℕ) < 5) (by norm_num : (0:ℕ) ≤ 2) (by omega : C ≠ 0))
            (pow_pos (by norm_num : (0:ℕ) < 9) B)
    exact (not_lt_of_ge hword0 hstrict).elim
  by_contra hnot
  have hAC : A ≤ C := Nat.le_of_not_gt hnot
  let k := C - A
  have hCeq : C = A + k := by dsimp [k]; omega
  have hword2 : 3 ^ A * 9 ^ B * 5 ^ k ≤ 7 ^ B * 2 ^ A * 2 ^ k := by
    have hpos5 : 0 < 5 ^ A := pow_pos (by norm_num : (0 : ℕ) < 5) A
    have htmp : 5 ^ A * (3 ^ A * 9 ^ B * 5 ^ k) ≤ 5 ^ A * (7 ^ B * 2 ^ A * 2 ^ k) := by
      rw [hCeq] at hword
      simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using hword
    exact Nat.le_of_mul_le_mul_left htmp hpos5
  have h7pos : 0 < 7 ^ B := pow_pos (by norm_num : (0 : ℕ) < 7) B
  have h9ge7 : 7 ^ B ≤ 9 ^ B := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 7) (by norm_num : (7:ℕ) ≤ 9) B
  have hleft : 3 ^ A * 7 ^ B * 5 ^ k ≤ 3 ^ A * 9 ^ B * 5 ^ k := by
    simpa [mul_assoc] using Nat.mul_le_mul_left (3 ^ A) (Nat.mul_le_mul_right (5 ^ k) h9ge7)
  have hchain : 3 ^ A * 7 ^ B * 5 ^ k ≤ 7 ^ B * (2 ^ A * 2 ^ k) := le_trans hleft (by simpa [mul_assoc] using hword2)
  have hcancel : 3 ^ A * 5 ^ k ≤ 2 ^ A * 2 ^ k := by
    exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm, mul_left_comm, mul_assoc] using hchain) h7pos
  have h2lt3 : 2 ^ A < 3 ^ A :=
    pow_lt_pow_left₀ (by norm_num : (2:ℕ) < 3) (by norm_num : (0:ℕ) ≤ 2) (by omega : A ≠ 0)
  have h2le5 : 2 ^ k ≤ 5 ^ k := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 2) (by norm_num : (2:ℕ) ≤ 5) k
  have hstrict : 2 ^ A * 2 ^ k < 3 ^ A * 5 ^ k := by
    calc
      2 ^ A * 2 ^ k ≤ 2 ^ A * 5 ^ k := Nat.mul_le_mul_left (2 ^ A) h2le5
      _ < 3 ^ A * 5 ^ k := Nat.mul_lt_mul_of_pos_right h2lt3 (pow_pos (by norm_num : (0:ℕ) < 5) k)
  exact (not_lt_of_ge hcancel hstrict).elim

lemma rc_K_upper (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    4 * K ≤ 7 * p := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let K := ∑ i ∈ Finset.range p, f i
  have hpoint : ∀ i ∈ Finset.range p, 3 * (3 * syracuseStep^[i] m + 1) ≤
      10 * syracuseStep^[i] m := by
    intro i hi
    have hodd := iterate_odd m i hmodd
    have hx1 : syracuseStep^[i] m ≠ 1 := by
      intro hx
      have hmi := hmin i
      omega
    rcases hodd with ⟨k, hk⟩
    omega
  have hprod := Finset.prod_le_prod (fun i hi => Nat.zero_le _) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_range] at hprod
  rw [prod_cycle m p hm hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range p, syracuseStep^[i] m := by
    apply Finset.prod_pos
    intro i hi
    exact rc_var_pos m i hm
  have hprod' : 3 ^ p * (2 ^ K * (∏ i ∈ Finset.range p, syracuseStep^[i] m)) ≤
      10 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [K, mul_assoc] using hprod
  have hbase : 3 ^ p * 2 ^ K ≤ 10 ^ p := by
    have htmp : (3 ^ p * 2 ^ K) * (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
        10 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
      simpa [mul_assoc] using hprod'
    exact Nat.le_of_mul_le_mul_right htmp hP
  have hbase4 : (3 ^ p * 2 ^ K) ^ 4 ≤ (10 ^ p) ^ 4 :=
    pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 3 ^ p * 2 ^ K) hbase 4
  have hpow4 : (3 ^ p) ^ 4 * (2 ^ K) ^ 4 ≤ (10 ^ p) ^ 4 := by
    simpa [mul_pow] using hbase4
  by_contra hnot
  have hlt : 7 * p < 4 * K := Nat.lt_of_not_ge hnot
  have h2lt : 2 ^ (7 * p) < 2 ^ (4 * K) := pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) hlt
  have hmid : (3 ^ p) ^ 4 * 2 ^ (7 * p) < (3 ^ p) ^ 4 * (2 ^ K) ^ 4 := by
    have h2K4 : (2 ^ K) ^ 4 = 16 ^ K := by
      rw [← pow_mul, show K * 4 = 4 * K by omega, pow_mul]
      norm_num
    have h2p7 : 2 ^ (7 * p) = 128 ^ p := by
      rw [pow_mul]
      norm_num
    have h2ltK : 2 ^ (7 * p) < (2 ^ K) ^ 4 := by
      rw [h2p7, h2K4]
      simpa [pow_mul] using h2lt
    exact Nat.mul_lt_mul_of_pos_left h2ltK
      (pow_pos (pow_pos (by norm_num : (0 : ℕ) < 3) p) 4)
  have hnum : (10000 : ℕ) < 10368 := by norm_num
  have hpow : 10000 ^ p < 10368 ^ p :=
    pow_lt_pow_left₀ hnum (by norm_num : (0 : ℕ) ≤ 10000) (by omega : p ≠ 0)
  have h10000 : (10 ^ p) ^ 4 = 10000 ^ p := by
    rw [← pow_mul, show p * 4 = 4 * p by omega, pow_mul]
    norm_num
  have h81 : (3 ^ p) ^ 4 = 81 ^ p := by
    rw [← pow_mul, show p * 4 = 4 * p by omega, pow_mul]
    norm_num
  have h128 : (2 ^ 7) ^ p = 2 ^ (7 * p) := by rw [pow_mul]
  have hbig : (10 ^ p) ^ 4 < (3 ^ p) ^ 4 * 2 ^ (7 * p) := by
    calc
      (10 ^ p) ^ 4 = 10000 ^ p := h10000
      _ < 10368 ^ p := hpow
      _ = (3 ^ p) ^ 4 * 2 ^ (7 * p) := by
        rw [show (10368 : ℕ) = 81 * 128 by norm_num, mul_pow, ← h81,
            show (128 : ℕ) = 2 ^ 7 by norm_num, h128]
  exact (not_lt_of_ge (le_trans (le_of_lt hmid) hpow4) hbig).elim

lemma rc_K_lower3 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    A + 2 * B + 3 * C ≤ ∑ i ∈ Finset.range p, f i := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  have hpoint2 : ∀ i ∈ Finset.range p, (if f i = 1 then 1 else if f i = 2 then 2 else 3) ≤ f i := by
    intro i hi
    have hodd := iterate_odd m i hmodd
    have hfp : 1 ≤ f i := by
      dsimp [f]
      exact pm_fact_ge_one hodd
    by_cases hf1 : f i = 1 <;> by_cases hf2 : f i = 2 <;> simp [hf1, hf2] <;> omega
  have hsum2 := Finset.sum_le_sum hpoint2
  have hsumg : (∑ i ∈ Finset.range p, (if f i = 1 then (1 : ℕ) else if f i = 2 then 2 else 3)) =
      p + B + 2 * C := by
    calc
      (∑ i ∈ Finset.range p, (if f i = 1 then (1 : ℕ) else if f i = 2 then 2 else 3))
          = ∑ i ∈ Finset.range p, (1 + (if ¬ f i = 1 ∧ f i = 2 then 1 else 0) +
              (if ¬ f i = 1 ∧ ¬ f i = 2 then 2 else 0)) := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases h1 : f i = 1 <;> by_cases h2 : f i = 2 <;> simp [h1, h2]
      _ = p + B + 2 * C := by
              have hb : (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) = B := by
                simpa [B] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p))
              have hc : (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (2 : ℕ) else 0) = 2 * C := by
                calc
                  (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (2 : ℕ) else 0)
                      = 2 * (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0) := by
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro i hi
                          by_cases hc : ¬ f i = 1 ∧ ¬ f i = 2 <;> simp [hc]
                  _ = 2 * C := by
                          rw [Finset.sum_boole (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)]
                          rfl
              simp [Finset.sum_add_distrib, B]
              rw [hc]
  have hK : p + B + 2 * C ≤ ∑ i ∈ Finset.range p, f i := by
    rw [← hsumg]
    exact hsum2
  have hpart : A + B + C = p := by
    simpa [f, A, B, C] using (rc_partition3 m p hmodd)
  have harith : ∀ a b c pp : ℕ, a + b + c = pp → a + 2 * b + 3 * c = pp + b + 2 * c := by
    intro a b c pp h
    omega
  rw [harith A B C p hpart]
  exact hK

lemma rc_K_upper2 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    3 * K ≤ 5 * p := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let K := ∑ i ∈ Finset.range p, f i
  have hnot5 : m ≠ 5 := by
    intro hm5
    have hlt : syracuseStep^[1] m < m := by
      rw [hm5]
      decide +kernel
    have hge := hmin 1
    omega
  have hnot3 : m ≠ 3 := by
    intro hm3
    have hlt : syracuseStep^[2] m < m := by
      rw [hm3]
      decide +kernel
    have hge := hmin 2
    omega
  have hm7 : 7 ≤ m := by
    rcases hmodd with ⟨k, hk⟩
    omega
  have hpoint : ∀ i ∈ Finset.range p, 21 * (3 * syracuseStep^[i] m + 1) ≤
      66 * syracuseStep^[i] m := by
    intro i hi
    have hge := hmin i
    omega
  have hprod := Finset.prod_le_prod (fun i hi => Nat.zero_le _) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_range] at hprod
  rw [prod_cycle m p hm hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range p, syracuseStep^[i] m := by
    apply Finset.prod_pos
    intro i hi
    exact rc_var_pos m i hm
  have hprod' : 21 ^ p * (2 ^ K * (∏ i ∈ Finset.range p, syracuseStep^[i] m)) ≤
      66 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [K, mul_assoc] using hprod
  have hbase : 21 ^ p * 2 ^ K ≤ 66 ^ p := by
    have htmp : (21 ^ p * 2 ^ K) * (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
        66 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
      simpa [mul_assoc] using hprod'
    exact Nat.le_of_mul_le_mul_right htmp hP
  have hbase3 : (21 ^ p * 2 ^ K) ^ 3 ≤ (66 ^ p) ^ 3 :=
    pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 21 ^ p * 2 ^ K) hbase 3
  have hpow3 : (21 ^ p) ^ 3 * (2 ^ K) ^ 3 ≤ (66 ^ p) ^ 3 := by
    simpa [mul_pow] using hbase3
  by_contra hnotK
  have hlt : 5 * p < 3 * K := Nat.lt_of_not_ge hnotK
  have h2lt : 2 ^ (5 * p) < 2 ^ (3 * K) := pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) hlt
  have h2K3 : (2 ^ K) ^ 3 = 8 ^ K := by
    rw [← pow_mul, show K * 3 = 3 * K by omega, pow_mul]
    norm_num
  have h2p5 : 2 ^ (5 * p) = 32 ^ p := by
    rw [pow_mul]
    norm_num
  have h2ltK : 2 ^ (5 * p) < (2 ^ K) ^ 3 := by
    rw [h2p5, h2K3]
    simpa [pow_mul] using h2lt
  have hmid : (21 ^ p) ^ 3 * 2 ^ (5 * p) < (21 ^ p) ^ 3 * (2 ^ K) ^ 3 :=
    Nat.mul_lt_mul_of_pos_left h2ltK (pow_pos (pow_pos (by norm_num : (0 : ℕ) < 21) p) 3)
  have h21p3 : (21 ^ p) ^ 3 = 9261 ^ p := by
    rw [← pow_mul, show p * 3 = 3 * p by omega, pow_mul]
    norm_num
  have h66p3 : (66 ^ p) ^ 3 = 287496 ^ p := by
    rw [← pow_mul, show p * 3 = 3 * p by omega, pow_mul]
    norm_num
  have hbig : (66 ^ p) ^ 3 < (21 ^ p) ^ 3 * 2 ^ (5 * p) := by
    rw [h21p3, h66p3]
    have hnum : (287496 : ℕ) < 296352 := by norm_num
    have hpw : 287496 ^ p < 296352 ^ p :=
      pow_lt_pow_left₀ hnum (by norm_num : (0 : ℕ) ≤ 287496) (by omega : p ≠ 0)
    rw [h2p5, ← mul_pow]
    norm_num
    exact hpw
  exact (not_lt_of_ge (le_trans (le_of_lt hmid) hpow3) hbig).elim

lemma rc_K_upper4 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    5 * K ≤ 8 * p := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let K := ∑ i ∈ Finset.range p, f i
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
  have hm33 : 33 ≤ m := by
    rcases hmodd with ⟨k, hk⟩
    omega
  have hpoint : ∀ i ∈ Finset.range p, 99 * (3 * syracuseStep^[i] m + 1) ≤
      300 * syracuseStep^[i] m := by
    intro i hi
    have hge := hmin i
    omega
  have hprod := Finset.prod_le_prod (fun i hi => Nat.zero_le _) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_range] at hprod
  rw [prod_cycle m p hm hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range p, syracuseStep^[i] m := by
    apply Finset.prod_pos
    intro i hi
    exact rc_var_pos m i hm
  have hprod' : 99 ^ p * (2 ^ K * (∏ i ∈ Finset.range p, syracuseStep^[i] m)) ≤
      300 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [K, mul_assoc] using hprod
  have hbase : 99 ^ p * 2 ^ K ≤ 300 ^ p := by
    have htmp : (99 ^ p * 2 ^ K) * (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
        300 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
      simpa [mul_assoc] using hprod'
    exact Nat.le_of_mul_le_mul_right htmp hP
  have hbase5 : (99 ^ p) ^ 5 * (2 ^ K) ^ 5 ≤ (300 ^ p) ^ 5 := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 99 ^ p * 2 ^ K) hbase 5
    simpa [mul_pow] using h5
  by_contra hnotK
  have hlt : 8 * p < 5 * K := Nat.lt_of_not_ge hnotK
  have h2lt : 2 ^ (8 * p) < 2 ^ (5 * K) := pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) hlt
  have h2K5 : (2 ^ K) ^ 5 = 32 ^ K := by
    rw [← pow_mul, show K * 5 = 5 * K by omega, pow_mul]
    norm_num
  have h2p8 : 2 ^ (8 * p) = 256 ^ p := by rw [pow_mul]; norm_num
  have h2ltK : 2 ^ (8 * p) < (2 ^ K) ^ 5 := by
    rw [h2p8, h2K5]
    simpa [pow_mul] using h2lt
  have hmid : (99 ^ p) ^ 5 * 2 ^ (8 * p) < (99 ^ p) ^ 5 * (2 ^ K) ^ 5 :=
    Nat.mul_lt_mul_of_pos_left h2ltK (pow_pos (pow_pos (by norm_num : (0 : ℕ) < 99) p) 5)
  have h99p5 : (99 ^ p) ^ 5 = (99 ^ 5) ^ p := by
    rw [← pow_mul, show p * 5 = 5 * p by omega, pow_mul]
  have h300p5 : (300 ^ p) ^ 5 = (300 ^ 5) ^ p := by
    rw [← pow_mul, show p * 5 = 5 * p by omega, pow_mul]
  have hbig : (300 ^ p) ^ 5 < (99 ^ p) ^ 5 * 2 ^ (8 * p) := by
    rw [h99p5, h300p5, h2p8, ← mul_pow]
    norm_num
    have hpw : (2430000000000 : ℕ) ^ p < 2434534527744 ^ p :=
      pow_lt_pow_left₀ (by norm_num : (2430000000000 : ℕ) < 2434534527744)
        (by norm_num : (0 : ℕ) ≤ 2430000000000) (by omega : p ≠ 0)
    exact hpw
  exact (not_lt_of_ge (le_trans (le_of_lt hmid) hbase5) hbig).elim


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


lemma rc_min171Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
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

lemma eq_pow_prodB (K p a B : ℕ) : (2 ^ K * B ^ p) ^ a = 2 ^ (a * K) * B ^ (a * p) := by
  rw [mul_pow]
  congr 1
  · rw [← pow_mul, show K * a = a * K by ring]
  · rw [← pow_mul, show p * a = a * p by ring]
lemma eq_pow_singleB (p a C : ℕ) : (C ^ p) ^ a = C ^ (a * p) := by
  rw [← pow_mul, show p * a = a * p by ring]
lemma eq_pow_singleB2 (a p C : ℕ) : (C ^ a) ^ p = C ^ (a * p) := by
  rw [← pow_mul]

theorem ratio_boundB (K p a b B C : ℕ) (hp : 0 < p) (hB : 0 < B) (hC : 0 < C)
    (hbase : 2 ^ K * B ^ p ≤ C ^ p)
    (hbig : C ^ a < 2 ^ b * B ^ a) : a * K ≤ b * p := by
  by_contra hnot
  have hle : b * p + 1 ≤ a * K := by omega
  have hpw0 : (C ^ a) ^ p < (2 ^ b * B ^ a) ^ p :=
    pow_lt_pow_left₀ hbig (by positivity) hp.ne'
  have hpw : C ^ (a * p) < 2 ^ (b * p) * B ^ (a * p) := by
    rw [mul_pow] at hpw0
    simpa [eq_pow_singleB2 a p C, ← pow_mul, show b * p = p * b by ring,
      show a * p = p * a by ring] using hpw0
  have h2le : 2 ^ (b * p + 1) ≤ 2 ^ (a * K) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hle
  have htwice : 2 * 2 ^ (b * p) ≤ 2 ^ (a * K) := by
    rw [pow_succ] at h2le
    nlinarith
  have h1 : 2 * C ^ (a * p) < 2 * (2 ^ (b * p) * B ^ (a * p)) := by nlinarith
  have hposB : 0 < B ^ (a * p) := pow_pos hB _
  have hle2 : 2 * (2 ^ (b * p) * B ^ (a * p)) ≤ 2 ^ (a * K) * B ^ (a * p) := by
    nlinarith
  have hcontra : 2 * C ^ (a * p) < 2 ^ (a * K) * B ^ (a * p) :=
    lt_of_lt_of_le h1 hle2
  have hbaseA : 2 ^ (a * K) * B ^ (a * p) ≤ C ^ (a * p) := by
    rw [← eq_pow_prodB K p a B, ← eq_pow_singleB p a C]
    exact pow_le_pow_left₀ (by positivity) hbase a
  have hposC : 0 < C ^ (a * p) := pow_pos hC _
  nlinarith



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

lemma rc_min219Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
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



lemma rc_min267Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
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





theorem solution (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    19 * B ≤ 27 * A := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  let K := ∑ i ∈ Finset.range p, f i
  have hlo : A + 2 * B + 3 * C ≤ K := by
    simpa [f, A, B, C, K] using (rc_K_lower3 m p hm hp hmne hmodd hcyc hmin)
  have hpart : A + B + C = p := by
    simpa [f, A, B, C] using (rc_partition3 m p hmodd)
  have hm267 : 267 ≤ m := rc_min267Y m p hm hmne hmodd hmin
  have hpoint : ∀ i ∈ Finset.range p, 267 * (3 * syracuseStep^[i] m + 1) ≤
      802 * syracuseStep^[i] m := by
    intro i hi
    have hge := hmin i
    omega
  have hprod := Finset.prod_le_prod (fun i hi => Nat.zero_le _) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_range] at hprod
  rw [prod_cycle m p hm hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range p, syracuseStep^[i] m := by
    apply Finset.prod_pos
    intro i hi
    exact rc_var_pos m i hm
  have htmp : (267 ^ p * 2 ^ K) * (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
      802 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [f, K, mul_comm, mul_left_comm, mul_assoc] using hprod
  have hbase : 2 ^ K * 267 ^ p ≤ 802 ^ p := by
    have hh : 267 ^ p * 2 ^ K ≤ 802 ^ p := Nat.le_of_mul_le_mul_right htmp hP
    simpa [mul_comm] using hh
  have hup : 46 * K ≤ 73 * p := by
    apply ratio_boundB K p 46 73 267 802 hp (by norm_num) (by norm_num) hbase
    norm_num
  have harith : ∀ a b c k pp : ℕ, a + b + c = pp → a + 2 * b + 3 * c ≤ k →
      46 * k ≤ 73 * pp → 19 * b ≤ 27 * a := by
    intro a b c k pp h1 h2 h3
    omega
  exact harith A B C K p hpart hlo hup
