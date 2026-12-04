-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_valuation_two_bound_3751_5287
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T15:00:35.442895+00:00
-- url     : https://prove2.me/submissions/e4bc4ff4-313a-453f-af01-fce3d9caa15b

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option maxRecDepth 1000000
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000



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





lemma rc_min267X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 267 ≤ m := rc_min267Y m p hm hmne hmodd hmin
lemma rc_min871X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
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


lemma rc_min1431X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 1431 ≤ m := by
  have hnot871 : m ≠ 871 := by
    intro hmv
    have hlt : syracuseStep^[22] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 22)
  have hnot875 : m ≠ 875 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot879 : m ≠ 879 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot883 : m ≠ 883 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot887 : m ≠ 887 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot891 : m ≠ 891 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot895 : m ≠ 895 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot899 : m ≠ 899 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot903 : m ≠ 903 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot907 : m ≠ 907 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot911 : m ≠ 911 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot915 : m ≠ 915 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot919 : m ≠ 919 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot923 : m ≠ 923 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot927 : m ≠ 927 := by
    intro hmv
    have hlt : syracuseStep^[23] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 23)
  have hnot931 : m ≠ 931 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot935 : m ≠ 935 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot939 : m ≠ 939 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot943 : m ≠ 943 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot947 : m ≠ 947 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot951 : m ≠ 951 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot955 : m ≠ 955 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot959 : m ≠ 959 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot963 : m ≠ 963 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot967 : m ≠ 967 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot971 : m ≠ 971 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot975 : m ≠ 975 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot979 : m ≠ 979 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot983 : m ≠ 983 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot987 : m ≠ 987 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot991 : m ≠ 991 := by
    intro hmv
    have hlt : syracuseStep^[16] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 16)
  have hnot995 : m ≠ 995 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot999 : m ≠ 999 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1003 : m ≠ 1003 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1007 : m ≠ 1007 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot1011 : m ≠ 1011 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1015 : m ≠ 1015 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1019 : m ≠ 1019 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1023 : m ≠ 1023 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot1027 : m ≠ 1027 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1031 : m ≠ 1031 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1035 : m ≠ 1035 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1039 : m ≠ 1039 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1043 : m ≠ 1043 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1047 : m ≠ 1047 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1051 : m ≠ 1051 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot1055 : m ≠ 1055 := by
    intro hmv
    have hlt : syracuseStep^[50] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 50)
  have hnot1059 : m ≠ 1059 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1063 : m ≠ 1063 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1067 : m ≠ 1067 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1071 : m ≠ 1071 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot1075 : m ≠ 1075 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1079 : m ≠ 1079 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1083 : m ≠ 1083 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1087 : m ≠ 1087 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1091 : m ≠ 1091 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1095 : m ≠ 1095 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot1099 : m ≠ 1099 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1103 : m ≠ 1103 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1107 : m ≠ 1107 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1111 : m ≠ 1111 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1115 : m ≠ 1115 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 14)
  have hnot1119 : m ≠ 1119 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1123 : m ≠ 1123 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1127 : m ≠ 1127 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot1131 : m ≠ 1131 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1135 : m ≠ 1135 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot1139 : m ≠ 1139 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1143 : m ≠ 1143 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1147 : m ≠ 1147 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1151 : m ≠ 1151 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot1155 : m ≠ 1155 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1159 : m ≠ 1159 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1163 : m ≠ 1163 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1167 : m ≠ 1167 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1171 : m ≠ 1171 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1175 : m ≠ 1175 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1179 : m ≠ 1179 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot1183 : m ≠ 1183 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot1187 : m ≠ 1187 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1191 : m ≠ 1191 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot1195 : m ≠ 1195 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1199 : m ≠ 1199 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1203 : m ≠ 1203 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1207 : m ≠ 1207 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1211 : m ≠ 1211 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1215 : m ≠ 1215 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot1219 : m ≠ 1219 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1223 : m ≠ 1223 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1227 : m ≠ 1227 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1231 : m ≠ 1231 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1235 : m ≠ 1235 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1239 : m ≠ 1239 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1243 : m ≠ 1243 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1247 : m ≠ 1247 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot1251 : m ≠ 1251 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1255 : m ≠ 1255 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot1259 : m ≠ 1259 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1263 : m ≠ 1263 := by
    intro hmv
    have hlt : syracuseStep^[16] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 16)
  have hnot1267 : m ≠ 1267 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1271 : m ≠ 1271 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1275 : m ≠ 1275 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot1279 : m ≠ 1279 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 14)
  have hnot1283 : m ≠ 1283 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1287 : m ≠ 1287 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1291 : m ≠ 1291 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1295 : m ≠ 1295 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1299 : m ≠ 1299 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1303 : m ≠ 1303 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1307 : m ≠ 1307 := by
    intro hmv
    have hlt : syracuseStep^[21] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 21)
  have hnot1311 : m ≠ 1311 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1315 : m ≠ 1315 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1319 : m ≠ 1319 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1323 : m ≠ 1323 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1327 : m ≠ 1327 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot1331 : m ≠ 1331 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1335 : m ≠ 1335 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1339 : m ≠ 1339 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1343 : m ≠ 1343 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 14)
  have hnot1347 : m ≠ 1347 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1351 : m ≠ 1351 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot1355 : m ≠ 1355 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1359 : m ≠ 1359 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1363 : m ≠ 1363 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1367 : m ≠ 1367 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1371 : m ≠ 1371 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1375 : m ≠ 1375 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1379 : m ≠ 1379 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1383 : m ≠ 1383 := by
    intro hmv
    have hlt : syracuseStep^[24] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 24)
  have hnot1387 : m ≠ 1387 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1391 : m ≠ 1391 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1395 : m ≠ 1395 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1399 : m ≠ 1399 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1403 : m ≠ 1403 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1407 : m ≠ 1407 := by
    intro hmv
    have hlt : syracuseStep^[51] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 51)
  have hnot1411 : m ≠ 1411 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1415 : m ≠ 1415 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1419 : m ≠ 1419 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1423 : m ≠ 1423 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1427 : m ≠ 1427 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hbase : 871 ≤ m := rc_min871X m p hm hmne hmodd hmin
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

lemma rc_min1731X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 1731 ≤ m := by
  have hnot1431 : m ≠ 1431 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1435 : m ≠ 1435 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1439 : m ≠ 1439 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot1443 : m ≠ 1443 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1447 : m ≠ 1447 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1451 : m ≠ 1451 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1455 : m ≠ 1455 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1459 : m ≠ 1459 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1463 : m ≠ 1463 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1467 : m ≠ 1467 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1471 : m ≠ 1471 := by
    intro hmv
    have hlt : syracuseStep^[19] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 19)
  have hnot1475 : m ≠ 1475 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1479 : m ≠ 1479 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1483 : m ≠ 1483 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1487 : m ≠ 1487 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot1491 : m ≠ 1491 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1495 : m ≠ 1495 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1499 : m ≠ 1499 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1503 : m ≠ 1503 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot1507 : m ≠ 1507 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1511 : m ≠ 1511 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot1515 : m ≠ 1515 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1519 : m ≠ 1519 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot1523 : m ≠ 1523 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1527 : m ≠ 1527 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1531 : m ≠ 1531 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1535 : m ≠ 1535 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot1539 : m ≠ 1539 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1543 : m ≠ 1543 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1547 : m ≠ 1547 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1551 : m ≠ 1551 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1555 : m ≠ 1555 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1559 : m ≠ 1559 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1563 : m ≠ 1563 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot1567 : m ≠ 1567 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot1571 : m ≠ 1571 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1575 : m ≠ 1575 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1579 : m ≠ 1579 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1583 : m ≠ 1583 := by
    intro hmv
    have hlt : syracuseStep^[49] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 49)
  have hnot1587 : m ≠ 1587 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1591 : m ≠ 1591 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1595 : m ≠ 1595 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1599 : m ≠ 1599 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1603 : m ≠ 1603 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1607 : m ≠ 1607 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1611 : m ≠ 1611 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1615 : m ≠ 1615 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1619 : m ≠ 1619 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1623 : m ≠ 1623 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1627 : m ≠ 1627 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot1631 : m ≠ 1631 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1635 : m ≠ 1635 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1639 : m ≠ 1639 := by
    intro hmv
    have hlt : syracuseStep^[27] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 27)
  have hnot1643 : m ≠ 1643 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1647 : m ≠ 1647 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1651 : m ≠ 1651 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1655 : m ≠ 1655 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1659 : m ≠ 1659 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1663 : m ≠ 1663 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot1667 : m ≠ 1667 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1671 : m ≠ 1671 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1675 : m ≠ 1675 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1679 : m ≠ 1679 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1683 : m ≠ 1683 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1687 : m ≠ 1687 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1691 : m ≠ 1691 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot1695 : m ≠ 1695 := by
    intro hmv
    have hlt : syracuseStep^[20] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 20)
  have hnot1699 : m ≠ 1699 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1703 : m ≠ 1703 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1707 : m ≠ 1707 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1711 : m ≠ 1711 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1715 : m ≠ 1715 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1719 : m ≠ 1719 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1723 : m ≠ 1723 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1727 : m ≠ 1727 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hbase : 1431 ≤ m := rc_min1431X m p hm hmne hmodd hmin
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


lemma rc_min2011Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2011 ≤ m := by
  have hnot1731 : m ≠ 1731 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1735 : m ≠ 1735 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1739 : m ≠ 1739 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1743 : m ≠ 1743 := by
    intro hmv
    have hlt : syracuseStep^[22] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 22)
  have hnot1747 : m ≠ 1747 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1751 : m ≠ 1751 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1755 : m ≠ 1755 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1759 : m ≠ 1759 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1763 : m ≠ 1763 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1767 : m ≠ 1767 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot1771 : m ≠ 1771 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1775 : m ≠ 1775 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot1779 : m ≠ 1779 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1783 : m ≠ 1783 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1787 : m ≠ 1787 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1791 : m ≠ 1791 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot1795 : m ≠ 1795 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1799 : m ≠ 1799 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1803 : m ≠ 1803 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1807 : m ≠ 1807 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1811 : m ≠ 1811 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1815 : m ≠ 1815 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1819 : m ≠ 1819 := by
    intro hmv
    have hlt : syracuseStep^[38] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 38)
  have hnot1823 : m ≠ 1823 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1827 : m ≠ 1827 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1831 : m ≠ 1831 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1835 : m ≠ 1835 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1839 : m ≠ 1839 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1843 : m ≠ 1843 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1847 : m ≠ 1847 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1851 : m ≠ 1851 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1855 : m ≠ 1855 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1859 : m ≠ 1859 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1863 : m ≠ 1863 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 14)
  have hnot1867 : m ≠ 1867 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1871 : m ≠ 1871 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1875 : m ≠ 1875 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1879 : m ≠ 1879 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1883 : m ≠ 1883 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot1887 : m ≠ 1887 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1891 : m ≠ 1891 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1895 : m ≠ 1895 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot1899 : m ≠ 1899 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1903 : m ≠ 1903 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot1907 : m ≠ 1907 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1911 : m ≠ 1911 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1915 : m ≠ 1915 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1919 : m ≠ 1919 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot1923 : m ≠ 1923 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1927 : m ≠ 1927 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1931 : m ≠ 1931 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1935 : m ≠ 1935 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1939 : m ≠ 1939 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1943 : m ≠ 1943 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1947 : m ≠ 1947 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1951 : m ≠ 1951 := by
    intro hmv
    have hlt : syracuseStep^[16] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 16)
  have hnot1955 : m ≠ 1955 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1959 : m ≠ 1959 := by
    intro hmv
    have hlt : syracuseStep^[16] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 16)
  have hnot1963 : m ≠ 1963 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1967 : m ≠ 1967 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1971 : m ≠ 1971 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1975 : m ≠ 1975 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1979 : m ≠ 1979 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1983 : m ≠ 1983 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot1987 : m ≠ 1987 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1991 : m ≠ 1991 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1995 : m ≠ 1995 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1999 : m ≠ 1999 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2003 : m ≠ 2003 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2007 : m ≠ 2007 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hbase : 1731 ≤ m := rc_min1731X m p hm hmne hmodd hmin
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






lemma rc_min2011X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2011 ≤ m := by
  have hnot1731 : m ≠ 1731 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1735 : m ≠ 1735 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1739 : m ≠ 1739 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1743 : m ≠ 1743 := by
    intro hmv
    have hlt : syracuseStep^[22] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 22)
  have hnot1747 : m ≠ 1747 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1751 : m ≠ 1751 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1755 : m ≠ 1755 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1759 : m ≠ 1759 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1763 : m ≠ 1763 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1767 : m ≠ 1767 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot1771 : m ≠ 1771 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1775 : m ≠ 1775 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot1779 : m ≠ 1779 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1783 : m ≠ 1783 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1787 : m ≠ 1787 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1791 : m ≠ 1791 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot1795 : m ≠ 1795 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1799 : m ≠ 1799 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1803 : m ≠ 1803 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1807 : m ≠ 1807 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1811 : m ≠ 1811 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1815 : m ≠ 1815 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1819 : m ≠ 1819 := by
    intro hmv
    have hlt : syracuseStep^[38] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 38)
  have hnot1823 : m ≠ 1823 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1827 : m ≠ 1827 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1831 : m ≠ 1831 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1835 : m ≠ 1835 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1839 : m ≠ 1839 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1843 : m ≠ 1843 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1847 : m ≠ 1847 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1851 : m ≠ 1851 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1855 : m ≠ 1855 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot1859 : m ≠ 1859 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1863 : m ≠ 1863 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 14)
  have hnot1867 : m ≠ 1867 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1871 : m ≠ 1871 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1875 : m ≠ 1875 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1879 : m ≠ 1879 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1883 : m ≠ 1883 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot1887 : m ≠ 1887 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1891 : m ≠ 1891 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1895 : m ≠ 1895 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot1899 : m ≠ 1899 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1903 : m ≠ 1903 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot1907 : m ≠ 1907 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1911 : m ≠ 1911 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1915 : m ≠ 1915 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1919 : m ≠ 1919 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot1923 : m ≠ 1923 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1927 : m ≠ 1927 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1931 : m ≠ 1931 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1935 : m ≠ 1935 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1939 : m ≠ 1939 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1943 : m ≠ 1943 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1947 : m ≠ 1947 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot1951 : m ≠ 1951 := by
    intro hmv
    have hlt : syracuseStep^[16] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 16)
  have hnot1955 : m ≠ 1955 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1959 : m ≠ 1959 := by
    intro hmv
    have hlt : syracuseStep^[16] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 16)
  have hnot1963 : m ≠ 1963 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1967 : m ≠ 1967 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1971 : m ≠ 1971 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1975 : m ≠ 1975 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1979 : m ≠ 1979 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot1983 : m ≠ 1983 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot1987 : m ≠ 1987 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot1991 : m ≠ 1991 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot1995 : m ≠ 1995 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot1999 : m ≠ 1999 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2003 : m ≠ 2003 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2007 : m ≠ 2007 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hbase : 1731 ≤ m := rc_min1731X m p hm hmne hmodd hmin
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

lemma rc_min2111X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2111 ≤ m := by
  have hnot2011 : m ≠ 2011 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2015 : m ≠ 2015 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot2019 : m ≠ 2019 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2023 : m ≠ 2023 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2027 : m ≠ 2027 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2031 : m ≠ 2031 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot2035 : m ≠ 2035 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2039 : m ≠ 2039 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2043 : m ≠ 2043 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot2047 : m ≠ 2047 := by
    intro hmv
    have hlt : syracuseStep^[36] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 36)
  have hnot2051 : m ≠ 2051 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2055 : m ≠ 2055 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2059 : m ≠ 2059 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2063 : m ≠ 2063 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2067 : m ≠ 2067 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2071 : m ≠ 2071 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2075 : m ≠ 2075 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot2079 : m ≠ 2079 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot2083 : m ≠ 2083 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2087 : m ≠ 2087 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2091 : m ≠ 2091 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2095 : m ≠ 2095 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot2099 : m ≠ 2099 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2103 : m ≠ 2103 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2107 : m ≠ 2107 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hbase : 2011 ≤ m := rc_min2011X m p hm hmne hmodd hmin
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

lemma rc_min2211X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2211 ≤ m := by
  have hnot2111 : m ≠ 2111 := by
    intro hmv
    have hlt : syracuseStep^[50] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 50)
  have hnot2115 : m ≠ 2115 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2119 : m ≠ 2119 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot2123 : m ≠ 2123 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2127 : m ≠ 2127 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2131 : m ≠ 2131 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2135 : m ≠ 2135 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2139 : m ≠ 2139 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot2143 : m ≠ 2143 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2147 : m ≠ 2147 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2151 : m ≠ 2151 := by
    intro hmv
    have hlt : syracuseStep^[27] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 27)
  have hnot2155 : m ≠ 2155 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2159 : m ≠ 2159 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot2163 : m ≠ 2163 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2167 : m ≠ 2167 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2171 : m ≠ 2171 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2175 : m ≠ 2175 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot2179 : m ≠ 2179 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2183 : m ≠ 2183 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2187 : m ≠ 2187 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2191 : m ≠ 2191 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2195 : m ≠ 2195 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2199 : m ≠ 2199 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2203 : m ≠ 2203 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot2207 : m ≠ 2207 := by
    intro hmv
    have hlt : syracuseStep^[17] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 17)
  have hbase : 2111 ≤ m := rc_min2111X m p hm hmne hmodd hmin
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

lemma rc_min2311X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2311 ≤ m := by
  have hnot2211 : m ≠ 2211 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2215 : m ≠ 2215 := by
    intro hmv
    have hlt : syracuseStep^[27] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 27)
  have hnot2219 : m ≠ 2219 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2223 : m ≠ 2223 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2227 : m ≠ 2227 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2231 : m ≠ 2231 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2235 : m ≠ 2235 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2239 : m ≠ 2239 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot2243 : m ≠ 2243 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2247 : m ≠ 2247 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2251 : m ≠ 2251 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2255 : m ≠ 2255 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot2259 : m ≠ 2259 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2263 : m ≠ 2263 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2267 : m ≠ 2267 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2271 : m ≠ 2271 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot2275 : m ≠ 2275 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2279 : m ≠ 2279 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot2283 : m ≠ 2283 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2287 : m ≠ 2287 := by
    intro hmv
    have hlt : syracuseStep^[31] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 31)
  have hnot2291 : m ≠ 2291 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2295 : m ≠ 2295 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2299 : m ≠ 2299 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot2303 : m ≠ 2303 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot2307 : m ≠ 2307 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hbase : 2211 ≤ m := rc_min2211X m p hm hmne hmodd hmin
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

lemma rc_min2411X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2411 ≤ m := by
  have hnot2311 : m ≠ 2311 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2315 : m ≠ 2315 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2319 : m ≠ 2319 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2323 : m ≠ 2323 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2327 : m ≠ 2327 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2331 : m ≠ 2331 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot2335 : m ≠ 2335 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2339 : m ≠ 2339 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2343 : m ≠ 2343 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2347 : m ≠ 2347 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2351 : m ≠ 2351 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot2355 : m ≠ 2355 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2359 : m ≠ 2359 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2363 : m ≠ 2363 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2367 : m ≠ 2367 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot2371 : m ≠ 2371 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2375 : m ≠ 2375 := by
    intro hmv
    have hlt : syracuseStep^[17] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 17)
  have hnot2379 : m ≠ 2379 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2383 : m ≠ 2383 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2387 : m ≠ 2387 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2391 : m ≠ 2391 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2395 : m ≠ 2395 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2399 : m ≠ 2399 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2403 : m ≠ 2403 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2407 : m ≠ 2407 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hbase : 2311 ≤ m := rc_min2311X m p hm hmne hmodd hmin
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


lemma rc_min2511Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2511 ≤ m := by
  have hnot2411 : m ≠ 2411 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2415 : m ≠ 2415 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2419 : m ≠ 2419 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2423 : m ≠ 2423 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2427 : m ≠ 2427 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2431 : m ≠ 2431 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot2435 : m ≠ 2435 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2439 : m ≠ 2439 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2443 : m ≠ 2443 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2447 : m ≠ 2447 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2451 : m ≠ 2451 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2455 : m ≠ 2455 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2459 : m ≠ 2459 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot2463 : m ≠ 2463 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot2467 : m ≠ 2467 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2471 : m ≠ 2471 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2475 : m ≠ 2475 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2479 : m ≠ 2479 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2483 : m ≠ 2483 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2487 : m ≠ 2487 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2491 : m ≠ 2491 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2495 : m ≠ 2495 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot2499 : m ≠ 2499 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2503 : m ≠ 2503 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2507 : m ≠ 2507 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hbase : 2411 ≤ m := rc_min2411X m p hm hmne hmodd hmin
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




lemma rc_min2511X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2511 ≤ m := rc_min2511Y m p hm hmne hmodd hmin
lemma rc_min2651X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2651 ≤ m := by
  have hnot2511 : m ≠ 2511 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot2515 : m ≠ 2515 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2519 : m ≠ 2519 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2523 : m ≠ 2523 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2527 : m ≠ 2527 := by
    intro hmv
    have hlt : syracuseStep^[16] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 16)
  have hnot2531 : m ≠ 2531 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2535 : m ≠ 2535 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot2539 : m ≠ 2539 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2543 : m ≠ 2543 := by
    intro hmv
    have hlt : syracuseStep^[17] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 17)
  have hnot2547 : m ≠ 2547 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2551 : m ≠ 2551 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2555 : m ≠ 2555 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2559 : m ≠ 2559 := by
    intro hmv
    have hlt : syracuseStep^[25] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 25)
  have hnot2563 : m ≠ 2563 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2567 : m ≠ 2567 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2571 : m ≠ 2571 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2575 : m ≠ 2575 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2579 : m ≠ 2579 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2583 : m ≠ 2583 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2587 : m ≠ 2587 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot2591 : m ≠ 2591 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot2595 : m ≠ 2595 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2599 : m ≠ 2599 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2603 : m ≠ 2603 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2607 : m ≠ 2607 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot2611 : m ≠ 2611 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2615 : m ≠ 2615 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2619 : m ≠ 2619 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2623 : m ≠ 2623 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2627 : m ≠ 2627 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2631 : m ≠ 2631 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2635 : m ≠ 2635 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2639 : m ≠ 2639 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2643 : m ≠ 2643 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2647 : m ≠ 2647 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hbase : 2511 ≤ m := rc_min2511X m p hm hmne hmodd hmin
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

lemma rc_min2851X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2851 ≤ m := by
  have hnot2651 : m ≠ 2651 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot2655 : m ≠ 2655 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2659 : m ≠ 2659 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2663 : m ≠ 2663 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot2667 : m ≠ 2667 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2671 : m ≠ 2671 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot2675 : m ≠ 2675 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2679 : m ≠ 2679 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2683 : m ≠ 2683 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2687 : m ≠ 2687 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot2691 : m ≠ 2691 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2695 : m ≠ 2695 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2699 : m ≠ 2699 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2703 : m ≠ 2703 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2707 : m ≠ 2707 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2711 : m ≠ 2711 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2715 : m ≠ 2715 := by
    intro hmv
    have hlt : syracuseStep^[20] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 20)
  have hnot2719 : m ≠ 2719 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot2723 : m ≠ 2723 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2727 : m ≠ 2727 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot2731 : m ≠ 2731 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2735 : m ≠ 2735 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2739 : m ≠ 2739 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2743 : m ≠ 2743 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2747 : m ≠ 2747 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2751 : m ≠ 2751 := by
    intro hmv
    have hlt : syracuseStep^[27] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 27)
  have hnot2755 : m ≠ 2755 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2759 : m ≠ 2759 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2763 : m ≠ 2763 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2767 : m ≠ 2767 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot2771 : m ≠ 2771 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2775 : m ≠ 2775 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2779 : m ≠ 2779 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2783 : m ≠ 2783 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2787 : m ≠ 2787 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2791 : m ≠ 2791 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot2795 : m ≠ 2795 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2799 : m ≠ 2799 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot2803 : m ≠ 2803 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2807 : m ≠ 2807 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2811 : m ≠ 2811 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot2815 : m ≠ 2815 := by
    intro hmv
    have hlt : syracuseStep^[17] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 17)
  have hnot2819 : m ≠ 2819 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2823 : m ≠ 2823 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2827 : m ≠ 2827 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2831 : m ≠ 2831 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2835 : m ≠ 2835 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2839 : m ≠ 2839 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2843 : m ≠ 2843 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 14)
  have hnot2847 : m ≠ 2847 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hbase : 2651 ≤ m := rc_min2651X m p hm hmne hmodd hmin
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

lemma rc_min3011X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3011 ≤ m := by
  have hnot2851 : m ≠ 2851 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2855 : m ≠ 2855 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2859 : m ≠ 2859 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2863 : m ≠ 2863 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2867 : m ≠ 2867 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2871 : m ≠ 2871 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2875 : m ≠ 2875 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2879 : m ≠ 2879 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot2883 : m ≠ 2883 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2887 : m ≠ 2887 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot2891 : m ≠ 2891 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2895 : m ≠ 2895 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2899 : m ≠ 2899 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2903 : m ≠ 2903 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2907 : m ≠ 2907 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot2911 : m ≠ 2911 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2915 : m ≠ 2915 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2919 : m ≠ 2919 := by
    intro hmv
    have hlt : syracuseStep^[16] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 16)
  have hnot2923 : m ≠ 2923 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2927 : m ≠ 2927 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot2931 : m ≠ 2931 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2935 : m ≠ 2935 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2939 : m ≠ 2939 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2943 : m ≠ 2943 := by
    intro hmv
    have hlt : syracuseStep^[18] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 18)
  have hnot2947 : m ≠ 2947 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2951 : m ≠ 2951 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2955 : m ≠ 2955 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2959 : m ≠ 2959 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot2963 : m ≠ 2963 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2967 : m ≠ 2967 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2971 : m ≠ 2971 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot2975 : m ≠ 2975 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot2979 : m ≠ 2979 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2983 : m ≠ 2983 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot2987 : m ≠ 2987 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot2991 : m ≠ 2991 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot2995 : m ≠ 2995 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot2999 : m ≠ 2999 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3003 : m ≠ 3003 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3007 : m ≠ 3007 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hbase : 2851 ≤ m := rc_min2851X m p hm hmne hmodd hmin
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

lemma rc_min3111X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3111 ≤ m := by
  have hnot3011 : m ≠ 3011 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3015 : m ≠ 3015 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3019 : m ≠ 3019 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3023 : m ≠ 3023 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3027 : m ≠ 3027 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3031 : m ≠ 3031 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3035 : m ≠ 3035 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3039 : m ≠ 3039 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot3043 : m ≠ 3043 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3047 : m ≠ 3047 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3051 : m ≠ 3051 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3055 : m ≠ 3055 := by
    intro hmv
    have hlt : syracuseStep^[18] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 18)
  have hnot3059 : m ≠ 3059 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3063 : m ≠ 3063 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3067 : m ≠ 3067 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot3071 : m ≠ 3071 := by
    intro hmv
    have hlt : syracuseStep^[34] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 34)
  have hnot3075 : m ≠ 3075 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3079 : m ≠ 3079 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3083 : m ≠ 3083 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3087 : m ≠ 3087 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3091 : m ≠ 3091 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3095 : m ≠ 3095 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3099 : m ≠ 3099 := by
    intro hmv
    have hlt : syracuseStep^[19] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 19)
  have hnot3103 : m ≠ 3103 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot3107 : m ≠ 3107 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hbase : 3011 ≤ m := rc_min3011X m p hm hmne hmodd hmin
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

lemma rc_min3211X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3211 ≤ m := by
  have hnot3111 : m ≠ 3111 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3115 : m ≠ 3115 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3119 : m ≠ 3119 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot3123 : m ≠ 3123 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3127 : m ≠ 3127 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3131 : m ≠ 3131 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3135 : m ≠ 3135 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot3139 : m ≠ 3139 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3143 : m ≠ 3143 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot3147 : m ≠ 3147 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3151 : m ≠ 3151 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3155 : m ≠ 3155 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3159 : m ≠ 3159 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3163 : m ≠ 3163 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot3167 : m ≠ 3167 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3171 : m ≠ 3171 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3175 : m ≠ 3175 := by
    intro hmv
    have hlt : syracuseStep^[25] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 25)
  have hnot3179 : m ≠ 3179 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3183 : m ≠ 3183 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot3187 : m ≠ 3187 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3191 : m ≠ 3191 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3195 : m ≠ 3195 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3199 : m ≠ 3199 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot3203 : m ≠ 3203 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3207 : m ≠ 3207 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hbase : 3111 ≤ m := rc_min3111X m p hm hmne hmodd hmin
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

lemma rc_min3311X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3311 ≤ m := by
  have hnot3211 : m ≠ 3211 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3215 : m ≠ 3215 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3219 : m ≠ 3219 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3223 : m ≠ 3223 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3227 : m ≠ 3227 := by
    intro hmv
    have hlt : syracuseStep^[25] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 25)
  have hnot3231 : m ≠ 3231 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 14)
  have hnot3235 : m ≠ 3235 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3239 : m ≠ 3239 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot3243 : m ≠ 3243 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3247 : m ≠ 3247 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3251 : m ≠ 3251 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3255 : m ≠ 3255 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3259 : m ≠ 3259 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3263 : m ≠ 3263 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot3267 : m ≠ 3267 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3271 : m ≠ 3271 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3275 : m ≠ 3275 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3279 : m ≠ 3279 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot3283 : m ≠ 3283 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3287 : m ≠ 3287 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3291 : m ≠ 3291 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3295 : m ≠ 3295 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot3299 : m ≠ 3299 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3303 : m ≠ 3303 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot3307 : m ≠ 3307 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hbase : 3211 ≤ m := rc_min3211X m p hm hmne hmodd hmin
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

lemma rc_min3411X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3411 ≤ m := by
  have hnot3311 : m ≠ 3311 := by
    intro hmv
    have hlt : syracuseStep^[16] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 16)
  have hnot3315 : m ≠ 3315 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3319 : m ≠ 3319 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3323 : m ≠ 3323 := by
    intro hmv
    have hlt : syracuseStep^[26] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 26)
  have hnot3327 : m ≠ 3327 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot3331 : m ≠ 3331 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3335 : m ≠ 3335 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3339 : m ≠ 3339 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3343 : m ≠ 3343 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3347 : m ≠ 3347 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3351 : m ≠ 3351 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3355 : m ≠ 3355 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 13)
  have hnot3359 : m ≠ 3359 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3363 : m ≠ 3363 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3367 : m ≠ 3367 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3371 : m ≠ 3371 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3375 : m ≠ 3375 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot3379 : m ≠ 3379 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3383 : m ≠ 3383 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3387 : m ≠ 3387 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3391 : m ≠ 3391 := by
    intro hmv
    have hlt : syracuseStep^[18] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 18)
  have hnot3395 : m ≠ 3395 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3399 : m ≠ 3399 := by
    intro hmv
    have hlt : syracuseStep^[30] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 30)
  have hnot3403 : m ≠ 3403 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3407 : m ≠ 3407 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hbase : 3311 ≤ m := rc_min3311X m p hm hmne hmodd hmin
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

lemma rc_min3511X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3511 ≤ m := by
  have hnot3411 : m ≠ 3411 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3415 : m ≠ 3415 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3419 : m ≠ 3419 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3423 : m ≠ 3423 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3427 : m ≠ 3427 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3431 : m ≠ 3431 := by
    intro hmv
    have hlt : syracuseStep^[29] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 29)
  have hnot3435 : m ≠ 3435 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3439 : m ≠ 3439 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3443 : m ≠ 3443 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3447 : m ≠ 3447 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3451 : m ≠ 3451 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3455 : m ≠ 3455 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot3459 : m ≠ 3459 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3463 : m ≠ 3463 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3467 : m ≠ 3467 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3471 : m ≠ 3471 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3475 : m ≠ 3475 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3479 : m ≠ 3479 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3483 : m ≠ 3483 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot3487 : m ≠ 3487 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot3491 : m ≠ 3491 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3495 : m ≠ 3495 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3499 : m ≠ 3499 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3503 : m ≠ 3503 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3507 : m ≠ 3507 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hbase : 3411 ≤ m := rc_min3411X m p hm hmne hmodd hmin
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

lemma rc_min3611X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3611 ≤ m := by
  have hnot3511 : m ≠ 3511 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3515 : m ≠ 3515 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3519 : m ≠ 3519 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot3523 : m ≠ 3523 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3527 : m ≠ 3527 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3531 : m ≠ 3531 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3535 : m ≠ 3535 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot3539 : m ≠ 3539 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3543 : m ≠ 3543 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3547 : m ≠ 3547 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3551 : m ≠ 3551 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot3555 : m ≠ 3555 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3559 : m ≠ 3559 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot3563 : m ≠ 3563 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3567 : m ≠ 3567 := by
    intro hmv
    have hlt : syracuseStep^[22] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 22)
  have hnot3571 : m ≠ 3571 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3575 : m ≠ 3575 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3579 : m ≠ 3579 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3583 : m ≠ 3583 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot3587 : m ≠ 3587 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3591 : m ≠ 3591 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3595 : m ≠ 3595 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3599 : m ≠ 3599 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3603 : m ≠ 3603 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3607 : m ≠ 3607 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hbase : 3511 ≤ m := rc_min3511X m p hm hmne hmodd hmin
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

lemma rc_min3711X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3711 ≤ m := by
  have hnot3611 : m ≠ 3611 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot3615 : m ≠ 3615 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot3619 : m ≠ 3619 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3623 : m ≠ 3623 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3627 : m ≠ 3627 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3631 : m ≠ 3631 := by
    intro hmv
    have hlt : syracuseStep^[23] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 23)
  have hnot3635 : m ≠ 3635 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3639 : m ≠ 3639 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3643 : m ≠ 3643 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3647 : m ≠ 3647 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3651 : m ≠ 3651 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3655 : m ≠ 3655 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3659 : m ≠ 3659 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3663 : m ≠ 3663 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3667 : m ≠ 3667 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3671 : m ≠ 3671 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3675 : m ≠ 3675 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot3679 : m ≠ 3679 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3683 : m ≠ 3683 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3687 : m ≠ 3687 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot3691 : m ≠ 3691 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3695 : m ≠ 3695 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot3699 : m ≠ 3699 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3703 : m ≠ 3703 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3707 : m ≠ 3707 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hbase : 3611 ≤ m := rc_min3611X m p hm hmne hmodd hmin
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

lemma rc_min3811X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3811 ≤ m := by
  have hnot3711 : m ≠ 3711 := by
    intro hmv
    have hlt : syracuseStep^[23] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 23)
  have hnot3715 : m ≠ 3715 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3719 : m ≠ 3719 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3723 : m ≠ 3723 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3727 : m ≠ 3727 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3731 : m ≠ 3731 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3735 : m ≠ 3735 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3739 : m ≠ 3739 := by
    intro hmv
    have hlt : syracuseStep^[24] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 24)
  have hnot3743 : m ≠ 3743 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hnot3747 : m ≠ 3747 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3751 : m ≠ 3751 := by
    intro hmv
    have hlt : syracuseStep^[16] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 16)
  have hnot3755 : m ≠ 3755 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3759 : m ≠ 3759 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3763 : m ≠ 3763 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3767 : m ≠ 3767 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3771 : m ≠ 3771 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3775 : m ≠ 3775 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 11)
  have hnot3779 : m ≠ 3779 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3783 : m ≠ 3783 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3787 : m ≠ 3787 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3791 : m ≠ 3791 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot3795 : m ≠ 3795 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3799 : m ≠ 3799 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3803 : m ≠ 3803 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3807 : m ≠ 3807 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hbase : 3711 ≤ m := rc_min3711X m p hm hmne hmodd hmin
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

lemma rc_min3911X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3911 ≤ m := by
  have hnot3811 : m ≠ 3811 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3815 : m ≠ 3815 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 10)
  have hnot3819 : m ≠ 3819 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3823 : m ≠ 3823 := by
    intro hmv
    have hlt : syracuseStep^[20] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 20)
  have hnot3827 : m ≠ 3827 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3831 : m ≠ 3831 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3835 : m ≠ 3835 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot3839 : m ≠ 3839 := by
    intro hmv
    have hlt : syracuseStep^[24] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 24)
  have hnot3843 : m ≠ 3843 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3847 : m ≠ 3847 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3851 : m ≠ 3851 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3855 : m ≠ 3855 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3859 : m ≠ 3859 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3863 : m ≠ 3863 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3867 : m ≠ 3867 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 14)
  have hnot3871 : m ≠ 3871 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 12)
  have hnot3875 : m ≠ 3875 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3879 : m ≠ 3879 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3883 : m ≠ 3883 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3887 : m ≠ 3887 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3891 : m ≠ 3891 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3895 : m ≠ 3895 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3899 : m ≠ 3899 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3903 : m ≠ 3903 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot3907 : m ≠ 3907 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hbase : 3811 ≤ m := rc_min3811X m p hm hmne hmodd hmin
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



lemma rc_min4011Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 4011 ≤ m := by
  have hnot3911 : m ≠ 3911 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 7)
  have hnot3915 : m ≠ 3915 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3919 : m ≠ 3919 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3923 : m ≠ 3923 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3927 : m ≠ 3927 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3931 : m ≠ 3931 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot3935 : m ≠ 3935 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3939 : m ≠ 3939 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3943 : m ≠ 3943 := by
    intro hmv
    have hlt : syracuseStep^[25] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 25)
  have hnot3947 : m ≠ 3947 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3951 : m ≠ 3951 := by
    intro hmv
    have hlt : syracuseStep^[21] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 21)
  have hnot3955 : m ≠ 3955 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3959 : m ≠ 3959 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3963 : m ≠ 3963 := by
    intro hmv
    have hlt : syracuseStep^[5] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 5)
  have hnot3967 : m ≠ 3967 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 8)
  have hnot3971 : m ≠ 3971 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3975 : m ≠ 3975 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3979 : m ≠ 3979 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3983 : m ≠ 3983 := by
    intro hmv
    have hlt : syracuseStep^[4] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 4)
  have hnot3987 : m ≠ 3987 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot3991 : m ≠ 3991 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 3)
  have hnot3995 : m ≠ 3995 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 6)
  have hnot3999 : m ≠ 3999 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 15)
  have hnot4003 : m ≠ 4003 := by
    intro hmv
    have hlt : syracuseStep^[2] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 2)
  have hnot4007 : m ≠ 4007 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    exact (not_le_of_gt hlt) (hmin 9)
  have hbase : 3911 ≤ m := rc_min3911X m p hm hmne hmodd hmin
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




lemma rc_min4011X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 4011 ≤ m := rc_min4011Y m p hm hmne hmodd hmin
lemma rc_min5511X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 5511 ≤ m := by
  have hno : ∀ n ∈ Finset.Ico 4011 5511, n % 4 = 3 →
      ∃ k ∈ Finset.range 51, syracuseStep^[k] n < n := by
    decide +kernel
  have hbase : 4011 ≤ m := rc_min4011X m p hm hmne hmodd hmin
  by_contra hlt
  have hm_lt : m < 5511 := by omega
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
  have hm4 : m % 4 = 3 := by rcases hm8 with h3 | h7 <;> omega
  have hmem : m ∈ Finset.Ico 4011 5511 := by simp [hbase, hm_lt]
  rcases hno m hmem hm4 with ⟨k, hk, hdrop⟩
  exact (not_le_of_gt hdrop) (hmin k)



lemma rc_min7011Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 7011 ≤ m := by
  have hno : ∀ n ∈ Finset.Ico 5511 7011, n % 4 = 3 →
      ∃ k ∈ Finset.range 51, syracuseStep^[k] n < n := by
    decide +kernel
  have hbase : 5511 ≤ m := rc_min5511X m p hm hmne hmodd hmin
  by_contra hlt
  have hm_lt : m < 7011 := by omega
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
  have hm4 : m % 4 = 3 := by rcases hm8 with h3 | h7 <;> omega
  have hmem : m ∈ Finset.Ico 5511 7011 := by simp [hbase, hm_lt]
  rcases hno m hmem hm4 with ⟨k, hk, hdrop⟩
  exact (not_le_of_gt hdrop) (hmin k)





lemma rc_min7011X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 7011 ≤ m := by
  have hno : ∀ n ∈ Finset.Ico 5511 7011, n % 4 = 3 →
      ∃ k ∈ Finset.range 71, syracuseStep^[k] n < n := by
    decide +kernel
  have hbase : 5511 ≤ m := rc_min5511X m p hm hmne hmodd hmin
  by_contra hlt
  have hm_lt : m < 7011 := by omega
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
  have hm4 : m % 4 = 3 := by rcases hm8 with h3 | h7 <;> omega
  have hmem : m ∈ Finset.Ico 5511 7011 := by simp [hbase, hm_lt]
  rcases hno m hmem hm4 with ⟨k, hk, hdrop⟩
  exact (not_le_of_gt hdrop) (hmin k)



lemma rc_min15001Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 15001 ≤ m := by
  have hno : ∀ n ∈ Finset.Ico 7011 15001, n % 4 = 3 →
      ∃ k ∈ Finset.range 71, syracuseStep^[k] n < n := by
    decide +kernel
  have hbase : 7011 ≤ m := rc_min7011X m p hm hmne hmodd hmin
  by_contra hlt
  have hm_lt : m < 15001 := by omega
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
  have hm4 : m % 4 = 3 := by rcases hm8 with h3 | h7 <;> omega
  have hmem : m ∈ Finset.Ico 7011 15001 := by simp [hbase, hm_lt]
  rcases hno m hmem hm4 with ⟨k, hk, hdrop⟩
  exact (not_le_of_gt hdrop) (hmin k)





lemma rc_min15001X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 15001 ≤ m := rc_min15001Y m p hm hmne hmodd hmin
lemma rc_min20001X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 20001 ≤ m := by
  have hno : ∀ n ∈ Finset.Ico 15001 20001, n % 4 = 3 →
      ∃ k ∈ Finset.range 71, syracuseStep^[k] n < n := by
    decide +kernel
  have hbase : 15001 ≤ m := rc_min15001X m p hm hmne hmodd hmin
  by_contra hlt
  have hm_lt : m < 20001 := by omega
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
  have hm4 : m % 4 = 3 := by rcases hm8 with h3 | h7 <;> omega
  have hmem : m ∈ Finset.Ico 15001 20001 := by simp [hbase, hm_lt]
  rcases hno m hmem hm4 with ⟨k, hk, hdrop⟩
  exact (not_le_of_gt hdrop) (hmin k)


lemma rc_min25001X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 25001 ≤ m := by
  have hno : ∀ n ∈ Finset.Ico 20001 25001, n % 4 = 3 →
      ∃ k ∈ Finset.range 71, syracuseStep^[k] n < n := by
    decide +kernel
  have hbase : 20001 ≤ m := rc_min20001X m p hm hmne hmodd hmin
  by_contra hlt
  have hm_lt : m < 25001 := by omega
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
  have hm4 : m % 4 = 3 := by rcases hm8 with h3 | h7 <;> omega
  have hmem : m ∈ Finset.Ico 20001 25001 := by simp [hbase, hm_lt]
  rcases hno m hmem hm4 with ⟨k, hk, hdrop⟩
  exact (not_le_of_gt hdrop) (hmin k)



lemma rc_min30001Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 30001 ≤ m := by
  have hno : ∀ n ∈ Finset.Ico 25001 30001, n % 4 = 3 →
      ∃ k ∈ Finset.range 71, syracuseStep^[k] n < n := by
    decide +kernel
  have hbase : 25001 ≤ m := rc_min25001X m p hm hmne hmodd hmin
  by_contra hlt
  have hm_lt : m < 30001 := by omega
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
  have hm4 : m % 4 = 3 := by rcases hm8 with h3 | h7 <;> omega
  have hmem : m ∈ Finset.Ico 25001 30001 := by simp [hbase, hm_lt]
  rcases hno m hmem hm4 with ⟨k, hk, hdrop⟩
  exact (not_le_of_gt hdrop) (hmin k)





lemma rc_min30001X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 30001 ≤ m := by
  have hno : ∀ n ∈ Finset.Ico 25001 30001, n % 4 = 3 →
      ∃ k ∈ Finset.range 71, syracuseStep^[k] n < n := by
    decide +kernel
  have hbase : 25001 ≤ m := rc_min25001X m p hm hmne hmodd hmin
  by_contra hlt
  have hm_lt : m < 30001 := by omega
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
  have hm4 : m % 4 = 3 := by rcases hm8 with h3 | h7 <;> omega
  have hmem : m ∈ Finset.Ico 25001 30001 := by simp [hbase, hm_lt]
  rcases hno m hmem hm4 with ⟨k, hk, hdrop⟩
  exact (not_le_of_gt hdrop) (hmin k)



lemma rc_min40001Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 40001 ≤ m := by
  have hno : ∀ n ∈ Finset.Ico 30001 40001, n % 4 = 3 →
      ∃ k ∈ Finset.range 101, syracuseStep^[k] n < n := by
    decide +kernel
  have hbase : 30001 ≤ m := rc_min30001X m p hm hmne hmodd hmin
  by_contra hlt
  have hm_lt : m < 40001 := by omega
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
  have hm4 : m % 4 = 3 := by rcases hm8 with h3 | h7 <;> omega
  have hmem : m ∈ Finset.Ico 30001 40001 := by simp [hbase, hm_lt]
  rcases hno m hmem hm4 with ⟨k, hk, hdrop⟩
  exact (not_le_of_gt hdrop) (hmin k)






theorem solution (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    3751 * B ≤ 5287 * A := by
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
  have hm40001 : 40001 ≤ m := rc_min40001Y m p hm hmne hmodd hmin
  have hpoint : ∀ i ∈ Finset.range p, 40001 * (3 * syracuseStep^[i] m + 1) ≤
      120004 * syracuseStep^[i] m := by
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
  have htmp : (40001 ^ p * 2 ^ K) * (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
      120004 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [f, K, mul_comm, mul_left_comm, mul_assoc] using hprod
  have hbase : 2 ^ K * 40001 ^ p ≤ 120004 ^ p := by
    have hh : 40001 ^ p * 2 ^ K ≤ 120004 ^ p := Nat.le_of_mul_le_mul_right htmp hP
    simpa [mul_comm] using hh
  have hup : 9038 * K ≤ 14325 * p := by
    apply ratio_boundB K p 9038 14325 40001 120004 hp (by norm_num) (by norm_num) hbase
    norm_num
  have harith : ∀ a b c k pp : ℕ, a + b + c = pp → a + 2 * b + 3 * c ≤ k →
      9038 * k ≤ 14325 * pp → 3751 * b ≤ 5287 * a := by
    intro a b c k pp h1 h2 h3
    omega
  exact harith A B C K p hpart hlo hup
