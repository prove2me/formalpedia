-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_valuation_sum_upper_bound_eight_fifths
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T19:23:25.751152+00:00
-- url     : https://prove2.me/submissions/ace53049-6b50-4b04-a720-ee801bb6205d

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

lemma rc_main (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let D := (Finset.filter (fun i => ¬ f i = 1) (Finset.range p)).card
    3 ^ A * 5 ^ D * 2 ^ (∑ i ∈ Finset.range p, f i) ≤ 10 ^ A * 16 ^ D := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let D := (Finset.filter (fun i => ¬ f i = 1) (Finset.range p)).card
  let K := ∑ i ∈ Finset.range p, f i
  have hpoint : ∀ i ∈ Finset.range p,
      (if f i = 1 then 3 else 5) * (3 * syracuseStep^[i] m + 1) ≤
        (if f i = 1 then 10 else 16) * syracuseStep^[i] m := by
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
      have hf2 : 2 ≤ f i := by omega
      dsimp [f] at hf2
      exact rc_bge2 (syracuseStep^[i] m) hodd hx1 hf2
  have hprod := Finset.prod_le_prod (fun i hi => Nat.zero_le _) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  rw [prod_cycle m p hm hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range p, syracuseStep^[i] m := by
    apply Finset.prod_pos
    intro i hi
    exact rc_var_pos m i hm
  have hprod' : ((∏ i ∈ Finset.range p, if f i = 1 then (3 : ℕ) else 5) * 2 ^ K) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
      (∏ i ∈ Finset.range p, if f i = 1 then (10 : ℕ) else 16) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [K, mul_assoc] using hprod
  have hcancel : (∏ i ∈ Finset.range p, if f i = 1 then (3 : ℕ) else 5) * 2 ^ K ≤
      (∏ i ∈ Finset.range p, if f i = 1 then (10 : ℕ) else 16) :=
    Nat.le_of_mul_le_mul_right hprod' hP
  have hd := rc_ite_count (Finset.range p) (fun i => f i = 1) 3 5
  have hu := rc_ite_count (Finset.range p) (fun i => f i = 1) 10 16
  rw [hd, hu] at hcancel
  simpa [A, D, K] using hcancel

lemma rc_final (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let D := (Finset.filter (fun i => ¬ f i = 1) (Finset.range p)).card
    3 ^ A * 5 ^ D ≤ 5 ^ A * 4 ^ D := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let D := (Finset.filter (fun i => ¬ f i = 1) (Finset.range p)).card
  let K := ∑ i ∈ Finset.range p, f i
  have hAD : A + D = p := by
    simpa [A, D] using (Finset.card_filter_add_card_filter_not (s := Finset.range p) (fun i => f i = 1))
  have hpoint2 : ∀ i ∈ Finset.range p, (if f i = 1 then 1 else 2) ≤ f i := by
    intro i hi
    have hodd := iterate_odd m i hmodd
    have hfp : 1 ≤ f i := by
      dsimp [f]
      exact pm_fact_ge_one hodd
    by_cases hf1 : f i = 1
    · simp [hf1]
    · simp [hf1]
      omega
  have hsum2 := Finset.sum_le_sum hpoint2
  have hsumg : (∑ i ∈ Finset.range p, (if f i = 1 then (1 : ℕ) else 2)) = p + D := by
    calc
      (∑ i ∈ Finset.range p, (if f i = 1 then (1 : ℕ) else 2))
          = (∑ i ∈ Finset.range p, (1 + (if f i = 1 then 0 else 1))) := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases hf1 : f i = 1 <;> simp [hf1]
      _ = (∑ i ∈ Finset.range p, (1 : ℕ)) +
            ∑ i ∈ Finset.range p, (if f i = 1 then 0 else 1) := by rw [Finset.sum_add_distrib]
      _ = p + D := by
        rw [show (∑ i ∈ Finset.range p, (1 : ℕ)) = p by simp]
        have hbool : (∑ i ∈ Finset.range p, if f i = 1 then (0 : ℕ) else 1) =
            ∑ i ∈ Finset.range p, if ¬ f i = 1 then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases hf : f i = 1 <;> simp [hf]
        rw [hbool]
        rw [Finset.sum_boole (fun i => ¬ f i = 1) (Finset.range p)]
        rfl
  have hK : p + D ≤ K := by
    rw [← hsumg]
    simpa [K] using hsum2
  have hpow : 2 ^ (p + D) ≤ 2 ^ K :=
    pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hK
  have hmain := rc_main m p hm hmne hmodd hcyc hmin
  have hstep : 3 ^ A * 5 ^ D * 2 ^ (p + D) ≤ 10 ^ A * 16 ^ D := by
    have hmul := Nat.mul_le_mul_left (3 ^ A * 5 ^ D) hpow
    have hmain' : 3 ^ A * 5 ^ D * 2 ^ K ≤ 10 ^ A * 16 ^ D := by
      simpa [f, A, D, K] using hmain
    exact le_trans hmul hmain'
  have hfacpos : 0 < 2 ^ A * 4 ^ D := by positivity
  have hpD : p + D = A + 2 * D := by omega
  rw [hpD] at hstep
  have hrewrite : (2 ^ A * 4 ^ D) * (3 ^ A * 5 ^ D) ≤
      (2 ^ A * 4 ^ D) * (5 ^ A * 4 ^ D) := by
    calc
      (2 ^ A * 4 ^ D) * (3 ^ A * 5 ^ D)
          = 3 ^ A * 5 ^ D * 2 ^ (A + 2 * D) := by
              rw [pow_add, pow_mul]
              norm_num
              ring
      _ ≤ 10 ^ A * 16 ^ D := hstep
      _ = (2 ^ A * 4 ^ D) * (5 ^ A * 4 ^ D) := by
              rw [show (10 : ℕ) = 2 * 5 by norm_num, show (16 : ℕ) = 4 * 4 by norm_num]
              rw [mul_pow, mul_pow]
              ring
  exact Nat.le_of_mul_le_mul_left hrewrite hfacpos

lemma rc_K_upper_old (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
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

lemma rc_K_upper2_old (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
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

lemma rc_K_upper3_old (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    8 * K ≤ 13 * p := by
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
  have hm15 : 15 ≤ m := by
    rcases hmodd with ⟨k, hk⟩
    omega
  have hpoint : ∀ i ∈ Finset.range p, 45 * (3 * syracuseStep^[i] m + 1) ≤
      138 * syracuseStep^[i] m := by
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
  have hprod' : 45 ^ p * (2 ^ K * (∏ i ∈ Finset.range p, syracuseStep^[i] m)) ≤
      138 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [K, mul_assoc] using hprod
  have hbase : 45 ^ p * 2 ^ K ≤ 138 ^ p := by
    have htmp : (45 ^ p * 2 ^ K) * (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
        138 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
      simpa [mul_assoc] using hprod'
    exact Nat.le_of_mul_le_mul_right htmp hP
  have hbase8 : (45 ^ p) ^ 8 * (2 ^ K) ^ 8 ≤ (138 ^ p) ^ 8 := by
    have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 45 ^ p * 2 ^ K) hbase 8
    simpa [mul_pow] using h8
  by_contra hnotK
  have hlt : 13 * p < 8 * K := Nat.lt_of_not_ge hnotK
  have h2lt : 2 ^ (13 * p) < 2 ^ (8 * K) := pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) hlt
  have h2K8 : (2 ^ K) ^ 8 = 256 ^ K := by
    rw [← pow_mul, show K * 8 = 8 * K by omega, pow_mul]
    norm_num
  have h2p13 : 2 ^ (13 * p) = 8192 ^ p := by rw [pow_mul]; norm_num
  have h2ltK : 2 ^ (13 * p) < (2 ^ K) ^ 8 := by
    rw [h2p13, h2K8]
    simpa [pow_mul] using h2lt
  have hmid : (45 ^ p) ^ 8 * 2 ^ (13 * p) < (45 ^ p) ^ 8 * (2 ^ K) ^ 8 :=
    Nat.mul_lt_mul_of_pos_left h2ltK (pow_pos (pow_pos (by norm_num : (0 : ℕ) < 45) p) 8)
  have h45p8 : (45 ^ p) ^ 8 = (45 ^ 8) ^ p := by
    rw [← pow_mul, show p * 8 = 8 * p by omega, pow_mul]
  have h138p8 : (138 ^ p) ^ 8 = (138 ^ 8) ^ p := by
    rw [← pow_mul, show p * 8 = 8 * p by omega, pow_mul]
  have hbig : (138 ^ p) ^ 8 < (45 ^ p) ^ 8 * 2 ^ (13 * p) := by
    rw [h45p8, h138p8, h2p13, ← mul_pow]
    norm_num
    have hpw : (131532383853732096 : ℕ) ^ p < 137749507200000000 ^ p :=
      pow_lt_pow_left₀ (by norm_num : (131532383853732096 : ℕ) < 137749507200000000)
        (by norm_num : (0 : ℕ) ≤ 131532383853732096) (by omega : p ≠ 0)
    exact hpw
  exact (not_lt_of_ge (le_trans (le_of_lt hmid) hbase8) hbig).elim

theorem solution (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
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
