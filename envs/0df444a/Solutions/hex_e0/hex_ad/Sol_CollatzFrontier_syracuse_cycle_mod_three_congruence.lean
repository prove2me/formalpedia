-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_mod_three_congruence
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T18:33:07.673388+00:00
-- url     : https://prove2.me/submissions/5052630e-c4d1-4cf9-a420-df3734e45bd6

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0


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

theorem solution (m p : ℕ) (hm : 0 < m) (hcyc : syracuseStep^[p] m = m) :
    (2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
      (∏ i ∈ Finset.range p, syracuseStep^[i] m)) % 3 = 1 ∧
    ∀ i ∈ Finset.range p, syracuseStep^[i] m % 3 ≠ 0 := by
  exact ⟨prod_mod_three m p hm hcyc, nodiv_cycle m p hm hcyc⟩
