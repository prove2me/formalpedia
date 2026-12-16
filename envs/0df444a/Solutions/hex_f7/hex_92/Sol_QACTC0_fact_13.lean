-- Prove2me | solution 1 for QACTC0.fact_13
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T03:21:38.651667+00:00
-- url     : https://prove2.me/submissions/1bfea052-62a9-4429-a429-5fa224b08952

import Mathlib

set_option autoImplicit false

/-- Direct proof of the Open milestone `QACTC0.fact_13` (HWWY94 Lemma 1).
The modulus is the least `m ≥ 2` with injective residues on `S`.  Minimality makes
`lcm(1,…,m−1)` divide the product of all pairwise differences, whose size is at
most `n^{|S|²}`; Mathlib's Chebyshev bound `ψ(x) ≥ x log 2 − log(x+1)` then gives
`m = O(|S|² log n)`.  The absolute constant is `100`. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n →
      ∃ m : ℕ, S.card ≤ m ∧ (m : ℝ) ≤ C * (S.card : ℝ) ^ 2 * Real.log n ∧
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i % m ≠ j % m := by
  refine ⟨100, by norm_num, ?_⟩
  intro n hn S hS
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  by_cases hk_small : S.card ≤ 1
  · refine ⟨S.card, le_rfl, ?_, ?_⟩
    · have hcard : S.card = 0 ∨ S.card = 1 := by omega
      rcases hcard with hcard0 | hcard1
      · rw [hcard0]; norm_num
      · rw [hcard1]; norm_num
        have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
        nlinarith [Real.log_two_gt_d9, hlogn_ge]
    · intro i hi j hj hij hmod
      exact hij (Finset.card_le_one.mp hk_small i hi j hj)
  · have hk2 : 2 ≤ S.card := by omega
    have hGood_n1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i % (n + 1) ≠ j % (n + 1) := by
      intro i hi j hj hij hmod
      have hi_le : i ≤ n := (Finset.mem_Icc.mp (hS hi)).2
      have hj_le : j ≤ n := (Finset.mem_Icc.mp (hS hj)).2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact hij hmod
    have hex : ∃ m : ℕ, 2 ≤ m ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → i % m ≠ j % m) := ⟨n + 1, by omega, hGood_n1⟩
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    have hm2 : 2 ≤ m := hm_spec.1
    have hm_good : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i % m ≠ j % m := hm_spec.2
    have hm_card : S.card ≤ m := by
      let f : {i // i ∈ S} → Fin m := fun i => ⟨i.1 % m, Nat.mod_lt _ (by omega)⟩
      have hf : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        by_contra hne
        have hbad := hm_good a.1 a.2 b.1 b.2 hne
        apply hbad
        exact congrArg Fin.val hab
      have hc := Fintype.card_le_of_injective f hf
      simpa using hc
    have hm_min : ∀ q : ℕ, 2 ≤ q → q < m →
        ¬ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → i % q ≠ j % q) := by
      intro q hq2 hlt hgood
      exact (Nat.find_min hex hlt) ⟨hq2, hgood⟩
    let P : ℕ := ∏ i ∈ S, ∏ j ∈ S.filter (fun j => j ≠ i), (max i j - min i j)
    have hP_pos : 0 < P := by
      dsimp [P]
      apply Finset.prod_pos
      intro i hi
      apply Finset.prod_pos
      intro j hj
      have hji : j ≠ i := (Finset.mem_filter.mp hj).2
      have : min i j < max i j := by omega
      omega
    have hL_dvd_P : (m - 1).lcmUpto ∣ P := by
      rw [Nat.lcmUpto]
      apply Finset.lcm_dvd
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqle : q ≤ m - 1 := (Finset.mem_Icc.mp hq).2
      by_cases hqeq : q = 1
      · subst q
        simp
      · have hq2 : 2 ≤ q := by omega
        have hqlt : q < m := by omega
        have hnot := hm_min q hq2 hqlt
        push Not at hnot
        rcases hnot with ⟨i, hi, j, hj, hij, hmod⟩
        have hdvd : q ∣ max i j - min i j := by
          by_cases hijle : i ≤ j
          · have hme : i ≡ j [MOD q] := hmod
            have hdiv := (Nat.modEq_iff_dvd' hijle).mp hme
            simpa [max_eq_right hijle, min_eq_left hijle] using hdiv
          · have hjle : j ≤ i := by omega
            have hme : j ≡ i [MOD q] := by exact hmod.symm
            have hdiv := (Nat.modEq_iff_dvd' hjle).mp hme
            simpa [max_eq_left hjle, min_eq_right hjle] using hdiv
        have hinner : max i j - min i j ∣ ∏ x ∈ S.filter (fun x => x ≠ i), (max i x - min i x) :=
          Finset.dvd_prod_of_mem (s := S.filter (fun x => x ≠ i)) (fun x => max i x - min i x) (a := j) (by simpa [Ne.symm hij] using hj)
        have houter : (∏ b ∈ S.filter (fun b => b ≠ i), (max i b - min i b)) ∣ P := by
          simpa only [P] using
            (Finset.dvd_prod_of_mem (s := S) (fun a => ∏ b ∈ S.filter (fun b => b ≠ a), (max a b - min a b)) hi)
        exact hdvd.trans (hinner.trans houter)
    have hP_le : P ≤ n ^ (S.card ^ 2) := by
      calc
        P = (∏ a ∈ S, ∏ b ∈ S.filter (fun b => b ≠ a), (max a b - min a b)) := by rfl
        _ ≤ ∏ a ∈ S, ∏ b ∈ S.filter (fun b => b ≠ a), n := by
              apply Finset.prod_le_prod
              · intro i hi
                positivity
              · intro i hi
                apply Finset.prod_le_prod
                · intro j hj
                  positivity
                · intro j hj
                  have hi_le : i ≤ n := (Finset.mem_Icc.mp (hS hi)).2
                  have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
                  have hj_le : j ≤ n := (Finset.mem_Icc.mp (hS hjS)).2
                  omega
        _ = n ^ (∑ a ∈ S, (S.filter (fun b => b ≠ a)).card) := by
              simp only [Finset.prod_const]
              rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ n ^ (S.card ^ 2) := by
              apply Nat.pow_le_pow_right (by omega : 1 ≤ n)
              calc
                (∑ i ∈ S, (S.filter (fun j => j ≠ i)).card)
                    ≤ ∑ i ∈ S, S.card := by
                      apply Finset.sum_le_sum
                      intro i hi
                      exact Finset.card_le_card (Finset.filter_subset _ _)
                _ = S.card * S.card := by simp
                _ = S.card ^ 2 := by ring
    have hL_le_P : (m - 1).lcmUpto ≤ P := Nat.le_of_dvd hP_pos hL_dvd_P
    have hlogL_le_logP : Real.log ((m - 1).lcmUpto : ℝ) ≤ Real.log (P : ℝ) := by
      have hLposR : (0 : ℝ) < ((m - 1).lcmUpto : ℝ) := by exact_mod_cast Nat.lcmUpto_pos (m - 1)
      have hLleR : ((m - 1).lcmUpto : ℝ) ≤ (P : ℝ) := by exact_mod_cast hL_le_P
      exact Real.log_le_log hLposR hLleR
    have hlogP_le : Real.log (P : ℝ) ≤ (S.card : ℝ) ^ 2 * Real.log n := by
      have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
      have hPleR : (P : ℝ) ≤ (n ^ (S.card ^ 2) : ℝ) := by exact_mod_cast hP_le
      have h := Real.log_le_log hPposR hPleR
      rw [Real.log_pow] at h
      simpa using h
    have hpsi_upper : Chebyshev.psi ((m - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) ^ 2 * Real.log n := by
      rw [Chebyshev.psi_eq_log_lcmUpto]
      exact hlogL_le_logP.trans hlogP_le
    have hpsi_lower : ((m - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (m : ℝ)
        ≤ Chebyshev.psi ((m - 1 : ℕ) : ℝ) := by
      have h := Chebyshev.psi_ge (m - 1)
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        norm_num [Nat.cast_sub (by omega : 1 ≤ m)]
      simpa [hcast] using h
    have hlog_succ : ∀ r : ℕ, 7 ≤ r → Real.log (r + 1 : ℝ) ≤ ((r : ℝ) / 2) * Real.log 2 := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
          norm_num
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      | succ r hr ih =>
          have hcast_r : ((r + 1 : ℕ) : ℝ) + 1 = ((r + 2 : ℕ) : ℝ) := by norm_num [Nat.cast_add]; ring_nf
          have ih' : Real.log ((r + 1 : ℕ) : ℝ) ≤ ((r : ℝ) / 2) * Real.log 2 := by
            simpa [Nat.cast_add] using ih
          rw [hcast_r]
          have hratio_pos : 0 < ((r + 2 : ℕ) : ℝ) / (r + 1 : ℝ) := by positivity
          have hlogratio : Real.log (((r + 2 : ℕ) : ℝ) / (r + 1 : ℝ)) ≤ 1 / (r + 1 : ℝ) := by
            have heq : ((r + 2 : ℕ) : ℝ) / (r + 1 : ℝ) = 1 + 1 / (r + 1 : ℝ) := by
              norm_num [Nat.cast_add]
              field_simp
              ring
            rw [heq]
            have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (r + 1 : ℝ))
            linarith
          have h_one_div : 1 / (r + 1 : ℝ) ≤ Real.log 2 / 2 := by
            have hr1 : 3 ≤ r + 1 := by omega
            have h13 : 1 / (r + 1 : ℝ) ≤ (1 : ℝ) / 3 := by
              apply one_div_le_one_div_of_le
              · norm_num
              · exact_mod_cast hr1
            have h32 : (1 : ℝ) / 3 ≤ Real.log 2 / 2 := by
              nlinarith [Real.log_two_gt_d9]
            exact h13.trans h32
          calc
            Real.log ((r + 2 : ℕ) : ℝ) = Real.log ((r + 1 : ℕ) : ℝ) + Real.log (((r + 2 : ℕ) : ℝ) / (r + 1 : ℝ)) := by
              norm_num [Nat.cast_add]
              rw [Real.log_div (by positivity) (by positivity)]
              ring
            _ ≤ ((r : ℝ) / 2) * Real.log 2 + Real.log 2 / 2 := add_le_add ih' (hlogratio.trans h_one_div)
            _ = (((r + 1 : ℕ) : ℝ) / 2) * Real.log 2 := by
              norm_num [Nat.cast_add]
              ring
    refine ⟨m, hm_card, ?_, hm_good⟩
    by_cases hm_small : m ≤ 7
    · have hk_sq : (4 : ℝ) ≤ (S.card : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith [hk2] : 4 ≤ S.card ^ 2)
      have hprod : (4 : ℝ) * (2 / 3 : ℝ) ≤ (S.card : ℝ) ^ 2 * Real.log n := by
        have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
        have h23n : (2 / 3 : ℝ) ≤ Real.log n := by nlinarith [Real.log_two_gt_d9, hlogn_ge]
        exact mul_le_mul hk_sq h23n (by norm_num) (by positivity)
      have hmR : (m : ℝ) ≤ 7 := by exact_mod_cast hm_small
      nlinarith
    · have hm8 : 8 ≤ m := by omega
      have hr7 : 7 ≤ m - 1 := Nat.le_sub_one_of_lt (by omega : 7 < m)
      have hlogm := hlog_succ (m - 1) hr7
      have hcastm : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        norm_num [Nat.cast_sub (by omega : 1 ≤ m)]
      rw [hcastm] at hlogm
      have hhalf : (((m - 1 : ℕ) : ℝ) / 2) * Real.log 2
          ≤ (S.card : ℝ) ^ 2 * Real.log n := by
        nlinarith [hpsi_lower, hpsi_upper, hlogm]
      have htwo_thirds : (2 / 3 : ℝ) < Real.log 2 := by nlinarith [Real.log_two_gt_d9]
      have hmul : (((m - 1 : ℕ) : ℝ) / 2) * (2 / 3 : ℝ)
          ≤ (((m - 1 : ℕ) : ℝ) / 2) * Real.log 2 := by
        gcongr
      have hr_bound : ((m - 1 : ℕ) : ℝ) ≤ 3 * ((S.card : ℝ) ^ 2 * Real.log n) := by
        nlinarith [hmul, hhalf]
      have hmR8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
      have hm_le_2r : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
        norm_num [Nat.cast_sub (by omega : 1 ≤ m)]
        nlinarith
      have hm_bound : (m : ℝ) ≤ 6 * ((S.card : ℝ) ^ 2 * Real.log n) := by
        nlinarith
      have hprod_nonneg : 0 ≤ (S.card : ℝ) ^ 2 * Real.log n := by positivity
      nlinarith