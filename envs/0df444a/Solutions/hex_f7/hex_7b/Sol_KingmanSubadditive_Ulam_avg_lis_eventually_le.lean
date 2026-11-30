-- Prove2me | solution 1 for KingmanSubadditive.Ulam.avg_lis_eventually_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:32.999133+00:00
-- url     : https://prove2.me/submissions/63e946d7-5f6c-4e16-8ca0-d6b5ba529528

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField
import Theorems.hex_f2.hex_fe.Thm_KingmanSubadditive_Ulam_eq_2_4_7

open KingmanSubadditive.Ulam

lemma AvgA_lis_le_n {n : ℕ} (σ : Equiv.Perm (Fin n)) : lis σ ≤ n := by
  unfold lis
  apply Finset.sup_le
  intro s _
  simpa using Finset.card_le_univ s

lemma AvgA_sum_boole (n : ℕ) (A : Equiv.Perm (Fin n) → Prop) [DecidablePred A] :
    (∑ σ : Equiv.Perm (Fin n), (if A σ then (1 : ℝ) else 0)) / (Nat.factorial n : ℝ)
      = unifProb n A := by
  classical
  unfold unifProb
  rw [Finset.sum_boole]
  congr

lemma AvgA_nonneg_c (c : ℝ) (hc : ConvergesInProbUniform c) : 0 ≤ c := by
  by_contra h
  push Not at h
  have h1 := hc (-c / 2) (by linarith)
  have hone : ∀ n : ℕ, unifProb n (fun σ => -c / 2 < |(lis σ : ℝ) / Real.sqrt n - c|) = 1 := by
    intro n
    classical
    unfold unifProb
    have : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => -c / 2 < |(lis σ : ℝ) / Real.sqrt n - c|)) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro σ _
      have h0 : 0 ≤ (lis σ : ℝ) / Real.sqrt n := by positivity
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [Finset.filter_congr_decidable, this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [hone] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

/-- tail: `n · P(r ≤ l) ≤ 1` with `r = ⌈6√n⌉`. -/
lemma AvgA_tail (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * unifProb n (fun σ => ⌈6 * Real.sqrt n⌉₊ ≤ lis σ) ≤ 1 := by
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈6 * Real.sqrt n⌉₊ := ⟨_, rfl⟩
  rw [← hr]
  have hsq1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hr6 : 6 * Real.sqrt n ≤ r := by rw [hr]; exact Nat.le_ceil _
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hrr : (36 : ℝ) * n ≤ (r : ℝ) ^ 2 := by
    have h1 : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (by positivity)
    nlinarith
  have hP := eq_2_4_7 n r r hr1 le_rfl
  rw [Nat.choose_self, Nat.cast_one, mul_one] at hP
  have hch : (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (Nat.factorial r : ℝ) := Nat.choose_le_pow_div r n
  have hfpos : (0 : ℝ) < Nat.factorial r := by positivity
  -- r^r ≤ r! e^r
  have hexp : (r : ℝ) ^ r / (Nat.factorial r) ≤ Real.exp r := Real.pow_div_factorial_le_exp
    (r : ℝ) (by positivity) r
  have hexp' : (r : ℝ) ^ r ≤ (Nat.factorial r : ℝ) * (Real.exp 1) ^ r := by
    rw [div_le_iff₀ hfpos] at hexp
    rw [← Real.exp_nat_mul, mul_one]; linarith
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : (Real.exp 1) ^ 2 ≤ 9 := by nlinarith
  -- (4n)^r ≤ (r!)^2
  have hkey : ((4 : ℝ) * n) ^ r ≤ (Nat.factorial r : ℝ) ^ 2 := by
    have a1 : ((36 : ℝ) * n) ^ r ≤ ((r : ℝ) ^ 2) ^ r :=
      pow_le_pow_left₀ (by positivity) hrr r
    have a2 : ((r : ℝ) ^ 2) ^ r = ((r : ℝ) ^ r) ^ 2 := by ring
    have a3 : ((r : ℝ) ^ r) ^ 2 ≤ ((Nat.factorial r : ℝ) * (Real.exp 1) ^ r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hexp' 2
    have a4 : ((Nat.factorial r : ℝ) * (Real.exp 1) ^ r) ^ 2
        = (Nat.factorial r : ℝ) ^ 2 * ((Real.exp 1) ^ 2) ^ r := by ring
    have a5 : ((Real.exp 1) ^ 2) ^ r ≤ (9 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) he2 r
    have a6 : ((36 : ℝ) * n) ^ r = (9 : ℝ) ^ r * ((4 : ℝ) * n) ^ r := by
      rw [← mul_pow]; ring
    have h9 : (0 : ℝ) < (9 : ℝ) ^ r := by positivity
    have : (9 : ℝ) ^ r * ((4 : ℝ) * n) ^ r ≤ (9 : ℝ) ^ r * (Nat.factorial r : ℝ) ^ 2 := by
      calc (9 : ℝ) ^ r * ((4 : ℝ) * n) ^ r = ((36 : ℝ) * n) ^ r := a6.symm
        _ ≤ ((Nat.factorial r : ℝ) * (Real.exp 1) ^ r) ^ 2 := by rw [← a2] at a3; linarith
        _ = (Nat.factorial r : ℝ) ^ 2 * ((Real.exp 1) ^ 2) ^ r := a4
        _ ≤ (Nat.factorial r : ℝ) ^ 2 * (9 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_left a5 (by positivity)
        _ = (9 : ℝ) ^ r * (Nat.factorial r : ℝ) ^ 2 := by ring
    exact le_of_mul_le_mul_left this h9
  -- n ≤ 4^r
  have hn4 : (n : ℝ) ≤ (4 : ℝ) ^ r := by
    have b1 : (n : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have b2 : r < 2 ^ r := Nat.lt_two_pow_self
    have b3 : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast b2.le
    have b4 : (r : ℝ) ^ 2 ≤ ((2 : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) b3 2
    have b5 : ((2 : ℝ) ^ r) ^ 2 = (4 : ℝ) ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith
  -- combine
  have hP2 : unifProb n (fun σ => r ≤ lis σ) ≤ (n : ℝ) ^ r / (Nat.factorial r : ℝ) ^ 2 := by
    calc unifProb n (fun σ => r ≤ lis σ) ≤ (n.choose r : ℝ) / (Nat.factorial r : ℝ) := hP
      _ ≤ (n : ℝ) ^ r / (Nat.factorial r : ℝ) / (Nat.factorial r : ℝ) :=
          div_le_div_of_nonneg_right hch hfpos.le
      _ = (n : ℝ) ^ r / (Nat.factorial r : ℝ) ^ 2 := by rw [div_div, sq]
  have hP3 : (n : ℝ) ^ r / (Nat.factorial r : ℝ) ^ 2 ≤ (n : ℝ) ^ r / ((4 : ℝ) * n) ^ r :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hkey
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hP4 : (n : ℝ) ^ r / ((4 : ℝ) * n) ^ r = 1 / (4 : ℝ) ^ r := by
    rw [mul_pow]; field_simp
  calc (n : ℝ) * unifProb n (fun σ => r ≤ lis σ)
      ≤ (n : ℝ) * (1 / (4 : ℝ) ^ r) := by
        apply mul_le_mul_of_nonneg_left _ hnpos.le; linarith
    _ = (n : ℝ) / (4 : ℝ) ^ r := by ring
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hn4

theorem solution (c : ℝ) (hc : ConvergesInProbUniform c) (ε : ℝ) (hε : 0 < ε) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → avgLis n ≤ (c + ε) * Real.sqrt n := by
  classical
  have hc0 := AvgA_nonneg_c c hc
  have h1 := hc (ε / 2) (by linarith)
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      unifProb n (fun σ => ε / 2 < |(lis σ : ℝ) / Real.sqrt n - c|) < ε / 28 :=
    (tendsto_order.1 h1).2 _ (by linarith)
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.1 h2
  refine ⟨n1 + ⌈(4 / ε) ^ 2⌉₊ + 1, fun n hn => ?_⟩
  have hn1' : n1 ≤ n := by omega
  have hnge : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnge
  have hsq1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hnge)
  have hsqpos : 0 < Real.sqrt n := by linarith
  have hsqbig : 4 / ε ≤ Real.sqrt n := by
    have h3 : (4 / ε) ^ 2 ≤ (n : ℝ) := by
      have := Nat.le_ceil ((4 / ε) ^ 2)
      have h4 : ((⌈(4 / ε) ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈(4 / ε) ^ 2⌉₊ ≤ n)
      linarith
    calc 4 / ε = Real.sqrt ((4 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h3
  have hone : 1 ≤ ε / 4 * Real.sqrt n := by
    have := mul_le_mul_of_nonneg_left hsqbig (by positivity : (0 : ℝ) ≤ ε / 4)
    have h5 : ε / 4 * (4 / ε) = 1 := by field_simp
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈6 * Real.sqrt n⌉₊ := ⟨_, rfl⟩
  have hrle : (r : ℝ) ≤ 7 * Real.sqrt n := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 6 * Real.sqrt n)
    rw [← hr] at this; linarith
  have htail := AvgA_tail n hnge
  rw [← hr] at htail
  have hdev := hn1 n hn1'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (c + ε / 2) * Real.sqrt n := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  -- pointwise bound
  have hpt : ∀ σ : Equiv.Perm (Fin n), (lis σ : ℝ) ≤
      a + (r : ℝ) * (if ε / 2 < |(lis σ : ℝ) / Real.sqrt n - c| then 1 else 0)
        + (n : ℝ) * (if r ≤ lis σ then 1 else 0) := by
    intro σ
    rw [ha]
    have hl := AvgA_lis_le_n σ
    by_cases hd : ε / 2 < |(lis σ : ℝ) / Real.sqrt n - c|
    · by_cases hb : r ≤ lis σ
      · simp only [hd, hb, if_true]
        have : (lis σ : ℝ) ≤ n := by exact_mod_cast hl
        nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      · simp only [hd, hb, if_true, if_false]
        have : (lis σ : ℝ) ≤ r := by exact_mod_cast (by omega : lis σ ≤ r)
        linarith
    · simp only [hd, if_false]
      push Not at hd
      have h6 := (abs_le.1 hd).2
      have h7 : (lis σ : ℝ) / Real.sqrt n ≤ c + ε / 2 := by linarith
      rw [div_le_iff₀ hsqpos] at h7
      have : (0 : ℝ) ≤ (r : ℝ) * 0 := by simp
      have h8 : (0 : ℝ) ≤ (n : ℝ) * (if r ≤ lis σ then 1 else 0) := by
        apply mul_nonneg hnpos.le; split_ifs <;> norm_num
      linarith
  have hfact : (0 : ℝ) < Nat.factorial n := by positivity
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))) => hpt σ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hP1 := AvgA_sum_boole n (fun σ => ε / 2 < |(lis σ : ℝ) / Real.sqrt n - c|)
  have hP2 := AvgA_sum_boole n (fun σ => r ≤ lis σ)
  have hcard : (∑ _σ : Equiv.Perm (Fin n), a) = a * (Nat.factorial n : ℝ) := by
    simp [Fintype.card_perm, Fintype.card_fin]; ring
  rw [hcard] at hsum
  have havg : avgLis n ≤ a + (r : ℝ) * unifProb n (fun σ => ε / 2 < |(lis σ : ℝ) / Real.sqrt n - c|)
      + (n : ℝ) * unifProb n (fun σ => r ≤ lis σ) := by
    rw [← hP1, ← hP2]
    unfold avgLis
    rw [div_le_iff₀ hfact]
    have e1 : (a + (r : ℝ) * ((∑ σ : Equiv.Perm (Fin n),
        (if ε / 2 < |(lis σ : ℝ) / Real.sqrt n - c| then (1 : ℝ) else 0)) / (Nat.factorial n : ℝ))
        + (n : ℝ) * ((∑ σ : Equiv.Perm (Fin n), (if r ≤ lis σ then (1 : ℝ) else 0))
          / (Nat.factorial n : ℝ))) * (Nat.factorial n : ℝ)
        = a * (Nat.factorial n : ℝ) + (r : ℝ) * (∑ σ : Equiv.Perm (Fin n),
        (if ε / 2 < |(lis σ : ℝ) / Real.sqrt n - c| then (1 : ℝ) else 0))
        + (n : ℝ) * (∑ σ : Equiv.Perm (Fin n), (if r ≤ lis σ then (1 : ℝ) else 0)) := by
      field_simp
    rw [e1]; exact hsum
  have hmid : (r : ℝ) * unifProb n (fun σ => ε / 2 < |(lis σ : ℝ) / Real.sqrt n - c|)
      ≤ 7 * Real.sqrt n * (ε / 28) := by
    have hp0 : 0 ≤ unifProb n (fun σ => ε / 2 < |(lis σ : ℝ) / Real.sqrt n - c|) := by
      unfold unifProb; positivity
    apply mul_le_mul hrle hdev.le hp0 (by positivity)
  have : (c + ε) * Real.sqrt n = a + ε / 4 * Real.sqrt n + ε / 4 * Real.sqrt n := by
    rw [ha]; ring
  rw [this]
  nlinarith
