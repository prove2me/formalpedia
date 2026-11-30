-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.pass_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:15:05.950856+00:00
-- url     : https://prove2.me/submissions/198ddbb0-10ca-4401-b733-d8a7636a618b

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws
import Theorems.hex_2b.hex_67.Thm_RecoveryStorage3SUM_Adaptive_lemma_4_3
import Theorems.hex_d5.hex_84.Thm_RecoveryStorage3SUM_Adaptive_balancedSpace_nonempty

set_option autoImplicit false

namespace RS3_Rp
open RecoveryStorage3SUM.Adaptive

/-- Counting the attempts whose `k`-th partition is bad: the coordinate-`k` marginal. -/
lemma card_coord {α β : Type*} [DecidableEq β] (S1 : Finset α) (S2 : Finset β) (K : ℕ) (k : Fin K)
    (E : α → β → Prop) [∀ a b, Decidable (E a b)] :
    ((S1 ×ˢ Fintype.piFinset (fun _ : Fin K => S2)).filter (fun x => E x.1 (x.2 k))).card =
      S2.card ^ (K - 1) * ((S1 ×ˢ S2).filter (fun y => E y.1 y.2)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_product, Finset.sum_product,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_piFinset_apply (fun b => if E a b then 1 else 0) S2 k]
  simp [smul_eq_mul]

lemma primeSpace_nonempty (n : ℕ) (δ : ℝ) (hP : 2 ≤ primeLow n δ) :
    (primeSpace n δ).Nonempty := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (primeLow n δ - 1) (by omega)
  refine ⟨p, ?_⟩
  unfold primeSpace
  simp only [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by omega, by omega⟩, hp⟩

theorem main (H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (cK : ℕ) (hcK : 1 ≤ cK) :
    ∃ n₀ : ℕ, ∀ A B R : Finset ℤ, n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).Nonempty ∧
      ((attemptSpace A δ (logCount cK A.card) (numParts A.card δ)).card : ℝ) ≤
        2 * ((passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).card : ℝ) := by
  classical
  obtain ⟨m₀, h43⟩ := lemma_4_3 H κ δ hδ₀ hδ₁
  set e := ⌈Real.exp (4 * (cK : ℝ) + 1)⌉₊ with he
  refine ⟨m₀ + e + 3, ?_⟩
  intro A B R hn hB hAb hBb hR hcov
  have havg := h43 A B R (by omega) hB hAb hBb hR hcov
  set n := A.card with hndef
  set K := logCount cK n with hKdef
  set L := numParts n δ with hLdef
  set S1 := primeSpace n δ with hS1def
  set S2 := balancedSpace A L with hS2def
  set ℓ := Real.log n with hℓdef
  set T : ℝ := 2 * (n : ℝ) ^ 2 * ℓ ^ 2 with hTdef
  -- asymptotic facts
  have hn3 : 3 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have hexp : Real.exp (4 * (cK : ℝ) + 1) ≤ n := by
    have : Real.exp (4 * (cK : ℝ) + 1) ≤ (e : ℝ) := by rw [he]; exact Nat.le_ceil _
    have h2 : (e : ℝ) ≤ n := by exact_mod_cast (by omega : e ≤ n)
    linarith
  have hℓ : 4 * (cK : ℝ) + 1 ≤ ℓ := by
    rw [hℓdef, Real.le_log_iff_exp_le hnpos]; exact hexp
  have hcKR : (1 : ℝ) ≤ cK := by exact_mod_cast hcK
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓpos : 0 < ℓ := by linarith
  have hTpos : 0 < T := by rw [hTdef]; positivity
  have hK1 : 1 ≤ K := by
    rw [hKdef]; unfold logCount
    exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; rw [← hℓdef]; positivity)
  have hKle : (K : ℝ) ≤ ℓ ^ 2 / 2 := by
    have h1 : (K : ℝ) < cK * ℓ + 1 := by
      rw [hKdef]; unfold logCount; rw [← hℓdef]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 * (cK : ℝ) + 1) * ℓ ≤ ℓ * ℓ := mul_le_mul_of_nonneg_right hℓ hℓpos.le
    nlinarith
  -- nonemptiness of the factors
  have hτpos : 0 < heavyThreshold n δ := by
    unfold heavyThreshold; rw [← hℓdef]; positivity
  have hL1 : 1 ≤ L := by
    rw [hLdef]; unfold numParts
    exact Nat.one_le_iff_ne_zero.2 (by rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hS2ne : S2.Nonempty := balancedSpace_nonempty A L hL1
  have hP2 : 2 ≤ primeLow n δ := by
    have hrp1 : (n : ℝ) ≤ (n : ℝ) ^ (2 - δ) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hl3 : (1 : ℝ) ≤ ℓ ^ 3 := one_le_pow₀ hℓ1
    have hx : (2 : ℝ) ≤ (n : ℝ) ^ (2 - δ) * Real.log n ^ 3 := by
      rw [← hℓdef]; nlinarith
    have := Nat.le_ceil ((n : ℝ) ^ (2 - δ) * Real.log n ^ 3)
    have h2 : (2 : ℝ) ≤ (primeLow n δ : ℝ) := by unfold primeLow; linarith
    exact_mod_cast h2
  have hS1ne : S1.Nonempty := primeSpace_nonempty n δ hP2
  -- Markov for a single partition
  set Bad := (S1 ×ˢ S2).filter (fun y => T < (squaredLoad B R y.1 y.2 : ℝ)) with hBaddef
  have hprodpos : (0 : ℝ) < ((S1 ×ˢ S2).card : ℝ) := by
    exact_mod_cast (hS1ne.product hS2ne).card_pos
  have hsum : ∑ y ∈ S1 ×ˢ S2, (squaredLoad B R y.1 y.2 : ℝ) ≤
      2 * (n : ℝ) ^ 2 * ((S1 ×ˢ S2).card : ℝ) := by
    unfold unifAvg at havg
    rwa [div_le_iff₀ hprodpos] at havg
  have hBad : (Bad.card : ℝ) * T ≤ ∑ y ∈ S1 ×ˢ S2, (squaredLoad B R y.1 y.2 : ℝ) := by
    calc (Bad.card : ℝ) * T = ∑ y ∈ Bad, T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Bad, (squaredLoad B R y.1 y.2 : ℝ) := by
          apply Finset.sum_le_sum; intro y hy
          exact (Finset.mem_filter.1 hy).2.le
      _ ≤ ∑ y ∈ S1 ×ˢ S2, (squaredLoad B R y.1 y.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
  have hBad2 : (Bad.card : ℝ) * ℓ ^ 2 ≤ ((S1 ×ˢ S2).card : ℝ) := by
    have h := hBad.trans hsum
    rw [hTdef] at h
    have hn2 : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
    nlinarith
  -- the attempt space
  set X := attemptSpace A δ K L with hXdef
  have hXeq : X = S1 ×ˢ Fintype.piFinset (fun _ : Fin K => S2) := rfl
  have hXcard : X.card = S1.card * S2.card ^ K := by
    rw [hXeq, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    rw [hXcard]; push_cast
    exact mul_pos (by exact_mod_cast hS1ne.card_pos) (pow_pos (by exact_mod_cast hS2ne.card_pos) _)
  -- failing attempts
  set Fail := X.filter (fun x => ¬ LoadCheck B R x) with hFaildef
  have hFsub : Fail ⊆ Finset.univ.biUnion (fun k : Fin K =>
      X.filter (fun x => T < (squaredLoad B R x.1 (x.2 k) : ℝ))) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxX, hxL⟩ := hx
    unfold LoadCheck at hxL
    push_neg at hxL
    obtain ⟨k, hk⟩ := hxL
    rw [Finset.mem_biUnion]
    exact ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨hxX, hk⟩⟩
  have hFcard : Fail.card ≤ K * (S2.card ^ (K - 1) * Bad.card) := by
    calc Fail.card ≤ _ := Finset.card_le_card hFsub
      _ ≤ ∑ k : Fin K, (X.filter (fun x => T < (squaredLoad B R x.1 (x.2 k) : ℝ))).card :=
          Finset.card_biUnion_le
      _ = ∑ _k : Fin K, S2.card ^ (K - 1) * Bad.card := by
          apply Finset.sum_congr rfl; intro k _
          rw [hXeq]
          exact card_coord S1 S2 K k (fun p π => T < (squaredLoad B R p π : ℝ))
      _ = K * (S2.card ^ (K - 1) * Bad.card) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hFreal : (Fail.card : ℝ) * ℓ ^ 2 ≤ (K : ℝ) * (X.card : ℝ) := by
    have h1 : (Fail.card : ℝ) ≤ (K : ℝ) * ((S2.card : ℝ) ^ (K - 1) * (Bad.card : ℝ)) := by
      exact_mod_cast hFcard
    have hpow : (S2.card : ℝ) ^ (K - 1) * (S2.card : ℝ) = (S2.card : ℝ) ^ K := by
      rw [← pow_succ]; congr 1; omega
    have hXr : (X.card : ℝ) = (S1.card : ℝ) * (S2.card : ℝ) ^ K := by rw [hXcard]; push_cast; ring
    have hPr : ((S1 ×ˢ S2).card : ℝ) = (S1.card : ℝ) * (S2.card : ℝ) := by
      rw [Finset.card_product]; push_cast; ring
    have hq : 0 ≤ (K : ℝ) * (S2.card : ℝ) ^ (K - 1) := by positivity
    have h2 := mul_le_mul_of_nonneg_left (hPr ▸ hBad2) hq
    calc (Fail.card : ℝ) * ℓ ^ 2
        ≤ (K : ℝ) * ((S2.card : ℝ) ^ (K - 1) * (Bad.card : ℝ)) * ℓ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (K : ℝ) * (S2.card : ℝ) ^ (K - 1) * ((Bad.card : ℝ) * ℓ ^ 2) := by ring
      _ ≤ (K : ℝ) * (S2.card : ℝ) ^ (K - 1) * ((S1.card : ℝ) * (S2.card : ℝ)) := h2
      _ = (K : ℝ) * (X.card : ℝ) := by rw [hXr, ← hpow]; ring
  have hFhalf : (Fail.card : ℝ) ≤ (X.card : ℝ) / 2 := by
    have h1 : (K : ℝ) * (X.card : ℝ) ≤ ℓ ^ 2 / 2 * (X.card : ℝ) :=
      mul_le_mul_of_nonneg_right hKle hXpos.le
    have hl2 : 0 < ℓ ^ 2 := by positivity
    have : (Fail.card : ℝ) * ℓ ^ 2 ≤ (X.card : ℝ) / 2 * ℓ ^ 2 := by linarith
    exact le_of_mul_le_mul_right this hl2
  have hsplit : (passingAttempts A B R δ K L).card + Fail.card = X.card := by
    unfold passingAttempts
    rw [hFaildef]
    convert Finset.card_filter_add_card_filter_not (s := X) (fun x => LoadCheck B R x)
  have hsplitR : ((passingAttempts A B R δ K L).card : ℝ) + (Fail.card : ℝ) = (X.card : ℝ) := by
    exact_mod_cast hsplit
  have hfinal : (X.card : ℝ) ≤ 2 * ((passingAttempts A B R δ K L).card : ℝ) := by linarith
  refine ⟨?_, hfinal⟩
  rw [← Finset.card_pos]
  have : (0 : ℝ) < ((passingAttempts A B R δ K L).card : ℝ) := by linarith
  exact_mod_cast this

end RS3_Rp

open RecoveryStorage3SUM.Adaptive in
theorem solution (H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (cK : ℕ) (hcK : 1 ≤ cK) :
    ∃ n₀ : ℕ, ∀ A B R : Finset ℤ, n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).Nonempty ∧
      ((attemptSpace A δ (logCount cK A.card) (numParts A.card δ)).card : ℝ) ≤
        2 * ((passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).card : ℝ) :=
  RS3_Rp.main H κ δ hδ₀ hδ₁ cK hcK
