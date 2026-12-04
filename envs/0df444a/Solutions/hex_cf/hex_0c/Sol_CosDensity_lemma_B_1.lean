-- Prove2me | solution 1 for CosDensity.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:23:30.056199+00:00
-- url     : https://prove2.me/submissions/344538d6-aac0-4ad3-83ea-4af62a3e0f75

import Mathlib

open Finset

namespace CosDensityB1

/-- Number of `s`-subsets of `Fin m` containing a fixed `k`-set `T`, times `C(m,k)`. -/
lemma count_superset (m s k : ℕ) (T : Finset (Fin m)) (hT : T.card = k) :
    ((univ.powersetCard s).filter (T ⊆ ·)).card * m.choose k = m.choose s * s.choose k := by
  by_cases hks : k ≤ s
  · rw [card_filter_powersetCard_subset T univ s (subset_univ _) (hT ▸ hks)]
    simp only [card_univ, Fintype.card_fin, hT]
    rw [Nat.choose_mul hks]; ring
  · have h0 : (univ.powersetCard s).filter (T ⊆ ·) = ∅ := by
      ext A
      rw [mem_filter, mem_powersetCard]
      simp only [notMem_empty, iff_false, not_and]
      intro ⟨_, hA⟩ hTA
      have := card_le_card hTA
      omega
    rw [h0, Nat.choose_eq_zero_of_lt (n := s) (k := k) (by omega)]; simp

lemma sum_choose_inter (m s k : ℕ) :
    ∑ A ∈ (univ : Finset (Fin m)).powersetCard s, ∑ B ∈ (univ : Finset (Fin m)).powersetCard s,
        (A ∩ B).card.choose k =
      ∑ T ∈ (univ : Finset (Fin m)).powersetCard k,
        ((univ.powersetCard s).filter (T ⊆ ·)).card ^ 2 := by
  have h1 : ∀ A B : Finset (Fin m), (A ∩ B).card.choose k =
      ∑ T ∈ (univ : Finset (Fin m)).powersetCard k,
        (if T ⊆ A then 1 else 0) * (if T ⊆ B then 1 else 0) := by
    intro A B
    rw [← card_powersetCard]
    have : (A ∩ B).powersetCard k = (univ.powersetCard k).filter (fun T => T ⊆ A ∧ T ⊆ B) := by
      ext T; simp [mem_powersetCard, subset_inter_iff]; tauto
    rw [this, card_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases hA : T ⊆ A <;> by_cases hB : T ⊆ B <;> simp [hA, hB]
  set PS := (univ : Finset (Fin m)).powersetCard s
  set PK := (univ : Finset (Fin m)).powersetCard k
  set g : Finset (Fin m) → Finset (Fin m) → ℕ := fun T A => if T ⊆ A then 1 else 0
  symm
  calc ∑ T ∈ PK, (PS.filter (T ⊆ ·)).card ^ 2 = ∑ T ∈ PK, ∑ A ∈ PS, ∑ B ∈ PS, g T A * g T B := by
        refine sum_congr rfl fun T _ => ?_
        rw [sq, card_filter, sum_mul_sum]
    _ = ∑ A ∈ PS, ∑ T ∈ PK, ∑ B ∈ PS, g T A * g T B := sum_comm
    _ = ∑ A ∈ PS, ∑ B ∈ PS, ∑ T ∈ PK, g T A * g T B := sum_congr rfl fun A _ => sum_comm
    _ = _ := by simp_rw [h1]; rfl

/-- Average of `C(|A ∩ B|, k)` over pairs of `s`-subsets. -/
lemma avg_choose (m s k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m) (hsm : s ≤ m)
    (hx : (s : ℝ) ^ 2 / m ≤ 1) :
    ((m.choose s : ℕ) : ℝ)⁻¹ ^ 2 *
        ∑ A ∈ (univ : Finset (Fin m)).powersetCard s,
          ∑ B ∈ (univ : Finset (Fin m)).powersetCard s, (((A ∩ B).card.choose k : ℕ) : ℝ) ≤
      2 ^ k * ((s : ℝ) ^ 2 / m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmk : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hms : (0 : ℝ) < m.choose s := by exact_mod_cast Nat.choose_pos hsm
  have hS : (∑ A ∈ (univ : Finset (Fin m)).powersetCard s,
          ∑ B ∈ (univ : Finset (Fin m)).powersetCard s, (((A ∩ B).card.choose k : ℕ) : ℝ)) *
        (m.choose k : ℝ) = ((m.choose s : ℝ) * s.choose k) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (sum_choose_inter m s k)
    simp only [Nat.cast_sum] at this
    rw [this, sum_mul]
    have h2 : ∀ T ∈ (univ : Finset (Fin m)).powersetCard k,
        ((((univ.powersetCard s).filter (T ⊆ ·)).card ^ 2 : ℕ) : ℝ) * (m.choose k : ℝ) =
          ((m.choose s : ℝ) * s.choose k) ^ 2 / m.choose k := by
      intro T hT
      have hc := congrArg (fun n : ℕ => (n : ℝ))
        (count_superset m s k T (mem_powersetCard.mp hT).2)
      simp only [Nat.cast_mul] at hc
      rw [← hc]; field_simp; push_cast; ring
    rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hS' : (∑ A ∈ (univ : Finset (Fin m)).powersetCard s,
          ∑ B ∈ (univ : Finset (Fin m)).powersetCard s, (((A ∩ B).card.choose k : ℕ) : ℝ)) =
        ((m.choose s : ℝ) * s.choose k) ^ 2 / m.choose k := by
    rw [← hS]; field_simp
  rw [hS']
  have e1 : ((m.choose s : ℕ) : ℝ)⁻¹ ^ 2 * (((m.choose s : ℝ) * s.choose k) ^ 2 / m.choose k)
      = (s.choose k : ℝ) ^ 2 / m.choose k := by field_simp
  rw [e1]
  have hfk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hup : (s.choose k : ℝ) ≤ (s : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k s
  have hlo : ((m + 1 - k : ℕ) : ℝ) ^ k / k.factorial ≤ m.choose k := Nat.pow_le_choose k m
  have hhalf : (m : ℝ) / 2 ≤ ((m + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have : (2 * k : ℝ) ≤ m := by exact_mod_cast hkm
    linarith
  have hlo' : ((m : ℝ) / 2) ^ k / k.factorial ≤ m.choose k :=
    le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhalf k) hfk.le) hlo
  have hx0 : 0 ≤ (s : ℝ) ^ 2 / m := by positivity
  have hxk : ((s : ℝ) ^ 2 / m) ^ k ≤ (s : ℝ) ^ 2 / m := pow_le_of_le_one hx0 hx (by omega)
  have hc0 : (0 : ℝ) ≤ s.choose k := by positivity
  calc (s.choose k : ℝ) ^ 2 / m.choose k
      ≤ ((s : ℝ) ^ k / k.factorial) ^ 2 / (((m : ℝ) / 2) ^ k / k.factorial) := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hc0 hup 2) (by positivity) hlo'
    _ = 2 ^ k * ((s : ℝ) ^ 2 / m) ^ k / k.factorial := by
        have := hm.ne'
        rw [div_pow, div_pow, div_pow, ← pow_mul]
        field_simp
        ring
    _ ≤ 2 ^ k * ((s : ℝ) ^ 2 / m) ^ k := by
        apply div_le_self (by positivity)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
    _ ≤ 2 ^ k * ((s : ℝ) ^ 2 / m) := by gcongr

/-- `n^p ≤ K (C(n,1) + C(n,p))` with `K = (2p)^p p!`. -/
lemma pow_le_choose_sum (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    (n : ℝ) ^ p ≤ ((2 * p : ℝ) ^ p * p.factorial) *
      (((n.choose 1 : ℕ) : ℝ) + ((n.choose p : ℕ) : ℝ)) := by
  have hfp : (1 : ℝ) ≤ p.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero p)
  have h2p : (1 : ℝ) ≤ 2 * p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hc0 : (0 : ℝ) ≤ n.choose p := by positivity
  rw [Nat.choose_one_right]
  by_cases hn : n < 2 * p
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hnr : (n : ℝ) ≤ 2 * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hn.le
    calc (n : ℝ) ^ (q + 1) = (n : ℝ) ^ q * n := pow_succ _ _
      _ ≤ (2 * ((q + 1 : ℕ) : ℝ)) ^ q * n := by gcongr
      _ ≤ (2 * ((q + 1 : ℕ) : ℝ)) ^ (q + 1) * (q + 1).factorial * n := by
          gcongr
          calc (2 * ((q + 1 : ℕ) : ℝ)) ^ q = (2 * ((q + 1 : ℕ) : ℝ)) ^ q * 1 * 1 := by ring
            _ ≤ (2 * ((q + 1 : ℕ) : ℝ)) ^ q * (2 * ((q + 1 : ℕ) : ℝ)) * (q + 1).factorial := by
                gcongr
            _ = _ := by ring
      _ ≤ _ := by
          have : (0 : ℝ) ≤ (2 * ((q + 1 : ℕ) : ℝ)) ^ (q + 1) * (q + 1).factorial := by positivity
          nlinarith
  · push Not at hn
    have hfk : (0 : ℝ) < p.factorial := by positivity
    have hlo : ((n + 1 - p : ℕ) : ℝ) ^ p / p.factorial ≤ n.choose p := Nat.pow_le_choose p n
    have hhalf : (n : ℝ) / 2 ≤ ((n + 1 - p : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast
      have : (2 * p : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h1 : ((n : ℝ) / 2) ^ p ≤ p.factorial * n.choose p := by
      have := le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhalf p)
        hfk.le) hlo
      rwa [div_le_iff₀ hfk, mul_comm] at this
    have h2 : (n : ℝ) ^ p = 2 ^ p * ((n : ℝ) / 2) ^ p := by
      rw [div_pow]; field_simp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have h3 : (2 : ℝ) ^ p ≤ (2 * p : ℝ) ^ p := pow_le_pow_left₀ (by norm_num) (by linarith) p
    rw [h2]
    calc (2 : ℝ) ^ p * ((n : ℝ) / 2) ^ p ≤ (2 * p : ℝ) ^ p * (p.factorial * n.choose p) := by
          gcongr
      _ ≤ _ := by
          have : (0 : ℝ) ≤ (2 * p : ℝ) ^ p * p.factorial := by positivity
          have : (0 : ℝ) ≤ (n : ℝ) := by positivity
          nlinarith

end CosDensityB1

open CosDensityB1 in
theorem solution (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ m s : ℕ, 2 * p ≤ m → (s : ℝ) ^ 2 / m ≤ 1 →
      (((Finset.univ : Finset (Fin m)).powersetCard s).card : ℝ)⁻¹ ^ 2 *
          ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard s, ((A ∩ B).card : ℝ) ^ p ≤
        C * ((s : ℝ) ^ 2 / m) := by
  set K : ℝ := (2 * p : ℝ) ^ p * p.factorial with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * (2 + 2 ^ p), by positivity, fun m s hm hx => ?_⟩
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hsm : s ≤ m := by
    have h : (s : ℝ) ^ 2 ≤ m := by rwa [div_le_one hmR] at hx
    have h' : s ^ 2 ≤ m := by exact_mod_cast h
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · omega
    · exact le_trans (Nat.le_self_pow (by norm_num) s) h'
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hc0 : (0 : ℝ) ≤ ((m.choose s : ℕ) : ℝ)⁻¹ ^ 2 := by positivity
  have hpt := fun A B : Finset (Fin m) => pow_le_choose_sum p hp (A ∩ B).card
  have hA1 := avg_choose m s 1 le_rfl (by omega) hsm hx
  have hAp := avg_choose m s p hp hm hsm hx
  calc ((m.choose s : ℕ) : ℝ)⁻¹ ^ 2 *
          ∑ A ∈ (univ : Finset (Fin m)).powersetCard s,
            ∑ B ∈ (univ : Finset (Fin m)).powersetCard s, ((A ∩ B).card : ℝ) ^ p
      ≤ ((m.choose s : ℕ) : ℝ)⁻¹ ^ 2 *
          ∑ A ∈ (univ : Finset (Fin m)).powersetCard s,
            ∑ B ∈ (univ : Finset (Fin m)).powersetCard s,
              K * ((((A ∩ B).card.choose 1 : ℕ) : ℝ) + (((A ∩ B).card.choose p : ℕ) : ℝ)) := by
        gcongr with A _ B _
        exact hpt A B
    _ = K * (((m.choose s : ℕ) : ℝ)⁻¹ ^ 2 *
          ∑ A ∈ (univ : Finset (Fin m)).powersetCard s,
            ∑ B ∈ (univ : Finset (Fin m)).powersetCard s, (((A ∩ B).card.choose 1 : ℕ) : ℝ)) +
        K * (((m.choose s : ℕ) : ℝ)⁻¹ ^ 2 *
          ∑ A ∈ (univ : Finset (Fin m)).powersetCard s,
            ∑ B ∈ (univ : Finset (Fin m)).powersetCard s, (((A ∩ B).card.choose p : ℕ) : ℝ)) := by
        simp only [mul_add, sum_add_distrib, ← mul_sum]; ring
    _ ≤ K * (2 ^ 1 * ((s : ℝ) ^ 2 / m)) + K * (2 ^ p * ((s : ℝ) ^ 2 / m)) := by
        gcongr
    _ = K * (2 + 2 ^ p) * ((s : ℝ) ^ 2 / m) := by ring
