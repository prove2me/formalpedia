-- Prove2me | solution 1 for SymBreakQGT.lemma_I_13
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:55:25.701478+00:00
-- url     : https://prove2.me/submissions/fa27da73-42f8-4ebf-b763-0682343ed486

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics SymBreakQGT
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace TypicalGaps
variable {D : ℕ} {μ : Fin D → ℝ} {α : ℝ} {n : ℕ} {lam : Fin D → ℕ}

lemma deviation (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i)
    (ht : lam ∈ typicalSet μ α n) (k : Fin D) :
    |blockAvg μ lam k - n * μ k| ≤ (n : ℝ)^α := by
  by_cases hk : 0 < μ k
  · let S := Finset.univ.filter (fun i => μ i = μ k)
    have hs : 0 < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨k,by simp [S]⟩)
    have hb (i : Fin D) (hi : i ∈ S) : |(lam i : ℝ) - n * μ k| ≤ (n : ℝ)^α := by
      have he := (Finset.mem_filter.mp hi).2
      have hin : Finset.Iic i ⊆ Finset.univ.filter (fun j => 0 < μ j) := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (he.symm ▸ hk : 0 < μ i)
          (hμ (Finset.mem_Iic.mp hj))⟩
      have hr : i.val < rankOf μ := by
        have hc := Finset.card_le_card hin
        rw [Fin.card_Iic] at hc
        exact hc
      rw [← he]
      exact ht.2.2 i hr
    rw [blockAvg, if_pos hk]
    change |(∑ i ∈ S, (lam i : ℝ)) / S.card - _| ≤ _
    rw [div_sub' hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs]
    calc
      _ = |∑ i ∈ S, ((lam i : ℝ) - n * μ k)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, |(lam i : ℝ) - n * μ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (n : ℝ)^α := Finset.sum_le_sum hb
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [blockAvg, if_neg hk, le_antisymm (not_lt.mp hk) (hμ0 k)]
    simp only [mul_zero, sub_zero, abs_zero]
    positivity

lemma gap_error (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i)
    (ht : lam ∈ typicalSet μ α n) (k l : Fin D) :
    |blockGap μ lam k l - n * (μ k - μ l)| ≤ 2 * (n : ℝ)^α := by
  unfold blockGap
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (deviation hμ hμ0 ht k), abs_le.mp (deviation hμ hμ0 ht l)]

lemma minimal {k l : Fin D} (h : μ l < μ k) :
    0 < deltaStar μ ∧ deltaStar μ ≤ μ k - μ l := by
  unfold deltaStar
  have hmem : (k,l) ∈ (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => μ p.2 < μ p.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  rw [dif_pos ⟨_,hmem⟩]
  exact ⟨(Finset.lt_inf'_iff _).mpr (fun p hp => sub_pos.mpr (Finset.mem_filter.mp hp).2),
    Finset.inf'_le _ hmem⟩

lemma small (ha : α < 1) (hd : 0 < deltaStar μ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 2 * (n : ℝ)^α ≤ deltaStar μ / 2 * n := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^(α-1)) atTop (𝓝 0) := by
    rw [show α - 1 = -(1 - α) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < deltaStar μ / 4 by positivity)),
    eventually_gt_atTop 0] with n he hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_sub_one hp.ne', div_lt_iff₀ hp] at he
  exact ⟨hp, by linarith⟩
end TypicalGaps

open TypicalGaps

theorem solution {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (α : ℝ) (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ lam ∈ typicalSet μ α n, ∀ k l k' l' : Fin D, μ l < μ k →
      μ l' < μ k' →
      deltaStar μ / 2 * n ≤ blockGap μ lam k l ∧ blockGap μ lam k l ≤ 2 * n ∧
      blockGap μ lam k l / blockGap μ lam k' l' ≤ 4 / deltaStar μ ∧
      (n : ℝ) / blockGap μ lam k l ≤ 2 / deltaStar μ := by
  by_cases hex : ∃ k l, μ l < μ k
  · obtain ⟨a,b,hab⟩ := hex
    have hd := (minimal hab).1
    have h1 (k : Fin D) : μ k ≤ 1 := hμ1 ▸ Finset.single_le_sum (f := μ) (fun i _ => hμ0 i) (Finset.mem_univ k)
    have hδ : deltaStar μ ≤ 1 := by linarith [(minimal hab).2,h1 a,hμ0 b]
    filter_upwards [small hα.2 hd] with n hn
    intro lam ht k l k' l' h h'
    have bounds (i j : Fin D) (hij : μ j < μ i) :
        deltaStar μ / 2 * n ≤ blockGap μ lam i j ∧ blockGap μ lam i j ≤ 2 * n := by
      have herr := abs_le.mp (gap_error hμ hμ0 ht i j)
      have hd' := mul_le_mul_of_nonneg_left (minimal hij).2 hn.1.le
      have hu := mul_le_mul_of_nonneg_left (show μ i - μ j ≤ 1 by linarith [h1 i,hμ0 j]) hn.1.le
      have hδ' := mul_le_mul_of_nonneg_right hδ hn.1.le
      constructor <;> linarith [hn.2]
    obtain ⟨hl,hu⟩ := bounds k l h
    have hl' := (bounds k' l' h').1
    have hp : 0 < deltaStar μ / 2 * n := mul_pos (by positivity) hn.1
    refine ⟨hl, hu, (div_le_div_iff₀ (hp.trans_le hl') hd).mpr ?_,
      (div_le_div_iff₀ (hp.trans_le hl) hd).mpr ?_⟩
    · linarith [mul_le_mul_of_nonneg_right hu hd.le]
    · linarith
  · exact Eventually.of_forall fun _ _ _ k l _ _ h _ => (hex ⟨k,l,h⟩).elim
