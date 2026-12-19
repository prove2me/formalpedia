-- Prove2me | solution 1 for MixedPB.seq_phragmen_mixed_ejr_plus_for_small_groups
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:16:34.085786+00:00
-- url     : https://prove2.me/submissions/f600a485-83cf-45be-8551-8091caffa446

import Theorems.hex_f3.hex_2e.Thm_MixedPB_seq_phragmen_run_properties
import Theorems.hex_5f.hex_03.Thm_MixedPB_seq_phragmen_load_update_adds_cost
import Theorems.hex_f9.hex_d8.Thm_MixedPB_seq_phragmen_voter_load_increase_le_cost_satisfaction
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace PhragMixEJRAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma key (I : Instance n P) (B : ℝ) (p : P) (N' : Finset (Fin n)) (hN' : N'.Nonempty)
    (hsub : N' ⊆ supporters I p) (π : Fin n → ℝ) (hπ : ∀ i, 0 ≤ π i) (E s0 : ℝ)
    (hs0 : (N'.card : ℝ) * (s0 - (E - I.cost p)) = I.cost p) (_hs0nn : 0 ≤ s0)
    (hH : ∑ i, π i + (N'.card : ℝ) * (E - I.cost p) + ((n : ℝ) - N'.card) * s0 + I.cost p ≤ B)
    (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenRun I B ℓ S ℓf T) :
    AffordableAt I B S p → (∀ i, ℓ i ≤ π i + s0) → costSet I S ≤ ∑ i, ℓ i →
      (∀ i ∈ N', ℓf i ≤ E - I.cost p) → p ∉ T → False := by
  induction h with
  | stop ℓ S hstop =>
    intro hp _ _ _ _
    rcases hstop with hex | hnone
    · have := hex p hp.1; linarith [hp.2]
    · have hemp := hnone p hp
      obtain ⟨i, hi⟩ := hN'
      have := hsub hi
      rw [hemp] at this
      exact Finset.notMem_empty _ this
  | step ℓ S ℓf T q t haffq ht hmin hrest ih =>
    intro hp hℓ hc hE hpT
    obtain ⟨hsubT, -, -, hmono, -⟩ := seq_phragmen_run_properties I B _ ℓf _ T hrest
    have hqp : q ≠ p := by
      rintro rfl; exact hpT (hsubT (Finset.mem_insert_self _ _))
    obtain ⟨hsum, hge, -⟩ := seq_phragmen_load_update_adds_cost I ℓ q t ht
    have hgrp : ∀ i ∈ N', ℓ i ≤ E - I.cost p := fun i hi =>
      le_trans (hge i) (le_trans (hmono i) (hE i hi))
    have hts : t ≤ s0 := by
      by_contra hlt; push_neg at hlt
      have hm := hmin p hp s0 hlt
      unfold phragmenEarned at hm
      have h1 : ∑ i ∈ N', max 0 (s0 - ℓ i) ≤ ∑ i ∈ supporters I p, max 0 (s0 - ℓ i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_max_left _ _
      have h2 : ∑ i ∈ N', (s0 - (E - I.cost p)) ≤ ∑ i ∈ N', max 0 (s0 - ℓ i) :=
        Finset.sum_le_sum fun i hi => le_trans (by linarith [hgrp i hi]) (le_max_right _ _)
      rw [Finset.sum_const, nsmul_eq_mul, hs0] at h2
      linarith
    set ℓ' := phragmenUpdate I ℓ q t with hℓ'
    have hℓ'le : ∀ i, ℓ' i ≤ π i + s0 := by
      intro i
      simp only [hℓ', phragmenUpdate]
      split_ifs
      · exact max_le (hℓ i) (by linarith [hπ i])
      · exact hℓ i
    have hsum' : ∑ i, ℓ' i = ∑ i, ℓ i + I.cost q := hsum
    have hcins : costSet I (insert q S) = costSet I S + I.cost q := by
      unfold costSet; rw [Finset.sum_insert haffq.1]; ring
    have hc' : costSet I (insert q S) ≤ ∑ i, ℓ' i := by rw [hcins, hsum']; linarith
    have hpS' : p ∉ insert q S := by
      rw [Finset.mem_insert, not_or]; exact ⟨fun h => hqp h.symm, hp.1⟩
    by_cases hp' : costSet I (insert q S) + I.cost p ≤ B
    · exact ih ⟨hpS', hp'⟩ hℓ'le hc' hE hpT
    · push_neg at hp'
      have hsplit := Finset.sum_sdiff (Finset.subset_univ N') (f := ℓ')
      have hsplitπ := Finset.sum_sdiff (Finset.subset_univ N') (f := π)
      have hπN : 0 ≤ ∑ i ∈ N', π i := Finset.sum_nonneg fun i _ => hπ i
      have hA : ∑ i ∈ N', ℓ' i ≤ (N'.card : ℝ) * (E - I.cost p) := by
        have := Finset.sum_le_sum fun i (hi : i ∈ N') => le_trans (hmono i) (hE i hi)
        rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
      have hBnd : ∑ i ∈ Finset.univ \ N', ℓ' i ≤ ∑ i ∈ Finset.univ \ N', π i + ((n : ℝ) - N'.card) * s0 := by
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ \ N') => hℓ'le i
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by
            simpa using Finset.card_le_univ N')] at this
        exact this
      linarith

end PhragMixEJRAux

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (P₀ Q : Finset P)
    (y : P → Fin n → ℝ) (hy0 : ∀ q i, 0 ≤ y q i)
    (hyA : ∀ q i, q ∉ I.approvals i → y q i = 0)
    (hysum : ∀ q ∈ P₀, ∑ i, y q i = I.cost q)
    (hQ : IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget)
      (fun i => ∑ q ∈ P₀, y q i) P₀ Q) (β : ℝ) :
    (∀ N' : Finset (Fin n), N'.Nonempty → β * (N'.card : ℝ) ≤ 1 →
      ∀ p ∈ commonApproved I N' \ Q, ∃ i ∈ N',
        β * (N'.card : ℝ) * (α * I.budget) / (n : ℝ) < costSatisfaction I i Q + I.cost p) ∧
    EJRPlus I (α / (n : ℝ)) Q := by
  classical
  obtain ⟨ℓf, hrun⟩ := hQ
  set π : Fin n → ℝ := fun i => ∑ q ∈ P₀, y q i with hπdef
  have hπ : ∀ i, 0 ≤ π i := fun i => Finset.sum_nonneg fun q _ => hy0 q i
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hBpos := I.budget_pos
  have hαB : 0 ≤ α * I.budget := mul_nonneg hα hBpos.le
  obtain ⟨hP0Q, -, -, -, -⟩ := seq_phragmen_run_properties I _ _ ℓf _ Q hrun
  have hsumπ : ∑ i, π i = costSet I P₀ := by
    simp only [hπdef]; rw [Finset.sum_comm]; unfold costSet
    exact Finset.sum_congr rfl hysum
  -- each voter's final load is at most her cost satisfaction
  have hπsat : ∀ i, π i ≤ costSatisfaction I i P₀ := by
    intro i
    unfold costSatisfaction costSet
    simp only [hπdef]
    rw [← Finset.sum_filter_add_sum_filter_not P₀ (fun q => q ∈ I.approvals i)]
    have hz : ∑ q ∈ P₀.filter (fun q => q ∉ I.approvals i), y q i = 0 :=
      Finset.sum_eq_zero fun q hq => hyA q i (Finset.mem_filter.mp hq).2
    rw [hz, add_zero, Finset.filter_mem_eq_inter]
    apply Finset.sum_le_sum
    intro q hq
    rw [← hysum q (Finset.mem_inter.mp hq).1]
    exact Finset.single_le_sum (fun j _ => hy0 q j) (Finset.mem_univ i)
  have hsatsplit : ∀ i, costSatisfaction I i Q = costSatisfaction I i P₀ + costSatisfaction I i (Q \ P₀) := by
    intro i
    unfold costSatisfaction costSet
    rw [← Finset.sum_union]
    · congr 1; ext q
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hqQ, hqA⟩
        by_cases hq0 : q ∈ P₀
        · exact Or.inl ⟨hq0, hqA⟩
        · exact Or.inr ⟨⟨hqQ, hq0⟩, hqA⟩
      · rintro (⟨hq0, hqA⟩ | ⟨⟨hqQ, _⟩, hqA⟩)
        · exact ⟨hP0Q hq0, hqA⟩
        · exact ⟨hqQ, hqA⟩
    · rw [Finset.disjoint_left]
      intro q h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
  have hvl : ∀ i, ℓf i ≤ costSatisfaction I i Q := by
    intro i
    have := (seq_phragmen_voter_load_increase_le_cost_satisfaction I _ π P₀ ℓf Q hrun i).2
    linarith [hπsat i, hsatsplit i]
  have main : ∀ (β : ℝ) (N' : Finset (Fin n)), N'.Nonempty → β * (N'.card : ℝ) ≤ 1 →
      ∀ p ∈ commonApproved I N' \ Q, ∃ i ∈ N',
        β * (N'.card : ℝ) * (α * I.budget) / (n : ℝ) < costSatisfaction I i Q + I.cost p := by
    intro β N' hN' hβ p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpc, hpQ⟩ := hp
    by_contra hall
    push_neg at hall
    set E := β * (N'.card : ℝ) * (α * I.budget) / (n : ℝ) with hEdef
    set c := I.cost p with hcdef
    have hc := I.cost_pos p
    have hk : (1 : ℝ) ≤ N'.card := by exact_mod_cast hN'.card_pos
    have hsub : N' ⊆ supporters I p := by
      intro i hi
      unfold supporters; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpc).2 i hi⟩
    have hsat_nn : ∀ i, 0 ≤ costSatisfaction I i Q := fun i =>
      Finset.sum_nonneg fun q _ => (I.cost_pos q).le
    obtain ⟨i0, hi0⟩ := hN'
    have hEc : c ≤ E := by linarith [hall i0 hi0, hsat_nn i0]
    have hnE : E * n = β * N'.card * (α * I.budget) := by
      rw [hEdef]; field_simp
    have hEB : E * n ≤ α * I.budget := by
      rw [hnE]
      have hE0 : 0 < E * n := by nlinarith
      rw [hnE] at hE0
      nlinarith
    set k : ℝ := (N'.card : ℝ) with hkdef
    set s0 := E - c + c / k with hs0def
    have hck : c / k * k = c := div_mul_cancel₀ c (by linarith)
    have hs0 : k * (s0 - (E - c)) = c := by rw [hs0def]; linarith [hck]
    have hu : c / k ≤ c := div_le_self hc.le hk
    have hu0 : 0 < c / k := div_pos hc (by linarith)
    have hs0nn : 0 ≤ s0 := by rw [hs0def]; linarith
    have hH : ∑ i, π i + k * (E - c) + ((n : ℝ) - k) * s0 + c ≤ costSet I P₀ + α * I.budget := by
      rw [hsumπ]
      have : k * (E - c) + ((n : ℝ) - k) * s0 + c = E * n - n * (c - c / k) := by
        rw [hs0def]; nlinarith [hck]
      have : 0 ≤ (n : ℝ) * (c - c / k) := mul_nonneg hn.le (by linarith)
      linarith
    have hEle : E ≤ α * I.budget := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast I.n_pos
      nlinarith
    have hpP0 : p ∉ P₀ := fun h => hpQ (hP0Q h)
    exact PhragMixEJRAux.key I _ p N' ⟨i0, hi0⟩ hsub π hπ E s0 hs0 hs0nn hH π P₀ ℓf Q hrun
      ⟨hpP0, by linarith⟩
      (fun i => by linarith [hπ i])
      (by rw [hsumπ])
      (fun i hi => by linarith [hvl i, hall i hi])
      hpQ
  refine ⟨main β, ?_⟩
  intro N' hN' p hp
  have h := main (1 / (n : ℝ)) N' hN' (by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hn]
    exact_mod_cast (by simpa using Finset.card_le_univ N')) p hp
  obtain ⟨i, hi, hlt⟩ := h
  refine ⟨i, hi, lt_of_le_of_lt (le_of_eq ?_) hlt⟩
  ring
