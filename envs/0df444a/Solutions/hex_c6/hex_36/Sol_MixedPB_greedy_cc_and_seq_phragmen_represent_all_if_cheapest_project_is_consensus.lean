-- Prove2me | solution 1 for MixedPB.greedy_cc_and_seq_phragmen_represent_all_if_cheapest_project_is_consensus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:41:44.377386+00:00
-- url     : https://prove2.me/submissions/a77fc43f-9747-4f18-a071-6fbaa87cf70d

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

set_option autoImplicit false

namespace MixedPB
namespace CheapConsensus

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma card_pos (I : Instance n P) (q : P) : (0 : ℝ) < (supporters I q).card := by
  exact_mod_cast Finset.card_pos.mpr (I.support_nonempty q)

lemma gcc_mono (I : Instance n P) {B : ℝ} {S T : Finset P}
    (h : GreedyCCRun I B S T) : S ⊆ T := by
  induction h with
  | stop => exact le_rfl
  | step S T p _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih

lemma phrag_mono (I : Instance n P) {B : ℝ} {ℓ ℓf : Fin n → ℝ} {S T : Finset P}
    (h : SeqPhragmenRun I B ℓ S ℓf T) : S ⊆ T := by
  induction h with
  | stop => exact le_rfl
  | step ℓ S ℓf T p t _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih

lemma full_of_card (I : Instance n P) (p : P) (h : n ≤ (supporters I p).card) :
    supporters I p = Finset.univ := by
  apply Finset.eq_univ_of_card
  have : (supporters I p).card ≤ n := by
    have := Finset.card_le_univ (supporters I p); rwa [Fintype.card_fin] at this
  rw [Fintype.card_fin]; omega

lemma covered (I : Instance n P) (p : P) (hp : supporters I p = Finset.univ) (T : Finset P)
    (hT : p ∈ T) (i : Fin n) : (I.approvals i ∩ T).Nonempty := by
  have hi : i ∈ supporters I p := by rw [hp]; simp
  simp only [supporters, Finset.mem_filter] at hi
  exact ⟨p, Finset.mem_inter.mpr ⟨hi.2, hT⟩⟩

lemma score_empty (I : Instance n P) (q : P) :
    greedyCCScore I ∅ q = (supporters I q).card / I.cost q := by
  unfold greedyCCScore
  congr 3
  exact Finset.filter_true_of_mem (fun i _ => by simp)

lemma earned_zero (I : Instance n P) (q : P) (s : ℝ) :
    phragmenEarned I (fun _ => 0) q s = (supporters I q).card * max 0 s := by
  unfold phragmenEarned
  simp [Finset.sum_const, nsmul_eq_mul]

end CheapConsensus
end MixedPB

open MixedPB MixedPB.CheapConsensus in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (y : P) (hy : supporters I y = Finset.univ) (hcost : I.cost y ≤ I.budget)
    (hcheap : ∀ q, I.cost y ≤ I.cost q) :
    (∀ T, GreedyCCRun I I.budget ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) ∧
    (∀ ℓf T, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T →
      ∀ i, (I.approvals i ∩ T).Nonempty) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hcardy : ((supporters I y).card : ℝ) = n := by rw [hy]; simp
  have haffy : AffordableAt I I.budget ∅ y := ⟨by simp, by simpa [costSet] using hcost⟩
  have hcy := I.cost_pos y
  constructor
  · intro T h
    cases h with
    | stop _ hstop =>
      exfalso
      rcases hstop with hex | hall
      · exact absurd haffy.2 (not_le.mpr (hex y (by simp)))
      · obtain ⟨x, hx⟩ := hall ⟨0, I.n_pos⟩
        simp at hx
    | step _ _ p _ _ hmax hrest =>
      have h1 := hmax y haffy
      rw [score_empty, score_empty, hcardy] at h1
      have hcp := I.cost_pos p
      have hNp := card_pos I p
      have h2 : (n : ℝ) / I.cost p ≤ n / I.cost y :=
        div_le_div_of_nonneg_left hn.le hcy (hcheap p)
      have h3 : (n : ℝ) / I.cost p ≤ (supporters I p).card / I.cost p := le_trans h2 h1
      rw [div_le_div_iff_of_pos_right hcp] at h3
      exact covered I p (full_of_card I p (by exact_mod_cast h3)) T (gcc_mono I hrest (by simp))
  · intro ℓf T h
    cases h with
    | stop _ _ hstop =>
      exfalso
      rcases hstop with hex | hnone
      · exact absurd haffy.2 (not_le.mpr (hex y (by simp)))
      · have := hnone y haffy
        rw [hy] at this
        have h0 : (⟨0, I.n_pos⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
        rw [this] at h0; simp at h0
    | step _ _ _ _ p t _ ht hmin hrest =>
      have hcp := I.cost_pos p
      have hNp := card_pos I p
      rw [earned_zero] at ht
      have htpos : 0 < t := by
        by_contra hle
        push Not at hle
        rw [max_eq_left hle] at ht; linarith
      rw [max_eq_right htpos.le] at ht
      -- `t ≤ c(y)/n`
      have hty : t ≤ I.cost y / n := by
        by_contra hlt
        push Not at hlt
        have := hmin y haffy (I.cost y / n) hlt
        rw [earned_zero, hcardy, max_eq_right (by positivity)] at this
        field_simp at this
        linarith
      -- `c(p) = |N_p| t ≤ |N_p| c(y)/n ≤ |N_p| c(p)/n`
      have hkey : I.cost p * n ≤ (supporters I p).card * I.cost p := by
        have e1 : I.cost p * n = (supporters I p).card * t * n := by rw [ht]
        have e2 : t * n ≤ I.cost y := by rwa [le_div_iff₀ hn] at hty
        rw [e1]
        calc (supporters I p).card * t * n = (supporters I p).card * (t * n) := by ring
          _ ≤ (supporters I p).card * I.cost y := mul_le_mul_of_nonneg_left e2 hNp.le
          _ ≤ _ := mul_le_mul_of_nonneg_left (hcheap p) hNp.le
      have : (n : ℝ) ≤ (supporters I p).card := by
        rw [mul_comm] at hkey
        exact le_of_mul_le_mul_right hkey hcp
      exact covered I p (full_of_card I p (by exact_mod_cast this)) T
        (phrag_mono I hrest (by simp))
