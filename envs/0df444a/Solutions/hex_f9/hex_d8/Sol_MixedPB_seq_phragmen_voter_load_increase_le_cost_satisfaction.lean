-- Prove2me | solution 1 for MixedPB.seq_phragmen_voter_load_increase_le_cost_satisfaction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:35:53.166159+00:00
-- url     : https://prove2.me/submissions/3b921fa6-b4c5-4b98-a8e7-759fddd2c341

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace PhragVoterLoadAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma update_le (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ)
    (ht : phragmenEarned I ℓ p t = I.cost p) (i : Fin n) :
    phragmenUpdate I ℓ p t i ≤ ℓ i + (if p ∈ I.approvals i then I.cost p else 0) := by
  unfold phragmenUpdate
  by_cases hi : i ∈ supporters I p
  · have hp : p ∈ I.approvals i := by
      unfold supporters at hi; rw [Finset.mem_filter] at hi; exact hi.2
    rw [if_pos hi, if_pos hp]
    have hle : max 0 (t - ℓ i) ≤ I.cost p := by
      rw [← ht]; unfold phragmenEarned
      exact Finset.single_le_sum (f := fun j => max 0 (t - ℓ j))
        (fun j _ => le_max_left _ _) hi
    rcases le_total (ℓ i) t with h | h
    · rw [max_eq_right h]; rw [max_eq_right (by linarith)] at hle; linarith
    · rw [max_eq_left h]; linarith [(I.cost_pos p).le]
  · rw [if_neg hi]
    split_ifs <;> linarith [(I.cost_pos p).le]

lemma update_ge (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) (i : Fin n) :
    ℓ i ≤ phragmenUpdate I ℓ p t i := by
  unfold phragmenUpdate
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma cs_split (I : Instance n P) (i : Fin n) (S T : Finset P) (p : P) (hpT : p ∈ T)
    (hpS : p ∉ S) :
    costSatisfaction I i (T \ S)
      = costSatisfaction I i (T \ insert p S) + (if p ∈ I.approvals i then I.cost p else 0) := by
  unfold costSatisfaction costSet
  by_cases hp : p ∈ I.approvals i
  · rw [if_pos hp]
    have hset : (T \ S) ∩ I.approvals i = insert p ((T \ insert p S) ∩ I.approvals i) := by
      ext q
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hqT, hqS⟩, hqA⟩
        by_cases hqp : q = p
        · exact Or.inl hqp
        · exact Or.inr ⟨⟨hqT, fun h => h.elim hqp hqS⟩, hqA⟩
      · rintro (rfl | ⟨⟨hqT, hqS⟩, hqA⟩)
        · exact ⟨⟨hpT, hpS⟩, hp⟩
        · exact ⟨⟨hqT, fun h => hqS (Or.inr h)⟩, hqA⟩
    have hnot : p ∉ (T \ insert p S) ∩ I.approvals i := by
      simp
    rw [hset, Finset.sum_insert hnot]; ring
  · rw [if_neg hp, add_zero]
    congr 1
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hqT, hqS⟩, hqA⟩
      refine ⟨⟨hqT, ?_⟩, hqA⟩
      rintro (rfl | h)
      · exact hp hqA
      · exact hqS h
    · rintro ⟨⟨hqT, hqS⟩, hqA⟩
      exact ⟨⟨hqT, fun h => hqS (Or.inr h)⟩, hqA⟩

lemma main (I : Instance n P) (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ)
    (T : Finset P) (h : SeqPhragmenRun I B ℓ S ℓf T) :
    S ⊆ T ∧ ∀ i, ℓ i ≤ ℓf i ∧ ℓf i ≤ ℓ i + costSatisfaction I i (T \ S) := by
  induction h with
  | stop ℓ S hstop =>
    refine ⟨subset_rfl, fun i => ⟨le_rfl, ?_⟩⟩
    have : costSatisfaction I i (S \ S) = 0 := by
      simp [costSatisfaction, costSet]
    rw [this, add_zero]
  | step ℓ S ℓf T p t haff ht hmin hrest ih =>
    obtain ⟨hsub, hld⟩ := ih
    have hpT : p ∈ T := hsub (Finset.mem_insert_self p S)
    refine ⟨fun x hx => hsub (Finset.mem_insert_of_mem hx), fun i => ?_⟩
    obtain ⟨h1, h2⟩ := hld i
    have hge := update_ge I ℓ p t i
    have hle := update_le I ℓ p t ht i
    rw [cs_split I i S T p hpT haff.1]
    exact ⟨le_trans hge h1, by linarith⟩

end PhragVoterLoadAux

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ)
    (T : Finset P) (h : SeqPhragmenRun I B ℓ S ℓf T) (i : Fin n) :
    ℓ i ≤ ℓf i ∧ ℓf i ≤ ℓ i + costSatisfaction I i (T \ S) := by
  exact (PhragVoterLoadAux.main I B ℓ S ℓf T h).2 i
