-- Prove2me | solution 1 for MixedPB.seq_phragmen_represents_voter_with_project_within_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:00:34.518744+00:00
-- url     : https://prove2.me/submissions/5de1f198-aaf4-4346-b2ba-fe29aba8b2cc

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

set_option autoImplicit false

namespace MixedPB
namespace PhragCheapRep

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma mono (I : Instance n P) {B : ℝ} {ℓ ℓf : Fin n → ℝ} {S T : Finset P}
    (h : SeqPhragmenRun I B ℓ S ℓf T) : S ⊆ T := by
  induction h with
  | stop => exact le_rfl
  | step ℓ S ℓf T p t _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih

lemma load_sum (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    ∑ j, phragmenUpdate I ℓ p t j = ∑ j, ℓ j + phragmenEarned I ℓ p t := by
  unfold phragmenEarned
  have h : ∀ j, phragmenUpdate I ℓ p t j =
      ℓ j + if j ∈ supporters I p then max 0 (t - ℓ j) else 0 := by
    intro j
    unfold phragmenUpdate
    split_ifs
    · rcases le_total (ℓ j) t with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    · ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma sum_bound (ℓ : Fin n → ℝ) (i : Fin n) (c : ℝ) (hi : ℓ i = 0) (hle : ∀ j, ℓ j ≤ c) :
    ∑ j, ℓ j + c ≤ n * c := by
  have : ∑ j, ℓ j + c = ∑ j, (ℓ j + if j = i then c else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  rw [this]
  calc ∑ j, (ℓ j + if j = i then c else 0) ≤ ∑ _j : Fin n, c := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj, hle j]
    _ = n * c := by simp

lemma main (I : Instance n P) (i : Fin n) (q : P) (hq : q ∈ I.approvals i)
    (hc : (n : ℝ) * I.cost q ≤ I.budget) {ℓ ℓf : Fin n → ℝ} {S T : Finset P}
    (h : SeqPhragmenRun I I.budget ℓ S ℓf T) :
    I.approvals i ∩ T = ∅ → ℓ i = 0 → (∀ j, ℓ j ≤ I.cost q) →
      costSet I S ≤ ∑ j, ℓ j → False := by
  have hiq : i ∈ supporters I q := by simp [supporters, hq]
  induction h with
  | stop ℓ S hstop =>
    intro hT hi hle hS
    have hqS : q ∉ S := by
      intro hqS
      have : q ∈ I.approvals i ∩ S := Finset.mem_inter.mpr ⟨hq, hqS⟩
      rw [hT] at this; simp at this
    have hb := sum_bound ℓ i (I.cost q) hi hle
    have haff : AffordableAt I I.budget S q := ⟨hqS, by linarith⟩
    rcases hstop with hex | hnone
    · have := hex q hqS; linarith
    · have := hnone q haff
      rw [this] at hiq; simp at hiq
  | step ℓ S ℓf T p t haffp ht hmin hrest ih =>
    intro hT hi hle hS
    have hST := mono I hrest
    have hqS : q ∉ S := by
      intro hqS
      have : q ∈ I.approvals i ∩ T :=
        Finset.mem_inter.mpr ⟨hq, hST (Finset.mem_insert_of_mem hqS)⟩
      rw [hT] at this; simp at this
    have hb := sum_bound ℓ i (I.cost q) hi hle
    have haff : AffordableAt I I.budget S q := ⟨hqS, by linarith⟩
    -- the purchase time is at most `c(q)`
    have htq : t ≤ I.cost q := by
      by_contra hlt
      push Not at hlt
      have h1 := hmin q haff (I.cost q) hlt
      unfold phragmenEarned at h1
      have h2 : max 0 (I.cost q - ℓ i) ≤ ∑ j ∈ supporters I q, max 0 (I.cost q - ℓ j) :=
        Finset.single_le_sum (f := fun j => max 0 (I.cost q - ℓ j))
          (fun j _ => le_max_left _ _) hiq
      rw [hi, sub_zero, max_eq_right (I.cost_pos q).le] at h2
      linarith
    have hip : i ∉ supporters I p := by
      intro hip
      simp only [supporters, Finset.mem_filter] at hip
      have : p ∈ I.approvals i ∩ T :=
        Finset.mem_inter.mpr ⟨hip.2, hST (Finset.mem_insert_self p S)⟩
      rw [hT] at this; simp at this
    apply ih hT
    · simp [phragmenUpdate, hip, hi]
    · intro j
      unfold phragmenUpdate
      split_ifs
      · exact max_le (hle j) htq
      · exact hle j
    · rw [load_sum, ht]
      have : costSet I (insert p S) = costSet I S + I.cost p := by
        unfold costSet; rw [Finset.sum_insert haffp.1, add_comm]
      linarith

end PhragCheapRep
end MixedPB

open MixedPB MixedPB.PhragCheapRep in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T)
    (i : Fin n) (q : P) (hq : q ∈ I.approvals i) (hc : I.cost q ≤ I.budget / n) :
    (I.approvals i ∩ T).Nonempty := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hc' : (n : ℝ) * I.cost q ≤ I.budget := by
    rw [le_div_iff₀ hn] at hc; linarith
  by_contra hne
  exact main I i q hq hc' h (Finset.not_nonempty_iff_eq_empty.mp hne) rfl
    (fun _ => (I.cost_pos q).le) (by simp [costSet])
