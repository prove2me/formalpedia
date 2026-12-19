-- Prove2me | solution 1 for MixedPB.seq_phragmen_run_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:03:23.535911+00:00
-- url     : https://prove2.me/submissions/cbc793b2-7970-4c39-8bf4-1dda7c272a26

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace PhragRunAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma update_sum (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ)
    (ht : phragmenEarned I ℓ p t = I.cost p) :
    ∑ i, phragmenUpdate I ℓ p t i = ∑ i, ℓ i + I.cost p := by
  have hterm : ∀ i, phragmenUpdate I ℓ p t i
      = ℓ i + (if i ∈ supporters I p then max 0 (t - ℓ i) else 0) := by
    intro i
    unfold phragmenUpdate
    split_ifs
    · rcases le_total (ℓ i) t with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    · ring
  unfold phragmenEarned at ht
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ht]

lemma update_ge (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) (i : Fin n) :
    ℓ i ≤ phragmenUpdate I ℓ p t i := by
  unfold phragmenUpdate
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

end PhragRunAux

open PhragRunAux in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (ℓ ℓf : Fin n → ℝ) (S T : Finset P)
    (h : SeqPhragmenRun I B ℓ S ℓf T) :
    S ⊆ T ∧ (costSet I S ≤ B → costSet I T ≤ B) ∧ ExhaustiveAt I B T ∧
    (∀ i, ℓ i ≤ ℓf i) ∧ ∑ i, ℓf i = ∑ i, ℓ i + (costSet I T - costSet I S) := by
  induction h with
  | stop ℓ S hstop =>
    refine ⟨subset_rfl, id, ?_, fun _ => le_rfl, by ring⟩
    rcases hstop with hex | hnone
    · exact hex
    · intro q hq
      by_contra hle
      rw [not_lt] at hle
      have hemp := hnone q ⟨hq, hle⟩
      obtain ⟨i, hi⟩ := I.support_nonempty q
      have : i ∈ supporters I q := by simpa [supporters] using hi
      rw [hemp] at this
      exact absurd this (Finset.notMem_empty i)
  | step ℓ S ℓf T p t haff ht hmin hrest ih =>
    obtain ⟨hsub, hfeas, hex, hmono, hsum⟩ := ih
    have hins : costSet I (insert p S) = costSet I S + I.cost p := by
      unfold costSet; rw [Finset.sum_insert haff.1]; ring
    refine ⟨(Finset.subset_insert p S).trans hsub, fun _ => hfeas (by rw [hins]; exact haff.2),
      hex, fun i => (update_ge I ℓ p t i).trans (hmono i), ?_⟩
    rw [hsum, update_sum I ℓ p t ht, hins]; ring
