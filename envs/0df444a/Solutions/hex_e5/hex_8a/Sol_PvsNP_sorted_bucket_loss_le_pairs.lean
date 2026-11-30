-- Prove2me | solution 1 for PvsNP.sorted_bucket_loss_le_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T01:34:09.628508+00:00
-- url     : https://prove2.me/submissions/832c9318-70d8-4c53-99b0-a3059ae5c48e

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem solution {Bucket : Type} [DecidableEq Bucket]
    (size : ℕ) (bucket : Fin size → Bucket) :
    size - ((Finset.univ : Finset (Fin size)).image bucket).card ≤
      ((Finset.univ : Finset (Fin size × Fin size)).filter
        (fun p => p.1 < p.2 ∧ bucket p.1 = bucket p.2)).card := by
  classical
  let first (j : Fin size) := ¬ ∃ i : Fin size, i < j ∧ bucket i = bucket j
  let winners := (Finset.univ : Finset (Fin size)).filter first
  let losers := (Finset.univ : Finset (Fin size)).filter fun j => ¬ first j
  let pairs := (Finset.univ : Finset (Fin size × Fin size)).filter
    (fun p => p.1 < p.2 ∧ bucket p.1 = bucket p.2)
  have sameImage : winners.image bucket = Finset.univ.image bucket := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image (Finset.subset_univ winners)
    · intro b mem
      obtain ⟨j, _, eqj⟩ := Finset.mem_image.mp mem
      let candidates := (Finset.univ : Finset (Fin size)).filter fun i => bucket i = b
      have nonempty : candidates.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eqj⟩⟩
      let i := candidates.min' nonempty
      have ei : bucket i = b := (Finset.mem_filter.mp (Finset.min'_mem candidates nonempty)).2
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ei⟩
      rintro ⟨earlier, smaller, eq⟩
      have belongs : earlier ∈ candidates :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.trans ei⟩
      exact not_lt_of_ge (Finset.min'_le candidates earlier belongs) smaller
  have injective : Set.InjOn bucket ↑winners := by
    intro i hi j hj eq
    have firstI := (Finset.mem_filter.mp hi).2
    have firstJ := (Finset.mem_filter.mp hj).2
    rcases lt_trichotomy i j with earlier | equal | later
    · exact False.elim (firstJ ⟨i, earlier, eq⟩)
    · exact equal
    · exact False.elim (firstI ⟨j, later, eq.symm⟩)
  have winnersCard : winners.card = (Finset.univ.image bucket).card := by
    rw [← sameImage, Finset.card_image_of_injOn injective]
  have partition : winners.card + losers.card = size := by
    simpa only [winners, losers, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin size))) (p := first))
  have contained : losers ⊆ pairs.image Prod.snd := by
    intro j mem
    have found : ∃ i : Fin size, i < j ∧ bucket i = bucket j :=
      not_not.mp (Finset.mem_filter.mp mem).2
    obtain ⟨i, before, same⟩ := found
    exact Finset.mem_image.mpr ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, before, same⟩, rfl⟩
  have lower : losers.card ≤ pairs.card := (Finset.card_le_card contained).trans Finset.card_image_le
  have canceled : size - (Finset.univ.image bucket).card = losers.card := by omega
  exact canceled.trans_le lower
