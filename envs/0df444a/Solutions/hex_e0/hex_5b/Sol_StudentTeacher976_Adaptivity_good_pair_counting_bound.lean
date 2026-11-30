-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.good_pair_counting_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:00:14.14053+00:00
-- url     : https://prove2.me/submissions/11dd1b76-4de4-4524-ab5b-b3761668c121

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false
open scoped BigOperators Classical

/-- The good-pair counting inequality immediately after Claim 3.1, p.20. -/
theorem solution {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    U.card.choose k ≤ ∑ S ∈ U.powersetCard (k - 1),
      (U.filter fun x => x ∉ S ∧ G S x).card := by
  classical
  let A := U.powersetCard (k - 1)
  let C := fun S : Finset α => U.filter fun x => x ∉ S ∧ G S x
  let P := A.sigma C
  have hsurj : Set.SurjOn (fun p : (T : Finset α) × α => insert p.2 p.1)
      (P : Set ((T : Finset α) × α)) (U.powersetCard k : Set (Finset α)) := by
    intro V hV
    obtain ⟨hVU, hVk⟩ := Finset.mem_powersetCard.mp hV
    obtain ⟨x, hx, hG⟩ := hgood V hVU hVk
    refine ⟨⟨V.erase x, x⟩, ?_, Finset.insert_erase hx⟩
    simp only [P, Finset.mem_coe, Finset.mem_sigma, A, C, Finset.mem_powersetCard,
      Finset.mem_filter]
    exact ⟨⟨(Finset.erase_subset x V).trans hVU,
      by simp [Finset.card_erase_of_mem hx, hVk]⟩,
      hVU hx, Finset.notMem_erase x V, hG⟩
  calc
    U.card.choose k = (U.powersetCard k).card :=
      (Finset.card_powersetCard _ _).symm
    _ ≤ P.card := Finset.card_le_card_of_surjOn _ hsurj
    _ = ∑ S ∈ A, (C S).card := Finset.card_sigma _ _
    _ = _ := rfl
