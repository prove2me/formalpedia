-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.good_pair_counting_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:05:31.634868+00:00
-- url     : https://prove2.me/submissions/0134c129-49c3-425d-adde-ef978004cdbc

import Theorems.hex_86.hex_50.Thm_StudentTeacher976_Adaptivity_good_pair_incidence_identity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

section
open scoped BigOperators Classical
open StudentTeacher976.Adaptivity
theorem solution {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    U.card.choose k ≤ ∑ S ∈ U.powersetCard (k - 1),
      (U.filter fun x => x ∉ S ∧ G S x).card := by
  classical
  rw [←good_pair_incidence_identity U k hk G]
  calc
    U.card.choose k=(U.powersetCard k).card := (Finset.card_powersetCard _ _).symm
    _=∑ _V∈U.powersetCard k,1 := by simp
    _≤_ := by
      apply Finset.sum_le_sum
      intro V hV
      obtain ⟨hVU,hVk⟩ := Finset.mem_powersetCard.mp hV
      obtain ⟨x,hx,hG⟩ := hgood V hVU hVk
      exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hG⟩⟩
end
