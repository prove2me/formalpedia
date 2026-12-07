-- Prove2me | solution 1 for LinSSWorst.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:08:27.081648+00:00
-- url     : https://prove2.me/submissions/dedb88a4-56fc-41c1-8491-982146fc1474

import Mathlib
import Definitions.hex_7e.hex_58.Def_LinSSWorst_Realizes
import Definitions.hex_eb.hex_c3.Def_LinSSWorst_construction31
import Theorems.hex_36.hex_29.Thm_LinSSWorst_theorem_3_2_correctness
import Theorems.hex_5c.hex_fe.Thm_LinSSWorst_theorem_3_2_privacy

open LinSSWorst

lemma card_sub_not_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    Fintype.card {T : Finset (Fin n) // T ⊆ S ∧ i ∉ T} = 2 ^ (S.card - 1) := by
  have e : {T : Finset (Fin n) // T ⊆ S ∧ i ∉ T} ≃ {T : Finset (Fin n) // T ∈ (S.erase i).powerset} :=
    Equiv.subtypeEquivRight fun T => by
      rw [Finset.mem_powerset]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        exact Finset.mem_erase.2 ⟨fun h => h2 (h ▸ hx), h1 hx⟩
      · intro h
        exact ⟨h.trans (Finset.erase_subset _ _), fun h' => (Finset.mem_erase.1 (h h')).1 rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powerset, Finset.card_erase_of_mem hi]

lemma card_sub_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    Fintype.card {U : Finset (Fin n) // U ⊆ S ∧ i ∈ U} = 2 ^ (S.card - 1) := by
  rw [← card_sub_not_mem S i hi]
  refine Fintype.card_congr
    { toFun := fun U => ⟨U.1.erase i, (Finset.erase_subset _ _).trans U.2.1, by simp⟩
      invFun := fun T => ⟨insert i T.1, Finset.insert_subset hi T.2.1, by simp⟩
      left_inv := fun U => Subtype.ext (Finset.insert_erase U.2.2)
      right_inv := fun T => Subtype.ext (Finset.erase_insert T.2.2) }

theorem solution {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : (Fin n → Bool) → Bool) (hf : IsAccessStructure f) (L : Finset (Fin n))
    (hL : L.Nonempty) (hR : Lᶜ.Nonempty) :
    Realizes f (construction31 F f L) ∧
    (∀ i ∈ L, Fintype.card (ShareIdx L i) = 2 ^ (L.card - 1)) ∧
    (∀ i ∉ L, Fintype.card (ShareIdx L i) = 2 ^ (Lᶜ.card - 1) + 1) := by
  refine ⟨⟨theorem_3_2_correctness f hf L hL hR, theorem_3_2_privacy f hf L hL hR⟩, ?_, ?_⟩
  · intro i hi
    have h0 : IsEmpty {_o : Option {T : Finset (Fin n) // T ⊆ Lᶜ ∧ i ∉ T} // i ∉ L} :=
      ⟨fun o => o.2 hi⟩
    rw [Fintype.card_sum, Fintype.card_eq_zero (α := {_o : Option _ // i ∉ L}), add_zero,
      card_sub_mem L i hi]
  · intro i hi
    have h0 : IsEmpty {U : Finset (Fin n) // U ⊆ L ∧ i ∈ U} :=
      ⟨fun U => hi (U.2.1 U.2.2)⟩
    rw [Fintype.card_sum, Fintype.card_eq_zero (α := {U : Finset (Fin n) // U ⊆ L ∧ i ∈ U}),
      zero_add, Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => hi), Fintype.card_option, card_sub_not_mem Lᶜ i (Finset.mem_compl.2 hi)]
