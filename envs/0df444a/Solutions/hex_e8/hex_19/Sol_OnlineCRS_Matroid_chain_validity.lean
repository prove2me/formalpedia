-- Prove2me | solution 1 for OnlineCRS.Matroid.chain_validity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:20:44.39925+00:00
-- url     : https://prove2.me/submissions/710ffdee-fd6b-402b-9b92-22b7e7f056af

import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Data.Fintype.Powerset
import Definitions.hex_99.hex_94.Def_OnlineCRS_Matroid_Construction

open scoped Matroid
open OnlineCRS.Matroid

theorem solution {α : Type} [Fintype α] [DecidableEq α]
    (M : Matroid α) (hE : M.E = Set.univ) (Nch : ℕ → Finset α) (ℓ : ℕ)
    (hstart : Nch 0 = Finset.univ)
    (hstrict : ∀ i < ℓ, Nch (i + 1) ⊂ Nch i)
    (hend : Nch ℓ = ∅) :
    IsGreedyFamily (fun I : Finset α => M.Indep (I : Set α)) (chainFamily M Nch ℓ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simp [chainFamily]
  · intro I hI J hJI
    simp only [chainFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    intro i hi
    apply (hI i hi).subset
    intro e he
    simp only [Finset.mem_coe, Finset.mem_inter] at he ⊢
    exact ⟨hJI he.1, he.2⟩
  · intro I hI
    simp only [chainFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hI
    have hstep : ∀ i < ℓ, M.Indep (↑(I ∩ Nch (i + 1)) : Set α) →
        M.Indep (↑(I ∩ Nch i) : Set α) := by
      intro i hi htail
      have hsub : Nch (i + 1) ⊆ Nch i := (hstrict i hi).subset
      have hpart : (M ／ (Nch (i + 1) : Set α)).Indep
          (↑(I ∩ (Nch i \ Nch (i + 1))) : Set α) := (hI i hi).of_restrict
      have hun : (↑(I ∩ Nch (i + 1)) : Set α) ∪ (Nch (i + 1) : Set α) =
          (Nch (i + 1) : Set α) := Set.union_eq_right.mpr (by
        intro e he
        exact (Finset.mem_inter.mp he).2)
      have hc : ((M ／ (↑(I ∩ Nch (i + 1)) : Set α)) ／ (Nch (i + 1) : Set α)).Indep
          (↑(I ∩ (Nch i \ Nch (i + 1))) : Set α) := by
        rw [M.contract_contract, hun]
        exact hpart
      have hmerge := (htail.contract_indep_iff.mp hc.of_contract).2
      have hsets : (↑(I ∩ (Nch i \ Nch (i + 1))) : Set α) ∪
          (↑(I ∩ Nch (i + 1)) : Set α) = (↑(I ∩ Nch i) : Set α) := by
        ext e
        simp only [Set.mem_union, Finset.mem_coe, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨heI, heN, heNot⟩ | ⟨heI, heN⟩)
          · exact ⟨heI, heN⟩
          · exact ⟨heI, hsub heN⟩
        · rintro ⟨heI, heN⟩
          by_cases heNext : e ∈ Nch (i + 1)
          · exact Or.inr ⟨heI, heNext⟩
          · exact Or.inl ⟨heI, heN, heNext⟩
      rwa [hsets] at hmerge
    have hlast : M.Indep (↑(I ∩ Nch ℓ) : Set α) := by simp [hend]
    have hfirst := Nat.decreasingInduction
      (motive := fun i _ => M.Indep (↑(I ∩ Nch i) : Set α)) hstep hlast (Nat.zero_le ℓ)
    simpa [hstart] using hfirst
