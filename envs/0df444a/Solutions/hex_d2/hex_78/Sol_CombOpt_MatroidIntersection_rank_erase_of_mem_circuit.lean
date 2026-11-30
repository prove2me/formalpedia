-- Prove2me | solution 1 for CombOpt.MatroidIntersection.rank_erase_of_mem_circuit
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:22:08.983787+00:00
-- url     : https://prove2.me/submissions/3bd0e4df-915c-476b-851d-7123099c2cd5

import Mathlib
import Definitions.hex_2a.hex_12.Def_CombOpt_MatroidIntersection_Matroid
import Definitions.hex_da.hex_da.Def_CombOpt_MatroidIntersection_rank
import Definitions.hex_f6.hex_c2.Def_EdmondsPartition_Main_Basic

/-!
Informal proof. In a matroid every basis (maximal independent subset) of `X` has size `r(X)`:
`rank` is the maximum of the basis sizes, a basis exists, and (M2) makes all of them equal.
`C − e` is a proper subset of the circuit `C`, so it is independent; extend it to a basis `B` of
`A − e`. Then `B` is also a basis of `A`: if `B ⊆ K ⊆ A` with `K` independent, either `e ∈ K`, and
then `C ⊆ (C − e) + e ⊆ K` would be independent, which is false; or `K ⊆ A − e`, and maximality of
`B` in `A − e` gives `K = B`. Hence `r(A − e) = |B| = r(A)`.
-/

open EdmondsPartition.Main

section
universe u_1

theorem exists_isMaxIndepIn_superset {S : Type u_1} [DecidableEq S] (Indep : Finset S → Prop)
    {I A : Finset S} (hI : Indep I) (hIA : I ⊆ A) : ∃ B, I ⊆ B ∧ IsMaxIndepIn Indep A B := by
  classical
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image
    (A.powerset.filter (fun K => I ⊆ K ∧ Indep K)) Finset.card ⟨I, by simp [hIA, hI]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hK hmax
  refine ⟨K, hK.2.1, hK.1, hK.2.2, fun J hKJ hJA hJ => ?_⟩
  exact (Finset.eq_of_subset_of_card_le hKJ (hmax J ⟨hJA, hK.2.1.trans hKJ, hJ⟩)).symm

theorem rank_eq_card_of_isMaxIndepIn {S : Type u_1} [Fintype S] [DecidableEq S]
    (M : CombOpt.MatroidIntersection.Matroid S) {A B : Finset S}
    (hB : IsMaxIndepIn M.Indep A B) : CombOpt.MatroidIntersection.rank M.Indep A = B.card := by
  classical
  have hax := M.isMatroid.2.2
  unfold CombOpt.MatroidIntersection.rank
  refine le_antisymm (Finset.sup_le fun J hJ => ?_) (Finset.le_sup ?_)
  · rw [Finset.mem_filter] at hJ
    exact (hax _ _ _ hJ.2 hB).le
  · rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hB.1, hB⟩

theorem solution {S : Type u_1} [Fintype S] [DecidableEq S] (M : CombOpt.MatroidIntersection.Matroid S)
    (e : S) (C A : Finset S) (hC : EdmondsPartition.Main.IsCircuit M.Indep C) (heC : e ∈ C)
    (hCA : C ⊆ A) :
    CombOpt.MatroidIntersection.rank M.Indep (A.erase e) =
      CombOpt.MatroidIntersection.rank M.Indep A := by
  have hCe : M.Indep (C.erase e) := hC.2 _ (Finset.erase_ssubset heC)
  obtain ⟨B, hCB, hB⟩ := exists_isMaxIndepIn_superset M.Indep hCe (Finset.erase_subset_erase e hCA)
  have hBA : IsMaxIndepIn M.Indep A B := by
    refine ⟨hB.1.trans (Finset.erase_subset e A), hB.2.1, fun K hBK hKA hK => ?_⟩
    by_cases heK : e ∈ K
    · refine absurd (M.isMatroid.2.1 _ _ ?_ hK) hC.1
      intro x hx
      by_cases hxe : x = e
      · exact hxe ▸ heK
      · exact hBK (hCB (Finset.mem_erase.2 ⟨hxe, hx⟩))
    · refine hB.2.2 K hBK (fun x hx => Finset.mem_erase.2 ⟨?_, hKA hx⟩) hK
      rintro rfl
      exact heK hx
  rw [rank_eq_card_of_isMaxIndepIn M hB, rank_eq_card_of_isMaxIndepIn M hBA]

end
