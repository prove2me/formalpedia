-- Prove2me | solution 1 for CombOpt.MatroidIntersection.circuit_unique
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:21:10.480995+00:00
-- url     : https://prove2.me/submissions/334d775d-6e4c-4ea2-bd5a-56371249e024

import Mathlib
import Definitions.hex_2a.hex_12.Def_CombOpt_MatroidIntersection_Matroid
import Definitions.hex_f6.hex_c2.Def_EdmondsPartition_Main_Basic

/-!
Informal proof. (M0)–(M2) give Mathlib's finite augmentation axiom: if `I`, `J` are independent
with `|I| < |J|`, extend `I` and `J` to maximal independent subsets of `I ∪ J`. By (M2) these have
equal size, so the extension of `I` is strictly larger than `I`; any new element `e` lies in `J \ I`
and `I + e` is independent by (M1). So the family is the independence predicate of a Mathlib
matroid `N` on `univ` (`IndepMatroid.ofFinset`). Its circuits (minimal dependent sets) are exactly the
platform circuits, since for a finite `C` a proper subset of `C` is a finite set. Mathlib's
`IsCircuit.eq_fundCircuit_of_subset` says every circuit inside `insert e J`, `J` independent, equals
`N.fundCircuit e J`; hence `C₁ = C₂`.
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

theorem matroid_aug {S : Type u_1} [Fintype S] [DecidableEq S]
    (M : CombOpt.MatroidIntersection.Matroid S) ⦃I J : Finset S⦄ (hI : M.Indep I)
    (hJ : M.Indep J) (hlt : I.card < J.card) : ∃ e ∈ J, e ∉ I ∧ M.Indep (insert e I) := by
  obtain ⟨-, hsub, hax⟩ := M.isMatroid
  obtain ⟨B, hIB, hB⟩ := exists_isMaxIndepIn_superset M.Indep hI (Finset.subset_union_left (s₂ := J))
  obtain ⟨B', hJB', hB'⟩ := exists_isMaxIndepIn_superset M.Indep hJ (Finset.subset_union_right (s₁ := I))
  have hcard := hax _ _ _ hB hB'
  have hne : B ≠ I := by
    rintro rfl
    have := Finset.card_le_card hJB'
    omega
  obtain ⟨e, heB, heI⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hIB, hne.symm⟩)
  have heJ : e ∈ J := by
    rcases Finset.mem_union.1 (hB.1 heB) with h | h
    · exact absurd h heI
    · exact h
  exact ⟨e, heJ, heI, hsub _ _ (Finset.insert_subset heB hIB) hB.2.1⟩

/-- The platform matroid as a Mathlib matroid on `univ`. -/
noncomputable def toMathlib {S : Type u_1} [Fintype S] [DecidableEq S]
    (M : CombOpt.MatroidIntersection.Matroid S) : _root_.Matroid S :=
  (IndepMatroid.ofFinset Set.univ M.Indep M.isMatroid.1
    (fun _ _ hJ hIJ => M.isMatroid.2.1 _ _ hIJ hJ) (matroid_aug M)
    (fun _ _ => Set.subset_univ _)).matroid

theorem toMathlib_indep {S : Type u_1} [Fintype S] [DecidableEq S]
    (M : CombOpt.MatroidIntersection.Matroid S) (I : Finset S) :
    (toMathlib M).Indep (I : Set S) ↔ M.Indep I := by
  simp [toMathlib]

theorem toMathlib_isCircuit {S : Type u_1} [Fintype S] [DecidableEq S]
    (M : CombOpt.MatroidIntersection.Matroid S) {C : Finset S} (hC : IsCircuit M.Indep C) :
    (toMathlib M).IsCircuit (C : Set S) := by
  rw [_root_.Matroid.isCircuit_iff_forall_ssubset]
  refine ⟨⟨by rw [toMathlib_indep]; exact hC.1, Set.subset_univ _⟩, fun D hD => ?_⟩
  have hDfin : D.Finite := (C.finite_toSet).subset hD.subset
  have hD' : hDfin.toFinset ⊂ C := by
    rw [← Finset.coe_ssubset, Set.Finite.coe_toFinset]
    exact hD
  have := (toMathlib_indep M hDfin.toFinset).2 (hC.2 _ hD')
  rwa [Set.Finite.coe_toFinset] at this

theorem solution {S : Type u_1} [Fintype S] [DecidableEq S] (M : CombOpt.MatroidIntersection.Matroid S)
    (J : Finset S) (hJ : M.Indep J) (e : S) (C₁ C₂ : Finset S)
    (hC₁ : EdmondsPartition.Main.IsCircuit M.Indep C₁)
    (hC₂ : EdmondsPartition.Main.IsCircuit M.Indep C₂) (hC₁J : C₁ ⊆ insert e J)
    (hC₂J : C₂ ⊆ insert e J) :
    C₁ = C₂ := by
  have hJ' := (toMathlib_indep M J).2 hJ
  have h₁ := (toMathlib_isCircuit M hC₁).eq_fundCircuit_of_subset hJ'
    (by simpa using (Finset.coe_subset.2 hC₁J))
  have h₂ := (toMathlib_isCircuit M hC₂).eq_fundCircuit_of_subset hJ'
    (by simpa using (Finset.coe_subset.2 hC₂J))
  exact Finset.coe_injective (h₁.trans h₂.symm)

end
