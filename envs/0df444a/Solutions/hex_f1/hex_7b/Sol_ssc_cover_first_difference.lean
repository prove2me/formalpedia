-- Prove2me | solution 1 for ssc_cover_first_difference
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:02.523263+00:00
-- url     : https://prove2.me/submissions/1496095a-e6ab-4908-9f62-1d043804c5ca

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle
import Theorems.hex_3a.hex_0c.Thm_ssc_cover_counting_query


theorem solution {n m : ℕ} (sets : Fin m→Finset (Fin n)) (X : Finset (Fin n))
    (S : Finset (Fin m)) (within : Ssc.covered sets S⊆X) (i : Fin m) :
    Ssc.CoverOracle.prefixTest sets X S i=true ↔ ∃ T, Ssc.covered sets T=X ∧ T.card=S.card ∧ Ssc.CoverOracle.earlierAt S T i := by
  let P := Ssc.CoverOracle.fixedPrefix S i
  let J := (Ssc.CoverOracle.eligible sets X).filter (fun j=>i < j)
  have through (j : Fin m) : j∈P ↔ j=i ∨ j∈S ∧ j < i := by simp [P,Ssc.CoverOracle.fixedPrefix]
  have suffix (j : Fin m) : j∈J ↔ sets j⊆X ∧ i < j := by simp [J,Ssc.CoverOracle.eligible]
  have poolS := (Ssc.CoverOracle.eligible_iff sets).2 within
  have atMost (j) (hj : j∈P) : j ≤ i := (through j).mp hj |>.elim (fun e=>e.le) (fun h=>h.2.le)
  change (decide (i∉S ∧ sets i⊆X ∧ P.card ≤ S.card) && decide (0 < Ssc.CoverOracle.count sets (X\Ssc.covered sets P) J (S.card-P.card)))=true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,ssc_cover_counting_query]
  constructor
  · rintro ⟨⟨off,eligible,hcard⟩,A,fromJ,len,rest⟩
    have ord (j) (hj : j∈A) : i < j := ((suffix j).mp (fromJ hj)).2
    have disjoint : Disjoint P A := Finset.disjoint_left.mpr (fun {j} hp ha=>not_lt_of_ge (atMost j hp) (ord j ha))
    have safeP : Ssc.covered sets P⊆X := (Ssc.CoverOracle.eligible_iff sets).1 (by
      intro j hj
      rcases (through j).mp hj with rfl | ⟨old,_⟩
      · simpa [Ssc.CoverOracle.eligible] using eligible
      · exact poolS old)
    have safeA : Ssc.covered sets A⊆X := (Ssc.CoverOracle.eligible_iff sets).1 (fun j hj => (Finset.mem_filter.mp (fromJ hj)).1)
    refine ⟨P∪A,?_,?_,Finset.mem_union_left _ ((through i).2 (Or.inl rfl)),off,?_⟩
    · rw [Ssc.CoverOracle.covered_union]
      apply Finset.Subset.antisymm (Finset.union_subset safeP safeA)
      intro u hu
      by_cases used : u∈Ssc.covered sets P
      · exact Finset.mem_union_left _ used
      · exact Finset.mem_union_right _ (rest (Finset.mem_sdiff.mpr ⟨hu,used⟩))
    · rw [Finset.card_union_of_disjoint disjoint,len]
      omega
    · intro j hj
      simp only [Finset.mem_union,through]
      have diff : j≠i := ne_of_lt hj
      have absent : j∉A := fun ha=>lt_asymm hj (ord j ha)
      simp [diff,hj,absent]
  · rintro ⟨T,union,size,yes,off,previous⟩
    have poolT : T⊆Ssc.CoverOracle.eligible sets X := (Ssc.CoverOracle.eligible_iff sets).2 union.le
    have active : sets i⊆X := (Finset.mem_filter.mp (poolT yes)).2
    have contained : P⊆T := by
      intro j hj
      rcases (through j).mp hj with eq | ⟨ins,lt⟩
      · exact eq.symm ▸ yes
      · exact (previous j lt).2 ins
    refine ⟨⟨off,active,(Finset.card_le_card contained).trans_eq size⟩,T\P,?_,?_,?_⟩
    · intro j hj
      obtain ⟨jt,jp⟩ := Finset.mem_sdiff.mp hj
      apply Finset.mem_filter.mpr
      refine ⟨poolT jt,?_⟩
      by_contra! le
      rcases lt_or_eq_of_le le with lt | eq
      · exact jp ((through j).2 (.inr ⟨(previous j lt).1 jt,lt⟩))
      · exact jp ((through j).2 (.inl eq))
    · rw [Finset.card_sdiff_of_subset contained,size]
    · have joint : P∪(T\P)=T := Finset.union_sdiff_of_subset contained
      have union' : Ssc.covered sets P ∪ Ssc.covered sets (T\P)=X := by
        rw [←Ssc.CoverOracle.covered_union,joint,union]
      intro v hv
      obtain ⟨hx,notP⟩ := Finset.mem_sdiff.mp hv
      rw [←union'] at hx
      exact (Finset.mem_union.mp hx).resolve_left notP
