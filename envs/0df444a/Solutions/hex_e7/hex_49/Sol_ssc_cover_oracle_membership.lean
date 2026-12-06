-- Prove2me | solution 1 for ssc_cover_oracle_membership
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:27.237319+00:00
-- url     : https://prove2.me/submissions/ae86cdc2-9492-4af5-a471-59e817e807c3

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle
import Theorems.hex_3a.hex_0c.Thm_ssc_cover_counting_query
import Theorems.hex_d5.hex_00.Thm_ssc_cover_priority_iff
import Theorems.hex_f1.hex_7b.Thm_ssc_cover_first_difference


theorem solution {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) :
    Ssc.CoverOracle.member sets S=true ↔ Ssc.canonical sets S := by
  let X := Ssc.covered sets S
  let smaller := (List.range S.card).any (fun r=>decide (0 < Ssc.CoverOracle.count sets X (Ssc.CoverOracle.eligible sets X) r))
  let earlier := (List.finRange m).any (Ssc.CoverOracle.prefixTest sets X S)
  have hSmall : smaller=true ↔ ∃ T, Ssc.covered sets T=X ∧ T.card < S.card := by
    simp only [smaller,List.any_eq_true,List.mem_range,decide_eq_true_eq,ssc_cover_counting_query]
    constructor
    · rintro ⟨r,lt,T,inPool,size,covers⟩
      exact ⟨T,Finset.Subset.antisymm ((Ssc.CoverOracle.eligible_iff sets).1 inPool) covers,size ▸ lt⟩
    · rintro ⟨T,union,lt⟩
      exact ⟨T.card,lt,T,(Ssc.CoverOracle.eligible_iff sets).2 union.le,rfl,union.ge⟩
  have hFirst : earlier=true ↔ ∃ T, Ssc.covered sets T=X ∧ T.card=S.card ∧ ∃ i, Ssc.CoverOracle.earlierAt S T i := by
    simp only [earlier,List.any_eq_true,List.mem_finRange,true_and,ssc_cover_first_difference sets X S (by rfl)]
    constructor
    · rintro ⟨i,T,union,size,first⟩
      exact ⟨T,union,size,i,first⟩
    · rintro ⟨T,union,size,i,first⟩
      exact ⟨i,T,union,size,first⟩
  have bad : (smaller || earlier)=true ↔ ∃ T, Ssc.covered sets T=X ∧ T.sum Ssc.indexWeight < S.sum Ssc.indexWeight := by
    rw [Bool.or_eq_true,hSmall,hFirst]
    constructor
    · rintro (⟨T,union,lt⟩ | ⟨T,union,size,i,first⟩)
      · exact ⟨T,union,(ssc_cover_priority_iff S T).2 (.inl lt)⟩
      · exact ⟨T,union,(ssc_cover_priority_iff S T).2 (.inr ⟨size,i,first⟩)⟩
    · rintro ⟨T,union,lt⟩
      rcases (ssc_cover_priority_iff S T).1 lt with low | equal
      · exact Or.inl ⟨T,union,low⟩
      · exact Or.inr ⟨T,union,equal⟩
  change (!(smaller || earlier))=true ↔ _
  constructor
  · intro accepted T covered
    by_contra! cheaper
    have b := bad.2 ⟨T,covered,cheaper⟩
    simp [b] at accepted
  · intro opt
    by_cases b : (smaller || earlier)=true
    · obtain ⟨T,covered,cheap⟩ := bad.1 b
      exact (not_lt_of_ge (opt T covered) cheap).elim
    · simpa using b
