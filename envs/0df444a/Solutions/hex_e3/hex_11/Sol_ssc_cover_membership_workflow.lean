-- Prove2me | solution 1 for ssc_cover_membership_workflow
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:40.944122+00:00
-- url     : https://prove2.me/submissions/7d0044aa-3861-4a5a-9e7a-77d72fd09ef3

import Definitions.hex_39.hex_db.Def_SscCanonicalRun
import Theorems.hex_33.hex_77.Thm_ssc_query_inclusion_exclusion
import Theorems.hex_3a.hex_0c.Thm_ssc_cover_counting_query

open Ssc Ssc.D1 Ssc.TapeTask Ssc.CanonicalTask Ssc.CoverQueryTask

theorem solution (alu : BinaryMagnitude.Sound) :
    ∃d,∀ {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (B : ℕ),
      2≤B → n≤B → m≤B →
      Executes (test alu) d B (2^(covered sets S).card) (threeWords (context sets) (SetMask.write S) [])
        (threeWords (context sets) [CoverOracle.member sets S] []) := by
  obtain ⟨d,correct⟩ := membership alu
  refine ⟨d,?_⟩
  intro n m sets S B big hn hm
  apply correct sets S B big hn hm (fun W J r=>ssc_query_inclusion_exclusion sets W J r)
  intro W J r
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,ssc_cover_counting_query,solutions,Finset.card_pos,Finset.Nonempty,
    Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨T,⟨sub,card⟩,cover⟩; exact ⟨T,sub,card,cover⟩
  · rintro ⟨T,sub,card,cover⟩; exact ⟨T,⟨sub,card⟩,cover⟩
