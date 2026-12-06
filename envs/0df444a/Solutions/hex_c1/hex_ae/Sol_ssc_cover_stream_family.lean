-- Prove2me | solution 1 for ssc_cover_stream_family
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:28.871695+00:00
-- url     : https://prove2.me/submissions/296ab937-80ab-48c0-8af4-3b542d44578d

import Definitions.hex_d6.hex_be.Def_SscCoverStream
import Theorems.hex_e7.hex_49.Thm_ssc_cover_oracle_membership
import Theorems.hex_04.hex_22.Thm_ssc_canonical_downward

open Ssc

theorem solution {n m : ℕ} (sets : Fin m→Finset (Fin n)) :
    Downward (CoverStream.family sets) ∧ (∅:Finset (Fin m))∈CoverStream.family sets ∧
    ∀S : Finset (Fin m),S∈CoverStream.family sets ↔ canonical sets S := by
  have mem (S : Finset (Fin m)) : S∈CoverStream.family sets ↔ canonical sets S := by
    simpa only [CoverStream.family,Finset.mem_filter,Finset.mem_univ,true_and] using ssc_cover_oracle_membership sets S
  refine ⟨fun S hs T sub=>(mem _).2 (ssc_canonical_downward sets ((mem S).1 hs) sub),(mem ∅).2 ?_,mem⟩
  intro T _
  simp
