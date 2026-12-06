-- Prove2me | solution 1 for ssc_set_cover_sparse_stream
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:32:23.525191+00:00
-- url     : https://prove2.me/submissions/066cee7f-199a-492a-a56f-9305da18a900

import Definitions.hex_d6.hex_be.Def_SscCoverStream
import Theorems.hex_c1.hex_ae.Thm_ssc_cover_stream_family
import Theorems.hex_b4.hex_08.Thm_ssc_container_fingerprint_stream
import Theorems.hex_92.hex_35.Thm_ssc_small_canonical
import Theorems.hex_91.hex_8d.Thm_ssc_index_weights

open Ssc

theorem solution {n m k ell d : ℕ} (sets : Fin m→Finset (Fin n))
    (arity : ∀j,(sets j).card≤k) (hd : 0<d) (bound : (Finset.range (k*ell+1)).sum (fun j=>n.choose j)<d^ell) :
    let xs := CoverStream.instances sets ell (min m (ell*d))
    xs.length<d^ell ∧ (∀C∈xs,C.card<2*ell*d) ∧
      ∀r,(∃S : Finset (Fin m),covered sets S=Finset.univ ∧ S.card≤r) ↔
        ∃C∈xs,∃T⊆C,covered sets T=Finset.univ ∧ T.card≤r := by
  classical
  intro xs
  let F := CoverStream.family sets
  obtain ⟨down,_,mem⟩ := ssc_cover_stream_family sets
  have small_ := ssc_small_canonical sets arity F (fun S h=>(mem S).1 h) (ell:=ell)
  obtain ⟨_,len,sizes,covered_⟩ := ssc_container_fingerprint_stream F down hd (small_.trans_lt bound)
  refine ⟨len,sizes,?_⟩
  intro r
  constructor
  · rintro ⟨S,union_,num⟩
    let all_ : Family m := Finset.univ.filter (fun T=>covered sets T=Finset.univ)
    have goal (T : Finset (Fin m)) : T∈all_ ↔ covered sets T=Finset.univ := by simp [all_]
    obtain ⟨T,ok,less⟩ := all_.exists_min_image (fun Y=>Y.sum indexWeight) ⟨S,(goal S).2 union_⟩
    have can : canonical sets T := fun Y h=>less _ ((goal Y).2 (h.trans ((goal T).1 ok)))
    obtain ⟨C,listed,sub⟩ := covered_ T ((mem T).2 can)
    have card : T.card≤S.card := le_of_not_gt (fun h=>(not_lt_of_ge (less S ((goal S).2 union_))) ((ssc_index_weights m).2 S T h))
    exact ⟨C,listed,T,sub,(goal T).1 ok,card.trans num⟩
  · rintro ⟨_,_,T,_,union_,card⟩; exact ⟨T,union_,card⟩
