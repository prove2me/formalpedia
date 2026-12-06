-- Prove2me | solution 1 for ssc_d1_port_owner
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:30.287841+00:00
-- url     : https://prove2.me/submissions/52e7f092-6734-4a68-acb1-3a7c1435d220

import Definitions.hex_19.hex_9a.Def_SscIncidences


theorem solution {V M : ℕ} (port : Fin V → List (Fin M))
    (complete : ((List.finRange V).flatMap port).Perm (List.finRange M)) :
    (∀ v e, Ssc.D1.portOwner port complete e=v ↔ e∈port v) ∧
    ∀ v, (Finset.univ.filter (fun i => Ssc.D1.portOwner port complete i=v)).card=(port v).length := by
  classical
  let tagged := Ssc.D1.taggedPorts port
  let edges := tagged.map Prod.snd
  have p : edges.Perm (List.finRange M) := by
    change ((Ssc.D1.taggedPorts port).map Prod.snd).Perm _
    rwa [Ssc.D1.tagEdges]
  have nd : edges.Nodup := p.nodup_iff.mpr (List.nodup_finRange M)
  have tag (v : Fin V) (e : Fin M) : (v,e)∈tagged ↔ e∈port v := by simp [tagged,Ssc.D1.taggedPorts]
  have own (v : Fin V) (e : Fin M) : Ssc.D1.portOwner port complete e=v ↔ e∈port v := by
    have bound := List.idxOf_lt_length_iff.mpr (p.mem_iff.mpr (List.mem_finRange e))
    have bound' : edges.idxOf e<tagged.length := by simpa [edges] using bound
    let z := tagged[edges.idxOf e]'bound'
    have value : z.2=e := by
      have h := List.getElem_idxOf bound
      simpa only [z,edges,List.getElem_map] using h
    have mem : z∈tagged := List.getElem_mem ..
    change z.1=v ↔ _
    constructor
    · rintro rfl
      exact (tag _ _).mp (show (z.1,e)∈tagged by rwa [←value])
    · intro belongs
      have eq := List.inj_on_of_nodup_map nd mem ((tag v e).mpr belongs) value
      exact congrArg Prod.fst eq
  refine ⟨own,?_⟩
  intro v
  have vn := (List.pairwise_flatMap.mp (complete.nodup_iff.mpr (List.nodup_finRange M))).1 v (List.mem_finRange v)
  have same : Finset.univ.filter (fun i => Ssc.D1.portOwner port complete i=v)=(port v).toFinset := by
    ext i
    simp [own]
  rw [same,List.toFinset_card_of_nodup vn]
