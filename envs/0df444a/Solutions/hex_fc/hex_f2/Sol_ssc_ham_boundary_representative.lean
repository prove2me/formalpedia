-- Prove2me | solution 1 for ssc_ham_boundary_representative
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.865971+00:00
-- url     : https://prove2.me/submissions/0580ef8b-40ff-4c97-867c-4af6cd580115

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries

open Ssc Ssc.HamCuts

theorem solution {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G S : Finset (Fin m))
    (R : EdgeRelation (Fin n)) (valid : Valid src dst G S)
    (connected : Connected root (joined (arcRelation src dst S) R)) :
    ∃ T : Finset (Fin m), BoundaryMinimum src dst root G T ∧ T.image src=S.image src ∧
      T.image dst=S.image dst ∧ Connected root (joined (arcRelation src dst T) R) ∧
      T.sum indexWeight ≤ S.sum indexWeight := by
  classical
  let A := Finset.univ.filter fun T : Finset (Fin m) =>
    Valid src dst G T ∧ T.image src=S.image src ∧ T.image dst=S.image dst ∧
      Connected root (joined (arcRelation src dst T) R)
  have memA {T} : T∈A ↔ _ := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hs : S∈A := memA.mpr ⟨valid,rfl,rfl,connected⟩
  obtain ⟨T,ht,best⟩ := A.exists_min_image (fun B=>B.sum indexWeight) ⟨S,hs⟩
  obtain ⟨tv,ts,td,tc⟩ := memA.mp ht
  refine ⟨T,⟨tv,R,tc,?_⟩,ts,td,tc,best S hs⟩
  intro W wv ws wd wc
  exact best W (memA.mpr ⟨wv,ws.trans ts,wd.trans td,wc⟩)
