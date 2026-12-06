-- Prove2me | solution 1 for ssc_d1_local_vertices
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:53.303786+00:00
-- url     : https://prove2.me/submissions/ff58e231-bb1c-415a-8e97-4a3aa501bfd9

import Definitions.hex_c6.hex_f2.Def_SscGroupAssignments


theorem solution {R : Type} [CommMonoid R] {n r V : ℕ} (side : Fin n → Fin r) (label : Fin V → Fin r)
    (ports : Fin V → List (Fin n)) (entry : Fin V → List Bool → R)
    (inGroup : ∀ v, ∀ e∈ports v, side e=label v) (x : Fin n → Bool) :
    Ssc.D1.vertexProduct ports entry x =
      ∏ g, Ssc.D1.localVertexProduct side label ports entry g (Ssc.D1.readGroups side x g) := by
  classical
  have reads (e : Fin n) (g : Fin r) (h : side e=g) :
      Ssc.D1.localBits side g (Ssc.D1.readGroups side x g) e=x e := by
    rw [Ssc.D1.localBits,dif_pos h]
    change x ((Ssc.D1.portNumber side g ((Ssc.D1.portNumber side g).symm ⟨e,h⟩)).val)=x e
    rw [Equiv.apply_symm_apply]
  unfold Ssc.D1.vertexProduct
  rw [←Finset.prod_fiberwise (Finset.univ : Finset (Fin V)) label]
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro v hv
  congr 1
  apply List.map_congr_left
  intro e he
  exact (reads e g ((inGroup v e he).trans (Finset.mem_filter.mp hv).2)).symm
