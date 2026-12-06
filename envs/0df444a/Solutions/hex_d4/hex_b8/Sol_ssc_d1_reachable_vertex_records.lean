-- Prove2me | solution 1 for ssc_d1_reachable_vertex_records
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:11.372572+00:00
-- url     : https://prove2.me/submissions/631544da-2e31-433a-8c71-8f811ae81254

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
import Theorems.hex_9a.hex_ac.Thm_ssc_d1_reachable_record_provenance

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k s : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (j : Fin (d+1)), (low v).get j=(f.coeff j.val : ZMod (2^v)))
    (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (prec : ℕ)
    {depth G p} (call : Ssc.D1.FiniteCall mon d k s low root prec depth G p) :
    ∀ i : Fin G.left ⊕ Fin G.right, ∃ z : Ssc.D1.VertexRecord root.left root.right d k,
      z.write.length≤Ssc.D1.VertexRecord.bitBudget s root.edges prec d k (root.left+root.right) ∧
      ∀ args, z.value mon low root args=G.entryOf i args := by
  intro i
  obtain ⟨z,size,_,exact_⟩ := ssc_d1_reachable_record_provenance mon d k s degree low coeff root prec call i
  exact ⟨z,size,exact_⟩
