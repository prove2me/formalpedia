-- Prove2me | Theorems.hex_22.hex_18.Thm_ssc_d1_reachable_frame
-- name    : ssc_d1_reachable_frame
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:13.940734+00:00
-- url     : https://prove2.me/theorems/2218d29c-ed57-5ad3-b1f2-fad7fcaaddc7
-- title:
--   Exact serialization of a reachable recursive graph
-- statement:
--   Each graph reached by the concrete contraction has records that preserve its vertex entries at every argument and fit the common polynomial bound on a complete frame.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, reachable graph-frame storage. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords

theorem ssc_d1_reachable_frame {f : Polynomial ℤ} (mon : f.Monic) (d k s C : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (j : Fin (d+1)), (low v).get j=(f.coeff j.val : ZMod (2^v)))
    (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (prec : ℕ)
    (valid : root.Valid (Ssc.D1.degreeLimit s)) (edges : root.edges≤C*s) (positive : 0<prec)
    {depth G p} (call : Ssc.D1.FiniteCall mon d k s low root prec depth G p) :
    ∃ refs : Fin G.left ⊕ Fin G.right → Ssc.D1.VertexRecord root.left root.right d k,
      (∀ i args, (refs i).value mon low root args=G.entryOf i args) ∧
      (G.frameBits refs).length≤Ssc.D1.VertexRecord.frameBudget s C root.edges prec d k (root.left+root.right) := by sorry
