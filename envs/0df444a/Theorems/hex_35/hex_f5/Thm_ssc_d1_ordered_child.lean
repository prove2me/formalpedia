-- Prove2me | Theorems.hex_35.hex_f5.Thm_ssc_d1_ordered_child
-- name    : ssc_d1_ordered_child
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:53.008596+00:00
-- url     : https://prove2.me/theorems/35f5107b-de57-5a65-8c3a-41e3e99d978c
-- title:
--   Correctness of explicitly numbered child networks
-- statement:
--   Using ascending retained vertex indices and an explicit packet-key numbering preserves the contraction, edge, vertex and degree guarantees.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_bf.hex_07.Def_SscOrderedChild

open Ssc.D1

theorem ssc_d1_ordered_child {K A R : Type} [Fintype K] [DecidableEq K] [CommRing A] [CommRing R] {a r p}
    (G : PortNetwork A) (L : TileLayout K G.edges a r) (keys : NetworkOrder.Numbered K) (inj : Function.Injective L.place)
    (reduce : A→+* R) (freeze : R→A) (rt : Function.RightInverse freeze reduce)
    (W : Fin G.edges→Fin G.edges→R) (Q : Fin G.edges→L.Addresses→ℕ→R)
    (lv : Fin G.left→Fin r) (rv : Fin G.right→Fin r) (lr : ∀v,∀e∈G.leftPort v,L.rowSide e=lv v)
    (rr : ∀v,∀e∈G.rightPort v,L.colSide e=rv v) (g : Fin r) (β : ModeCode (L.counts p) p) (Δ : ℕ)
    (valid : G.Valid Δ) (packetDegree : 2*2^a≤Δ) :
    let H := TileLayout.orderedChild G L keys freeze W Q lv rv lr rr g β
    H.Valid Δ ∧ H.edges=L.edgeCount g ∧ H.left+H.right≤G.left+G.right+Fintype.card K ∧
      reduce H.value=L.childContraction W Q lv rv G.leftPort G.rightPort lr rr
        (reduceEntry reduce G.leftEntry) (reduceEntry reduce G.rightEntry) g β := by sorry
