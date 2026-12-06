-- Prove2me | Theorems.hex_1e.hex_ed.Thm_ssc_d1_leaf_record_sum
-- name    : ssc_d1_leaf_record_sum
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:17.794333+00:00
-- url     : https://prove2.me/theorems/1eed3064-c1e9-56b7-bced-c6eadd443b15
-- title:
--   Identify the leaf sum with its contraction
-- statement:
--   The streamed block agrees coefficient by coefficient with the mathematical contraction on the input network.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_26.hex_83.Def_SscGraphRows

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.D1.LeafSumMachine

theorem ssc_d1_leaf_record_sum {d k} (I : Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (p : ℕ) (G : PortNetwork (integralTower (wordPolynomial w) (k+1))) (refs : Fin G.left ⊕ Fin G.right→VertexRecord I.left I.right d k)
    (exact_ : ∀ i bits,(refs i).value mon (fun v=>RingCode.bitVector (p:=v) w) (GraphRows.root k I entry w mon) bits=G.entryOf i bits) :
    prefixSum I entry w mon (p+1) (GraphRows.rows G refs) (2^G.edges)=leafBlock mon d k (p+1) (RingCode.bitVector w) G := by sorry
