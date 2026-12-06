-- Prove2me | Theorems.hex_01.hex_a2.Thm_ssc_d1_block_sample
-- name    : ssc_d1_block_sample
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:01.874267+00:00
-- url     : https://prove2.me/theorems/01a28cb1-422c-56b4-9631-7686e2a2d78c
-- title:
--   Recursive contraction using the computed packet tables
-- statement:
--   For every active shift and binary sample point, the explicit matrix and row coefficient arrays generate child networks whose dense-array weighted sum equals the deformation of the parent graph.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, dense recursive sample. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_15.hex_fe.Def_SscArrayTree

theorem ssc_d1_block_sample {f : Polynomial ℤ} (mon : f.Monic) (d k : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (i : Fin (d+1)), (low v).get i=(f.coeff i.val : ZMod (2^v)))
    (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (P : Ssc.D1.CallPlacement G) (p : ℕ) (hp : 0<p)
    (child : ∀ H : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)), H.edges<G.edges → (v : ℕ) → Ssc.D1.SampleBlock d k v)
    (correct : ∀ H smaller v, 0<v → Ssc.D1.RingCode.decodeTower f v (child H smaller v)=
      Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f (k+1) H.value)
    (s : Ssc.D1.Grid P.a) (act : Ssc.D1.activeShift P.u s) (w : Fin (d+1) → Bool) :
    let v := Ssc.D1.nodePrecision P.u G.edges p s
    Ssc.D1.RingCode.decodeTower f v (P.blockSample mon low p child s w)=
      Ssc.D1.sampleValue P.u p (k+1) f (Ssc.D1.packetCenter P.a) (Ssc.D1.packedPort P.place)
        (Ssc.D1.vertexProduct G.leftPort G.leftEntry) (Ssc.D1.vertexProduct G.rightPort G.rightEntry) s
        (Ssc.D1.samplePoint f (k+1) v w) := by sorry
