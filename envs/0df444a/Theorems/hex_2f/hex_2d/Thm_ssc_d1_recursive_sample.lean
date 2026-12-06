-- Prove2me | Theorems.hex_2f.hex_2d.Thm_ssc_d1_recursive_sample
-- name    : ssc_d1_recursive_sample
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:39.604132+00:00
-- url     : https://prove2.me/theorems/2f2d6a06-346b-55d4-bbf0-4c060f5deb2a
-- title:
--   Recursive child evaluations give every active interpolation sample
-- statement:
--   At an active grid node the sample computed from smaller lifted networks equals the deformed parent value when those smaller answers are correct. The table is selected using the port matrix alone.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, correctness at an active grid node. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b1.hex_0d.Def_SscRecursion

theorem ssc_d1_recursive_sample {f : Polynomial ℤ} (mon : f.Monic) (degree : 0<f.natDegree) (ell p : ℕ) (hp : 0<p)
    (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell)) (P : Ssc.D1.CallPlacement G)
    (child : ∀ H : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell), H.edges<G.edges → (v : ℕ) → Ssc.D1.modularTower f ell v)
    (correct : ∀ H smaller v, child H smaller v=Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell H.value)
    (t : Ssc.D1.Grid P.a) (act : Ssc.D1.activeShift P.u t) (z : Ssc.D1.modularTower f ell (Ssc.D1.nodePrecision P.u G.edges p t)) :
    P.sample mon p child t z =
      Ssc.D1.sampleValue P.u p ell f (Ssc.D1.packetCenter P.a) (Ssc.D1.packedPort P.place)
        (Ssc.D1.vertexProduct G.leftPort G.leftEntry) (Ssc.D1.vertexProduct G.rightPort G.rightEntry) t z := by sorry
