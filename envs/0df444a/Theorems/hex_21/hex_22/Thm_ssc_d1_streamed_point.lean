-- Prove2me | Theorems.hex_21.hex_22.Thm_ssc_d1_streamed_point
-- name    : ssc_d1_streamed_point
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:02.958308+00:00
-- url     : https://prove2.me/theorems/2122f010-1ce7-5f6c-8d82-c9ca691ab41f
-- title:
--   A sample from recursive child blocks
-- statement:
--   The stream of child products yields the exact dense value of the point, including inactive shifts.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c4.hex_7e.Def_SscFiniteCalls
import Definitions.hex_4c.hex_58.Def_SscSampleInterpolation
import Definitions.hex_32.hex_33.Def_SscSampleStream
open Ssc Ssc.D1
open Classical

theorem ssc_d1_streamed_point {f : Polynomial ℤ} (mon : f.Monic) {d k : ℕ} (dim : f.natDegree=d+1)
    (sound : TowerFunction.Sound) (w : Fin (d+1)→Bool)
    (coef : ∀v (i : Fin (d+1)),(RingCode.bitVector (p:=v) w).get i=(f.coeff i.val:ZMod (2^v)))
    (G : PortNetwork (integralTower f (k+1))) (P : CallPlacement G) (p : ℕ) (hp : 0<p)
    (child : ∀H : PortNetwork (integralTower f (k+1)),H.edges<G.edges→(v : ℕ)→SampleBlock d k v) (t : Grid P.a) (z : Fin (d+1)→Bool) :
    let v := nodePrecision P.u G.edges p t
    let low := fun v=>RingCode.bitVector (p:=v) w
    let enc := (TapeCodec.block d k v).write
    (if h : activeShift P.u t then
      let L := P.layout t h
      SampleStream.value (List.ofFn w) v (k+1) (GlobalModeTape.labels (p':=v) L).size (fun xs g=>
        let β := readModeWord v (GlobalModeTape.order L) xs
        enc (child (P.blockChild mon low p t h z g β) (P.shrink L.coord g) v))
    else SampleStream.zero (List.ofFn w) v (k+1))=enc (P.blockSample mon low p child t z) := by sorry
