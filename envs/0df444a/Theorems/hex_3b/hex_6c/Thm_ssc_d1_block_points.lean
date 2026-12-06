-- Prove2me | Theorems.hex_3b.hex_6c.Thm_ssc_d1_block_points
-- name    : ssc_d1_block_points
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:01.202388+00:00
-- url     : https://prove2.me/theorems/3b6cb7af-ab38-539a-9789-1d5ca3add634
-- title:
--   Dense representations of scalars and of the binary sample points
-- statement:
--   Constant arrays and the arrays formed from binary power-basis words decode to the actual scalars and interpolation nodes of their finite two-variable ring.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, data representation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_15.hex_fe.Def_SscArrayTree

theorem ssc_d1_block_points (f : Polynomial ℤ) (d k p : ℕ) (low : Vector (ZMod (2^p)) (d+1)) :
    let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=k) f p
    (∀ x, read (Ssc.D1.RingCode.towerScalar low x)=algebraMap (ZMod (2^p)) _ x) ∧
    ∀ w : Fin (d+1) → Bool, read (Ssc.D1.RingCode.pointBlock low w)=Ssc.D1.samplePoint f (k+1) p w := by sorry
