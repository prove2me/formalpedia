-- Prove2me | Theorems.hex_29.hex_cc.Thm_ssc_d1_tower_interpolation
-- name    : ssc_d1_tower_interpolation
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:37.958129+00:00
-- url     : https://prove2.me/theorems/29cca949-d711-5a81-a21b-cf280e173a9c
-- title:
--   Ordinary interpolation on all D.1 binary nodes
-- statement:
--   The fully executable dense-array routine reconstructs all coefficients of a polynomial of degree below 2^e from its values at the binary points in the actual two-variable coefficient ring.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, interpolation at the sampled ring points. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_35.hex_b4.Def_SscArrayInterpolation

theorem ssc_d1_tower_interpolation {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (d t p : ℕ) (degree : f.natDegree=d+1)
    (low : Vector (ZMod (2^(p+1))) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=(f.coeff i.val : ZMod (2^(p+1))))
    (values : (Fin (d+1) → Bool) → Vector (Vector (ZMod (2^(p+1))) (d+1)) (t+1))
    (F : Polynomial (Ssc.D1.modularTower f (t+1) (p+1))) (enough : F.natDegree < 2^(d+1))
    (correct : ∀ w, Ssc.D1.RingCode.decodeTower f (p+1) (values w)=F.eval (Ssc.D1.samplePoint f (t+1) (p+1) w)) :
    Ssc.D1.RingCode.readPolynomial (Ssc.D1.RingCode.decodeTower f (p+1))
      (Ssc.D1.RingCode.towerInterpolant low values)=F := by sorry
