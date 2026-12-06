-- Prove2me | Theorems.hex_2b.hex_cb.Thm_ssc_d1_array_unit
-- name    : ssc_d1_array_unit
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:12.765979+00:00
-- url     : https://prove2.me/theorems/2bcbe3e9-4154-5cbd-bfea-0bbb954ca0e4
-- title:
--   Executable inverse in the interpolation extension
-- statement:
--   In a monic degree-e extension of the residues modulo two to the p, the array routine searches exactly 2^e binary starts. Newton refinement returns a verified inverse of every unit, and never returns a false inverse.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, inversion of interpolation differences. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_5b.hex_6e.Def_SscRingInverse

theorem ssc_d1_array_unit {p d : ℕ} (hp : 0<p) (f : Polynomial (ZMod (2^p))) (mon : f.Monic) (degree : f.natDegree=d+1)
    (low x : Vector (ZMod (2^p)) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=f.coeff i.val) :
    let read := Ssc.D1.RingCode.evaluate (n:=d+1) (AdjoinRoot.of f) (AdjoinRoot.root f)
    let result := Ssc.D1.RingCode.inverse low x
    (Ssc.D1.RingCode.bitWords (d+1)).length=2^(d+1) ∧
    (result.isSome=true ↔ IsUnit (read x)) ∧ ∀ y, result=some y → read x*read y=1 := by sorry
