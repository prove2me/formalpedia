-- Prove2me | Theorems.hex_38.hex_5c.Thm_ssc_d1_block_output
-- name    : ssc_d1_block_output
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:22.014653+00:00
-- url     : https://prove2.me/theorems/385c63dd-c315-54c2-9389-7b24f9daa5dc
-- title:
--   Original D.1 output bits from the dense recursive computation
-- statement:
--   The constant inner coordinate of each outer row returned by the array recursion yields the complete input contraction bit string, in its original order.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, complete recursive output. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_a1.hex_40.Def_SscBlockOutput

theorem ssc_d1_block_output (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) {f : Polynomial ℤ}
    (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2)))) (d k : ℕ)
    (degree : f.natDegree=d+1) (len : I.ell=k+1) (pos : 0<I.prec)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (i : Fin (d+1)), (low v).get i=(f.coeff i.val : ZMod (2^v))) :
    Ssc.D1.blockOutput I entry mon d k len low=Ssc.D1.record I (Ssc.D1.value I entry) := by sorry
