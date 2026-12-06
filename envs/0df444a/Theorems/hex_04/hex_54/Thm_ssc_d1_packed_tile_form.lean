-- Prove2me | Theorems.hex_04.hex_54.Thm_ssc_d1_packed_tile_form
-- name    : ssc_d1_packed_tile_form
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:51.24818+00:00
-- url     : https://prove2.me/theorems/04540c3a-fb12-5a5a-ae60-98f04579a9a9
-- title:
--   The finite matrix for packed wires has the weighted tile forms
-- statement:
--   From an actual injective packed placement, any collection of real columns in one crossing tile contributes precisely its weighted source forms to the finite matrix used for reconstruction. The tile coordinate is computed by integer division.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.5, crossing modes. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_1a.hex_ff.Def_SscPackedKernel
import Definitions.hex_86.hex_3d.Def_SscSampleValue

theorem ssc_d1_packed_tile_form {R K : Type} [CommRing R] [DecidableEq K] (hom : Ssc.D1.dyadicIntegers →+* R)
    {a n m : ℕ} (place : Fin n → K × Fin (2^a)) (injective : Function.Injective place)
    (shift : Ssc.D1.Grid a) (active : shift≠0) (p : ℕ) (z : R) (precision : (2:R)^(p+1)=0)
    (row : Fin n) (col : Fin m → Fin n) (onePacket : ∀ c, (place row).1=(place (col c)).1)
    (y₀ : ℕ) (tile : ∀ c, (place (col c)).2.val % 2^(Ssc.D1.gridLevel shift+1)=y₀)
    (crossing : (place row).2.val.testBit (Ssc.D1.gridLevel shift)=y₀.testBit (Ssc.D1.gridLevel shift)) :
    ∃ quotient : ℕ → R, ∀ X : Fin m → R,
      ∑ c, (Ssc.D1.integralPortShift (Ssc.D1.packetCenter a) shift
        (Ssc.D1.packedPort place row (col c))).eval₂ hom z*X c =
      (Finset.range p).sum (fun b => quotient b*(2^(b+1) *
        ∑ c, (((place (col c)).2.val / 2^(Ssc.D1.gridLevel shift+1) : ℕ):R)^b*X c)) := by sorry
