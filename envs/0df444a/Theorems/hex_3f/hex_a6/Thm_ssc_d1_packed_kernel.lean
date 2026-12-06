-- Prove2me | Theorems.hex_3f.hex_a6.Thm_ssc_d1_packed_kernel
-- name    : ssc_d1_packed_kernel
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:43.811855+00:00
-- url     : https://prove2.me/theorems/3fa69e9c-9cfb-577a-bef9-a9ede998caea
-- title:
--   Build the actual Cauchy slot matrix from packed wires
-- statement:
--   Any injective placement of real edges into indexed packets and slots produces the correct centered displacement. The distinguished center entry occurs precisely on the diagonal, including parallel input edges.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.3, centered port matrix. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_1a.hex_ff.Def_SscPackedKernel

theorem ssc_d1_packed_kernel {n a : ℕ} {K : Type} [DecidableEq K] (place : Fin n → K × Fin (2^a)) (injective : Function.Injective place) :
    (Ssc.D1.packetCenter a).val=2^a ∧
    (∀ x y : Fin (2^a), ((Ssc.D1.displacementIndex x y).val:ℤ)=(2:ℤ)^a+y.val-x.val) ∧
    ∀ i j, Ssc.D1.packedPort place i j=some (Ssc.D1.packetCenter a) ↔ i=j := by sorry
