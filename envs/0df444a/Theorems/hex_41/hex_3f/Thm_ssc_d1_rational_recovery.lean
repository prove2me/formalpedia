-- Prove2me | Theorems.hex_41.hex_3f.Thm_ssc_d1_rational_recovery
-- name    : ssc_d1_rational_recovery
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:45.851062+00:00
-- url     : https://prove2.me/theorems/413ffdb6-9813-5879-b7d7-8bee0a75d0aa
-- title:
--   Executable Hermite recombination of finite residues
-- statement:
--   For arbitrary finite coefficient data, list convolution, geometric inversion and rational reduction return exactly the residue specified by local Hermite interpolation.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, finite Hermite recovery. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_f6.hex_e6.Def_SscRationalRecovery

theorem ssc_d1_rational_recovery {a : ℕ} (u M p : ℕ) (rep : Ssc.D1.Grid a → ℤ)
    (data : ∀ t : Ssc.D1.Grid a, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t)) :
    Ssc.D1.RationalJet.recover u M p rep data=Ssc.D1.recoverResidues u M p rep data := by sorry
