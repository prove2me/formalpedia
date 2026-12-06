-- Prove2me | Theorems.hex_0c.hex_49.Thm_ssc_d1_cauchy_product
-- name    : ssc_d1_cauchy_product
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:31.494679+00:00
-- url     : https://prove2.me/theorems/0c492bb9-edca-5b14-b58c-69212272d3d2
-- title:
--   Restoring the omitted Cauchy kernel factor
-- statement:
--   Multiplying any shifted Cauchy weight by its omitted linear factor gives the full product. At the current node the factor splits off the full grid step.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, modes for interactions between groups. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_30.hex_2c.Def_SscCrossing

theorem ssc_d1_cauchy_product {a : ℕ} (b t r : Ssc.D1.Grid a) :
    Ssc.D1.gridFactor t r * Ssc.D1.shiftedWeight b t r =
      Polynomial.C ((2:ℚ)^(a+1)) * Polynomial.X * Ssc.D1.shiftedWeight b t t := by sorry
