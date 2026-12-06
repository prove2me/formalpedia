-- Prove2me | Theorems.hex_31.hex_03.Thm_ssc_d1_grid_coefficients
-- name    : ssc_d1_grid_coefficients
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:29.79836+00:00
-- url     : https://prove2.me/theorems/31031bc8-bfef-5beb-9e4c-d700ec20955a
-- title:
--   Exact signed coefficient computation for a packed grid weight
-- statement:
--   The integer list multiplication followed by rational normalization computes exactly the shifted Cauchy polynomial, with the original normalization, omitted position and grid ordering.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, computing the shifted Cauchy weights. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_f8.hex_82.Def_SscGridEvaluation

theorem ssc_d1_grid_coefficients {a : ℕ} (center shift r : Ssc.D1.Grid a) :
    Ssc.D1.RingCode.readPolynomial id (Ssc.D1.gridCoefficients center shift r)=
      Ssc.D1.shiftedWeight center (center+shift) r := by sorry
