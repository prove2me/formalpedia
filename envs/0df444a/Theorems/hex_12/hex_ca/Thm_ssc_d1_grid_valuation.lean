-- Prove2me | Theorems.hex_12.hex_ca.Thm_ssc_d1_grid_valuation
-- name    : ssc_d1_grid_valuation
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:51.895861+00:00
-- url     : https://prove2.me/theorems/12ca6270-7226-5196-9f7c-1233d5f09731
-- title:
--   Two-adic order is independent of the grid representative
-- statement:
--   Every integer representing a nonzero residue modulo 2^(a+1) has the same two-adic order, at most a.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, dyadic valuation levels. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_44.hex_b0.Def_SscDyadic

theorem ssc_d1_grid_valuation {a : ℕ} (z : Ssc.D1.Grid a) (hz : z ≠ 0) (x : ℤ)
    (lift : (x : Ssc.D1.Grid a) = z) :
    padicValInt 2 x = Ssc.D1.gridLevel z ∧ Ssc.D1.gridLevel z ≤ a := by sorry
