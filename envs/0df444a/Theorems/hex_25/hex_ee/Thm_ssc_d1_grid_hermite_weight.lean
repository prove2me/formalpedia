-- Prove2me | Theorems.hex_25.hex_ee.Thm_ssc_d1_grid_hermite_weight
-- name    : ssc_d1_grid_hermite_weight
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:47.719646+00:00
-- url     : https://prove2.me/theorems/25ee0496-2581-5e44-b643-41e1809295bb
-- title:
--   Two-adic loss of the actual tapered Hermite weight
-- statement:
--   For any complete integer system of grid representatives, the normalized Hermite multiplier at zero has two-adic norm at most 2^(6hD_t). The proof pairs residues q and t-q, counts the exact dyadic levels and sums the taper losses.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, valuation of the normalized Hermite weight. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_44.hex_b0.Def_SscDyadic

theorem ssc_d1_grid_hermite_weight {a : ℕ} (t : Ssc.D1.Grid a) (ht : t ≠ 0) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) (u h : ℕ) :
    padicNorm 2 (Ssc.D1.gridWeight rep u h t) ≤
      (2:ℚ)^(6*h*2^(a-Ssc.D1.gridLevel t)) := by sorry
