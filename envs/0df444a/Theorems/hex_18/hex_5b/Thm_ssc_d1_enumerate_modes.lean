-- Prove2me | Theorems.hex_18.hex_5b.Thm_ssc_d1_enumerate_modes
-- name    : ssc_d1_enumerate_modes
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:26.049326+00:00
-- url     : https://prove2.me/theorems/185bd3b5-e334-594e-b3a1-6140a8e43cde
-- title:
--   Exact enumeration of every feasible mode tuple
-- statement:
--   Choosing successive exponents up to the remaining budget lists each feasible tuple exactly once for arbitrary positive mode weights.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.5, low-weight mode enumeration. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_d6.hex_39.Def_SscModeEnumeration

theorem ssc_d1_enumerate_modes (tiers : List ℕ) (budget : ℕ) :
    (∀ xs, xs ∈ Ssc.D1.exponentLists tiers budget ↔
      xs.length = tiers.length ∧ Ssc.D1.exponentCost tiers xs ≤ budget) ∧
    (Ssc.D1.exponentLists tiers budget).Nodup := by sorry
