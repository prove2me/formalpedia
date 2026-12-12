-- Prove2me | Theorems.hex_19.hex_27.Thm_ExPostPrivacy_lemma_4_1
-- name    : ExPostPrivacy.lemma_4_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:01:24.101996+00:00
-- url     : https://prove2.me/theorems/19271760-1082-5781-9a2c-dcdbacd9a214
-- title:
--   Lemma 4.1 — The terminal Brownian pair preserves privacy loss
-- statement:
--   For any two means, the full stopped Brownian laws are absolutely continuous in the specified order, as are their terminal projections. Their log likelihood ratios agree almost surely under the first law.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 4.1, p. 10

import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem lemma_4_1 {d : ℕ} (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ)
    (s : Stop d) (a b : Vec d) :
    Reduces (s.law μ a) (s.law μ b) := by sorry

end ExPostPrivacy
