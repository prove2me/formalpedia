-- Prove2me | Theorems.hex_17.hex_bd.Thm_ExPostPrivacy_likelihood
-- name    : ExPostPrivacy.likelihood
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:01:14.055268+00:00
-- url     : https://prove2.me/theorems/17bd6a09-4ba1-5a26-8278-8049fbc6f304
-- title:
--   The full Brownian report has terminal likelihood
-- statement:
--   Under mean $a$, the log density ratio against $b$ is $\|a-b\|^2/(2t)+\langle a-b,y-a\rangle/t$ at the final time and value. The law under $a$ is absolutely continuous with respect to the other law.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Lemma 3.3 and Theorem 3.4, Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 4

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem likelihood {d : ℕ} (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ)
    (s : Stop d) (a b : Vec d) :
    s.law μ a ≪ s.law μ b ∧
    ∀ᵐ y ∂(s.law μ a), (s.law μ a).rnDeriv (s.law μ b) y =
      ENNReal.ofReal (Real.exp (driftLoss (g.t y.1) (a-b) (y.2 y.1 - a))) := by sorry

end ExPostPrivacy
