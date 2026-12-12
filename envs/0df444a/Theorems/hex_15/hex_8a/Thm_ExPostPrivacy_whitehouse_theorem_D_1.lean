-- Prove2me | Theorems.hex_15.hex_8a.Thm_ExPostPrivacy_whitehouse_theorem_D_1
-- name    : ExPostPrivacy.whitehouse_theorem_D_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:58:45.766617+00:00
-- url     : https://prove2.me/theorems/158a024b-313e-5c7b-8edf-3bc5c774998c
-- title:
--   Whitehouse Theorem D.1 — Laplace marginals of Poisson jumps
-- statement:
--   For any $0<\eta\le U$ the marked-process law is a probability measure. At every $t\in[\eta,U]$ its marginal is Laplace at scale $t$. Sampling any fixed nonincreasing grid in this interval gives the full independent-difference Laplace specification.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Theorem D.1 and closing observation of Appendix D, pp. 24–26

import Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_theorem_D_1 (η U : ℝ) (hη : 0 < η) (hU : η ≤ U) :
    IsProbabilityMeasure (jumpLaw η U) ∧
    (∀ t : ℝ≥0, η ≤ t → (t : ℝ) ≤ U →
      (jumpLaw η U).map (jumps η U t) = PrivLearn.Generic.laplace t) ∧
    ∀ (d : ℕ) (g : Schedule), (∀ n, η ≤ g.t n ∧ g.t n ≤ U) →
      LaplacePath g ((jumpProduct d η U).map
        (fun w n => jumpVector η U (g.t n).toNNReal w)) := by sorry

end ExPostPrivacy
