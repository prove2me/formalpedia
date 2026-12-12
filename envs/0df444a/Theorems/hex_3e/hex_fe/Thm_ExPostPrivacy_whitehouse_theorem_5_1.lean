-- Prove2me | Theorems.hex_3e.hex_fe.Thm_ExPostPrivacy_whitehouse_theorem_5_1
-- name    : ExPostPrivacy.whitehouse_theorem_5_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:00:03.166989+00:00
-- url     : https://prove2.me/theorems/3efe6b2f-5fa6-5ad6-badf-64849bf9eeac
-- title:
--   Whitehouse Theorem 5.1 — Private testing of adaptive candidates
-- statement:
--   On each finite first-hit report, the loss of the tested prefix is at most the candidate prefix loss plus the final test price. This is stated multiplicatively with reverse density ratios, so singular outcomes are allowed.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Theorem 5.1 and Algorithm 1, pp. 9 and 22–23

import Definitions.hex_43.hex_01.Def_ExPostPrivacy_Reduced

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_theorem_5_1 {X Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (adj : X → X → Prop) (M : X → Measure (ℕ → Y)) (hm : ∀ x, IsProbabilityMeasure (M x))
    (G : Trials X Y) (hs : G.sensitive adj) (ν : Measure (ℕ → ℝ)) (hn : Fresh ν) :
    let L := G.release M ν
    (∀ x, L x Set.univ ≤ 1) ∧
    ∀ x x', adj x x' → ∀ᵐ y ∂(L x),
      ENNReal.ofReal (Real.exp (-G.price y.1 y.2)) *
        (prefixLaw M y.1 x').rnDeriv (prefixLaw M y.1 x) y.2 ≤
          (L x').rnDeriv (L x) y := by sorry

end ExPostPrivacy
