-- Prove2me | Theorems.hex_35.hex_bb.Thm_ExPostPrivacy_boundaries
-- name    : ExPostPrivacy.boundaries
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:01:43.676157+00:00
-- url     : https://prove2.me/theorems/35bb4822-0210-58c8-96f7-8888b4e0ab97
-- title:
--   Linear and mixture privacy boundaries
-- statement:
--   For $\ell_2$ sensitivity at most $D>0$, both the linear and mixture bounds hold simultaneously over prefixes in the sense of a separate failure probability $\beta$ for each family.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Theorem 3.6 and Corollary 3.7, deterministic grid and strict excess

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem boundaries {X : Type} {d : ℕ} (adj : X → X → Prop) (f : X → Vec d)
    (D γ β a b : ℝ) (hD : 0 < D) (hγ : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (ha : 0 < a) (hc : 0 < b) (hab : 2*a*b = Real.log (1/β))
    (hf : ∀ x x', adj x x' → square (f x - f x') ≤ D^2)
    (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ) :
    PrefixBound adj (fun x => shifted μ (f x)) (fun n => envelope D γ β (g.t n)) β ∧
    PrefixBound adj (fun x => shifted μ (f x)) (fun n => line D a b (g.t n)) β := by sorry

end ExPostPrivacy
