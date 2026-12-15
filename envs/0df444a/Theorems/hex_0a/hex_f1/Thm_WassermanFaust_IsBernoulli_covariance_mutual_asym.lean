-- Prove2me | Theorems.hex_0a.hex_f1.Thm_WassermanFaust_IsBernoulli_covariance_mutual_asym
-- name    : WassermanFaust.IsBernoulli.covariance_mutual_asym
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:19.579623+00:00
-- url     : https://prove2.me/theorems/0af1f939-f1c1-5e8b-bf11-0b9c5e82188b
-- title:
--   Cov(M, A) = -C(g,2) p² · 2p(1-p)
-- statement:
--   `Cov(M, A) = -C(g,2) p² · 2p(1-p)`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L301-L305

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.covariance_mutual_asym (hX : IsBernoulli μ X p) :
    cov[H 2 (subgraphClass 2 X) dyadMutual, H 2 (subgraphClass 2 X) dyadAsym; μ] =
      -(g.choose 2 * (p ^ 2 * (2 * p * (1 - p)))) := by sorry
