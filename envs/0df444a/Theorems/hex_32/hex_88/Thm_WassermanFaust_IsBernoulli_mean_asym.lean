-- Prove2me | Theorems.hex_32.hex_88.Thm_WassermanFaust_IsBernoulli_mean_asym
-- name    : WassermanFaust.IsBernoulli.mean_asym
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:12.801582+00:00
-- url     : https://prove2.me/theorems/3288ea39-c499-5fe7-8ed1-638f13968b08
-- title:
--   Asymmetric dyads
-- statement:
--   Asymmetric dyads: `E(A) = C(g,2) 2p(1-p)`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L280-L283

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.mean_asym (hX : IsBernoulli μ X p) :
    μ[H 2 (subgraphClass 2 X) dyadAsym] = g.choose 2 * (2 * p * (1 - p)) := by sorry
