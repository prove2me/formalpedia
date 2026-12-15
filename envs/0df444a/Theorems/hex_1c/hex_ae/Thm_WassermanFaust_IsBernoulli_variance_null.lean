-- Prove2me | Theorems.hex_1c.hex_ae.Thm_WassermanFaust_IsBernoulli_variance_null
-- name    : WassermanFaust.IsBernoulli.variance_null
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:18.757259+00:00
-- url     : https://prove2.me/theorems/1cae33f6-e85b-5e8c-a817-a536decc0f22
-- title:
--   Null dyads
-- statement:
--   Null dyads: `Var(N) = C(g,2) (1-p)²(1 - (1-p)²)`.
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean#L296-L299

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

theorem WassermanFaust.IsBernoulli.variance_null (hX : IsBernoulli μ X p) :
    Var[H 2 (subgraphClass 2 X) dyadNull; μ] = g.choose 2 * ((1 - p) ^ 2 * (1 - (1 - p) ^ 2)) := by sorry
