-- Prove2me | solution 1 for ProbabilityTheory.mem_stochIoo
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:06:59.816037+00:00
-- url     : https://prove2.me/submissions/da35cdc4-41a1-477a-ac49-2363af0eeaae

import Theorems.hex_41.hex_fc.Thm_ProbabilityTheory_mem_stochIoc
import Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000

/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/

/-!
# Stochastic intervals

This file defines the **stochastic intervals** `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`,
`]]σ,τ[[` and the graph `[[σ]]` (blueprint `def:stochasticInterval`), and proves
that `]]σ,τ]]` is an `ElementaryPredictableSet` for bounded stopping times on `ℕ`
(blueprint `lem:elementaryPredictableSet_stochasticInterval`, issue
<https://github.com/RemyDegenne/brownian-motion/issues/440>).

For `σ, τ : Ω → T ∪ {∞}` (modelled as `Ω → WithTop ι`) over a time domain `ι`, a
stochastic interval is the subset of `ι × Ω` cut out by comparing the time
coordinate with `σ` and `τ`. Note these are subsets of `ι × Ω`, *not* of
`WithTop ι × Ω` — the time coordinate is a genuine time.

## Main definitions

* `stochIcc`, `stochIco`, `stochIoc`, `stochIoo` — the four
  stochastic intervals `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`, `]]σ,τ[[`.
* `stochGraph` — the graph `[[σ]] = {(t, ω) | t = σ ω}`.

## Main results

* `stochIoc.exists_elementaryPredictableSet` — for stopping times `σ, τ` with
  `τ` bounded by `n` on `ℕ`, the interval `]]σ,τ]]` is an `ElementaryPredictableSet`.
  It decomposes as the finite disjoint union `⋃_{i < n} (i, i+1] × {σ ≤ i < τ}`
  of predictable rectangles, which is exactly the data of an
  `ElementaryPredictableSet`. Only `τ` need be bounded (not `σ`).
-/


open MeasureTheory Set

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Stochastic intervals (general time domain) -/


variable [Preorder ι]

theorem solution {σ τ : Ω → WithTop ι} {t : ι} {ω : Ω} :
    (t, ω) ∈ stochIoo σ τ ↔ σ ω < t ∧ t < τ ω := Iff.rfl
