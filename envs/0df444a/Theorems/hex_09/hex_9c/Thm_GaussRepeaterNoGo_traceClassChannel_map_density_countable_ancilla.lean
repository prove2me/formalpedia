-- Prove2me | Theorems.hex_09.hex_9c.Thm_GaussRepeaterNoGo_traceClassChannel_map_density_countable_ancilla
-- name    : GaussRepeaterNoGo.traceClassChannel_map_density_countable_ancilla
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:25:15.738719+00:00
-- url     : https://prove2.me/theorems/099c210a-11b2-5595-8221-847b39b518ac
-- title:
--   A trace-class channel preserves densities with a countable reference
-- statement:
--   For a trace-class channel and an arbitrary joint density with a countable reference, applying the channel to the first tensor factor yields a density. The definition of a channel quantifies only over finite-dimensional references.
-- source:
--   https://arxiv.org/html/2606.05097v2, proof of Theorem 1 and the bipartite Gaussian probe

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State IsTraceClassChannel tensorApply)

namespace GaussRepeaterNoGo

theorem traceClassChannel_map_density_countable_ancilla {I J A : Type} [Countable J] [Countable A]
    (T : Matrix I I ℂ → Matrix J J ℂ) (hT : IsTraceClassChannel T) (ρ : State (I × A)) :
    IsDensity (tensorApply T ρ.coefficients) := by sorry

end GaussRepeaterNoGo
