-- Prove2me | Theorems.hex_1a.hex_d3.Thm_DoubleDiagonal_theorem_3
-- name    : DoubleDiagonal.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:30:22.699464+00:00
-- url     : https://prove2.me/theorems/1ad3a317-06eb-58ea-a88d-c1c34fcee18a
-- title:
--   Theorem 3 — TSRN overestimates
-- statement:
--   Under Assumption 2, for every $a>0$ and $\alpha_L\in(0,1)$: $\mathrm{Bias}_{TSRN}$ has a derivative $\mathcal B_{TSRN}(a,\alpha_L)$ at $\varepsilon=0$ (within $\varepsilon\ge0$); $\mathcal B_{TSRN}(a,\alpha_L)>0$ (36); and there is $\delta>0$ with $\widehat{GTE}_{TSRN}(\varepsilon)>GTE(\varepsilon)$ for all $\varepsilon\in(0,\delta)$.
--
--   Differences from the source:
--   - encoding: ℬ_DD, ℬ_TSRN as derivatives (Definition 3), whose existence the paper presupposes → derivWithin, with an explicit HasDerivWithinAt clause asserting that the derivative exists; reason: derivWithin is 0 where no derivative exists; the clause excludes that junk value
--   - reading: derivative d/dε at ε = 0 → derivative within ε ≥ 0 (HasDerivWithinAt … (Set.Ici 0) 0); reason: Assumption 2(iv) restricts the treatment size to ε ≥ 0, so the derivative at 0 is one-sided
--   - encoding: the steady state (asserted unique in §3.3, used in §A.5) → a chosen solution (Classical.epsilon) of the steady-state equations in the physical range; reason: Lean needs one value; it is the paper's steady state whenever that is unique, as the paper asserts
-- source:
--   arXiv:2610.41294v1, Theorem 3, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_9d.hex_ea.Def_DoubleDiagonal_BiasCoeff

namespace DoubleDiagonal

/-- Theorem 3 (arXiv:2610.41294v1, p. 12).  Under Assumption 2, for all `a > 0` and
`α_L ∈ (0, 1)`: the TSRN bias has a derivative `ℬ_TSRN(a, α_L)` at `ε = 0` (from the right, as
`ε ≥ 0`), `ℬ_TSRN(a, α_L) > 0` (36), and consequently `GTE^_TSRN(ε) > GTE(ε)` for all
sufficiently small `ε > 0`. -/
theorem theorem_3 (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun ε => biasTSRN a αL ε) (biasCoeffTSRN a αL) (Set.Ici 0) 0 ∧
    0 < biasCoeffTSRN a αL ∧
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, gteEps a ε < tsrnEps a αL ε := by sorry

end DoubleDiagonal
