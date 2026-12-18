-- Prove2me | Theorems.hex_27.hex_c7.Thm_DoubleDiagonal_theorem_2
-- name    : DoubleDiagonal.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:15.747847+00:00
-- url     : https://prove2.me/theorems/27c7863e-a70a-5548-ba81-04805851bf6d
-- title:
--   Theorem 2 — DD underestimates
-- statement:
--   Under Assumption 2, for every $a>0$ and $\alpha_L\in(0,1)$: $\mathrm{Bias}_{DD}$ has a derivative $\mathcal B_{DD}(a,\alpha_L)$ at $\varepsilon=0$ (within $\varepsilon\ge0$); $\mathcal B_{DD}(a,\alpha_L)<0$ (35); $\mathcal B_{DD}(a,\alpha_L')=\mathcal B_{DD}(a,\alpha_L)$ for every $\alpha_L'\in(0,1)$ (independence of $\alpha_L$); and there is $\delta>0$ with $\widehat{GTE}_{DD}(\varepsilon)<GTE(\varepsilon)$ for all $\varepsilon\in(0,\delta)$.
--
--   Differences from the source:
--   - encoding: ℬ_DD, ℬ_TSRN as derivatives (Definition 3), whose existence the paper presupposes → derivWithin, with an explicit HasDerivWithinAt clause asserting that the derivative exists; reason: derivWithin is 0 where no derivative exists; the clause excludes that junk value
--   - reading: derivative d/dε at ε = 0 → derivative within ε ≥ 0 (HasDerivWithinAt … (Set.Ici 0) 0); reason: Assumption 2(iv) restricts the treatment size to ε ≥ 0, so the derivative at 0 is one-sided
--   - encoding: the steady state (asserted unique in §3.3, used in §A.5) → a chosen solution (Classical.epsilon) of the steady-state equations in the physical range; reason: Lean needs one value; it is the paper's steady state whenever that is unique, as the paper asserts
-- source:
--   arXiv:2610.41294v1, Theorem 2, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_9d.hex_ea.Def_DoubleDiagonal_BiasCoeff

namespace DoubleDiagonal

/-- Theorem 2 (arXiv:2610.41294v1, p. 12).  Under Assumption 2, for all `a > 0` and
`α_L ∈ (0, 1)`: the DD bias has a derivative `ℬ_DD(a, α_L)` at `ε = 0` (from the right, as
`ε ≥ 0`), `ℬ_DD(a, α_L) < 0` (35), `ℬ_DD` does not depend on `α_L`, and consequently
`GTE^_DD(ε) < GTE(ε)` for all sufficiently small `ε > 0`. -/
theorem theorem_2 (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun ε => biasDD a αL ε) (biasCoeffDD a αL) (Set.Ici 0) 0 ∧
    biasCoeffDD a αL < 0 ∧
    (∀ αL' ∈ Set.Ioo (0 : ℝ) 1, biasCoeffDD a αL' = biasCoeffDD a αL) ∧
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ddEps a αL ε < gteEps a ε := by sorry

end DoubleDiagonal
