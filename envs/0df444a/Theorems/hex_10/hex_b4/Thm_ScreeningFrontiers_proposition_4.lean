-- Prove2me | Theorems.hex_10.hex_b4.Thm_ScreeningFrontiers_proposition_4
-- name    : ScreeningFrontiers.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:53.177603+00:00
-- url     : https://prove2.me/theorems/10b49b26-a21e-5476-b080-30f7d1f1d9e5
-- title:
--   Proposition 4 — no costly screening when ordeals make demand less elastic
-- statement:
--   Ordeals: allocations $(c,y)$ in a compact $X\subseteq[0,1]\times\mathbb R$ containing $(c,y_0)$ for all $c$, $0\le u(c,y,t)\le u(c,y_0,t)$, types $t\in[0,1]$. If $u(c,y_0,t)$ is strictly supermodular and log-supermodular in $(c,t)$, $u(0,y_0,t)=0$, and $u(c,y,t)/u(c,y_0,t)$ is nondecreasing in $t$ for every $(c,y)\in X$, then $\{(c,y_0)\}_{c\in[0,1]}$ is an optimal menu for every admissible type distribution on $[0,1]$ and redistributive welfare weight.
--
--   Differences from the source:
--   - reading: "optimal menu" (robust optimality, p. 13) → the conclusion for every admissible type distribution and every redistributive welfare weight; reason: the paper's results are stated for all F and λ (p. 13)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - reading: η(c,y,q) ≤ η(c,y₀,q) for all q → u(c,y,t)u(c,y₀,t′) ≤ u(c,y,t′)u(c,y₀,t) for t < t′; reason: eq. (6), p. 13 (ratio nondecreasing), written multiplicatively so that zero values are allowed
--   - reading: (c,t) ∈ [0,1]²; X with (c,y₀) ∈ X → types in [0,1]; X compact, first coordinates in [0,1], {(c,y₀)} ⊆ X; reason: implicit in the statement and its proof (pp. 20–21)
--   - reading: v strictly increasing in t for x ≠ ∅ (p. 10) → strictly increasing in t for every allocation whose value is not identically 0; reason: allocations of value 0, such as (0,y₀), are copies of ∅
--   - encoding: log-supermodularity → multiplicative form; reason: standard for nonnegative functions
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Proposition 4, p. 21

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_68.hex_87.Def_ScreeningFrontiers_Applications

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Proposition 4** (arXiv:2602.20087v2, Proposition 4, p. 21). Suppose `u(c,y₀,t)` is strictly
supermodular and log-supermodular in `(c,t) ∈ [0,1]²`, and satisfies `u(0,y₀,t) = 0`. If for any
`(c,y) ∈ X`, `η(c,y,q) ≤ η(c,y₀,q)` for all `q`, then `{(c,y₀)}_c` is an optimal menu (the optimal
menu involves no costly screening).

Setting (p. 20): allocations `(c,y)` in a compact `X ⊆ [0,1] × ℝ` containing `(c,y₀)` for every
`c ∈ [0,1]`, with `u(c,y₀,t) ≥ u(c,y,t) ≥ 0`; types `t ∈ [0,1]`; the main model's regularity
(continuity, `C¹` in `t`), and strict increase in `t` for every allocation whose value is not
identically zero. The elasticity comparison is stated in the form (6), p. 13:
`u(c,y,t)/u(c,y₀,t)` nondecreasing in `t`, written multiplicatively; log-supermodularity is
multiplicative. "Optimal" is for every admissible type distribution on `[0,1]` and redistributive
welfare weight. -/
theorem proposition_4 (X : Set (ℝ × ℝ)) (hX : IsCompact X) (y₀ : ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (hXc : ∀ x ∈ X, x.1 ∈ Icc (0 : ℝ) 1) (hy₀ : ∀ c ∈ Icc (0 : ℝ) 1, (c, y₀) ∈ X)
    (hdom : ∀ x ∈ X, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u x.1 x.2 t ∧ u x.1 x.2 t ≤ u x.1 y₀ t)
    (hreg : IsRegularValueOn X 0 1 (fun x t => u x.1 x.2 t))
    (hinc : ∀ x ∈ X, (∃ t ∈ Icc (0 : ℝ) 1, u x.1 x.2 t ≠ 0) → StrictMonoOn (u x.1 x.2) (Icc 0 1))
    (hsup : ∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, c < c' → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (0 : ℝ) 1, t < t' → u c' y₀ t + u c y₀ t' < u c' y₀ t' + u c y₀ t)
    (hlsup : ∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, c < c' → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (0 : ℝ) 1, t < t' → u c' y₀ t * u c y₀ t' ≤ u c' y₀ t' * u c y₀ t)
    (hzero : ∀ t, u 0 y₀ t = 0)
    (hel : ∀ x ∈ X, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t < t' →
      u x.1 x.2 t * u x.1 y₀ t' ≤ u x.1 x.2 t' * u x.1 y₀ t)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity 0 1 f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc 0 1) (densityMeasure 0 1 f) lam) :
    OptimalMenu (fun x t => u x.1 x.2 t) (Icc 0 1) X (densityMeasure 0 1 f) lam
      {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 = y₀} := by sorry

end ScreeningFrontiers
