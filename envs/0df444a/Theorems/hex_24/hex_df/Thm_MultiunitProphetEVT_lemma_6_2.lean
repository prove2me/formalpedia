-- Prove2me | Theorems.hex_24.hex_df.Thm_MultiunitProphetEVT_lemma_6_2
-- name    : MultiunitProphetEVT.lemma_6_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:19.010625+00:00
-- url     : https://prove2.me/theorems/24dfbcf9-0e7e-5c9d-ad45-ad6d881e1224
-- title:
--   Lemma 6.2 — one-step DP recursion $V^{dp}(n,k)=V^{dp}(n-1,k)+\int_{\tau_{n,k}}^{x^*}\bar F$
-- statement:
--   For a law $F$ over $\mathbb R_+$ with finite mean and integers $n>1$, $k\ge1$,
--   $$V^{dp}(n,k)=V^{dp}(n-1,k)+\int_{\tau_{n,k}}^{x^*}\bar F(u)\,du,\qquad \tau_{n,k}=V^{dp}(n-1,k)-V^{dp}(n-1,k-1),$$
--   where $x^*$ is the (possibly infinite) right end-point of $F$ and $V^{dp}$ is defined by the DP equation (4).
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - encoding: no finite-mean hypothesis in the statement (V^dp, µ_{n,k}, V^ce read as numbers) → Integrable (fun x => x) μ; reason: excludes only laws with E[X] = ∞, for which V^dp(n,k), V^ce(n,k) and µ_{n,k} are +∞ and the quantities in the statement are undefined (Bochner's integral would return 0)
--   - encoding: ∫_{τ}^{x*} F̄(u) du → ∫ u in Ioi τ, tailF μ u; reason: F̄ = 0 on [x*, ∞), so the two integrals agree for every τ (both 0 when τ ≥ x*), finite or infinite x*
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Lemma 6.2, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Set

/-- **Lemma 6.2** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Lemma 6.2, p. 12 (PDF 12)). For integers `n > 1` and `k ≥ 1`,
`V^dp(n, k) = V^dp(n − 1, k) + ∫_{τ_{n,k}}^{x*} F̄(u) du` with
`τ_{n,k} := V^dp(n − 1, k) − V^dp(n − 1, k − 1)` and `x*` the (possibly infinite) right end-point.

**Formalization Note.**
* The model's `F` over `ℝ₊` (p. 6) is `μ(−∞, 0) = 0`; finite mean (`Integrable id μ`) excludes
  only the case where both sides are `+∞` (then `V^dp(n, k) = +∞` for all `n, k ≥ 1`).
* `∫_τ^{x*} F̄` is `∫_{(τ, ∞)} F̄`: `F̄ = 0` on `[x*, ∞)`, so the two agree for every `τ`
  (for `τ ≥ x*` both are `0`), whether `x*` is finite or not. -/
theorem lemma_6_2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (n k : ℕ) (hn : 1 < n) (hk : 1 ≤ k) :
    dpVal μ n k = dpVal μ (n - 1) k +
      ∫ u in Ioi (dpVal μ (n - 1) k - dpVal μ (n - 1) (k - 1)), tailF μ u := by sorry

end MultiunitProphetEVT
