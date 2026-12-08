-- Prove2me | Theorems.hex_3f.hex_d1.Thm_FiniteEnergyPlane_Lp_ae_eq_of_tendsto_of_ae_tendsto
-- name    : FiniteEnergyPlane.Lp_ae_eq_of_tendsto_of_ae_tendsto
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T18:00:03.935216+00:00
-- url     : https://prove2.me/theorems/3fd13335-b012-5fc6-982e-9e4969fd7feb
-- title:
--   An L^p limit agrees almost everywhere with the pointwise limit
-- statement:
--   Let $(\alpha,\mu)$ be a measure space, $1\le p\le\infty$, $X$ a normed group, and $l$ a countably generated nontrivial filter on an index set $\iota$. Let $F:\iota\to L^p(\mu;X)$ and $y\in L^p(\mu;X)$ with $F_i\to y$ in $L^p$ along $l$, and let $f:\iota\to(\alpha\to X)$ and $h:\alpha\to X$ be functions such that, eventually along $l$, $F_i=f_i$ $\mu$-a.e., and $f_i(a)\to h(a)$ along $l$ for $\mu$-a.e. $a$. Then $y=h$ $\mu$-a.e.
--
--   Role: identifies an $L^p$ limit (for instance a derivative in an $L^p$ space) from pointwise limits of representatives.
--
--   **Formalization Note** $L^p(\mu;X)$ is `MeasureTheory.Lp X p μ` and its elements are coerced to functions `α → X`; "eventually along $l$" is `∀ᶠ i in l`, and the hypotheses on $l$ are `[l.NeBot] [l.IsCountablyGenerated]`.
-- source:
--   Standard real analysis; used for Hofer, Invent. Math. 114 (1993), Theorem 17

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace FiniteEnergyPlane

open MeasureTheory Filter Topology
open scoped ENNReal

/-- An `L^p` limit agrees a.e. with the a.e. pointwise limit of representatives. -/
theorem Lp_ae_eq_of_tendsto_of_ae_tendsto {α X ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup X] {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] (F : ι → Lp X p μ) (y : Lp X p μ) (f : ι → α → X) (h : α → X)
    (hF : Tendsto F l (𝓝 y)) (hFf : ∀ᶠ i in l, (F i : α → X) =ᵐ[μ] f i)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i => f i a) l (𝓝 (h a))) : (y : α → X) =ᵐ[μ] h := by
  sorry

end FiniteEnergyPlane
