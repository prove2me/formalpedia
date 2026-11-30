-- Prove2me | Theorems.hex_24.hex_27.Thm_MinimaxAltRegret_Main_sampledRun_expectation
-- name    : MinimaxAltRegret.Main.sampledRun_expectation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:19:14.675377+00:00
-- url     : https://prove2.me/theorems/24272824-a15a-4cf6-b018-012c1d277035
-- title:
--   Conditional sampling identity for Option II of Algorithm 2
-- statement:
--   Let $X\subseteq\mathbb R^d$ ($d\ge1$) be a compact convex set with nonempty interior, let $T\ge1$, and consider a run of Option II of Algorithm 2 with $\eta=1/10$ on a probability space $(\Omega,\mathcal F,\mathbb P)$: random convex losses $f_1,\dots,f_T:X\to[-1,1]$ and actions $x_1,\dots,x_{T+1}\in X$, together with a filtration $(\mathcal G_t)$ such that $\mathcal G_t$ contains the past losses and actions and the already committed loss $f_t$, and such that conditionally on $\mathcal G_t$ the action $x_t$ has the corrected density $p_t$ of (15) with respect to Lebesgue measure on $X$.
--
--   Fix a round $t\in\{1,\dots,T+1\}$ and a random function $h:\Omega\times\mathbb R^d\to\mathbb R$ such that $\omega\mapsto h(\omega,y)$ is $\mathcal G_t$-measurable for every $y$, $y\mapsto h(\omega,y)$ is continuous on the interior of $X$ for every $\omega$, and $|h|\le C$ on $\Omega\times X$. Then both $\omega\mapsto h(\omega,x_t(\omega))$ and $\omega\mapsto\int_X p_t(\omega,y)h(\omega,y)\,dy$ are integrable and
--
--   $$\mathbb E\bigl[h(\cdot,x_t)\bigr]=\mathbb E\Bigl[\int_X p_t(y)\,h(\cdot,y)\,dy\Bigr].$$
--
--   This is the identity $\mathbb E[h_t(x_t)\mid f_1,\dots,f_t]=\int_X p_t h_t$ used in the proof of Theorem 4.2 for Option II, applied to the effective loss $h_t=f_{t-1}+f_t$, which is $\mathcal G_t$-measurable and, being convex, continuous on the interior of $X$.
--
--   **Formalization Note** The run is the structure `SampledRun`; rounds are zero-based ($t\le T$ indexes $x_{t+1}$). Continuity on the interior is what makes $(\omega,y)\mapsto h(\omega,y)$ jointly measurable there, and the boundary of $X$ is Lebesgue-null.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed p. 13 (PDF p. 14), proof of Theorem 4.2 for Option II: the identity E[h_t(x_t) | f_1,...,f_t] = int_X p_t h_t

import Mathlib
import Definitions.hex_c3.hex_de.Def_MinimaxAltRegret_Main_Sampling
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem sampledRun_expectation {d T : ℕ} (hd : 0 < d) (hT : 0 < T) {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Set (Point d)}
    (hX : convexBody X) {f : ℕ → Ω → Point d → ℝ} {x : ℕ → Ω → X}
    (run : SampledRun μ X T f x) (t : ℕ) (ht : t ≤ T) (h : Ω → Point d → ℝ)
    (hmeas : ∀ y, Measurable[run.before t] (fun ω => h ω y))
    (hcont : ∀ ω, ContinuousOn (h ω) (interior X)) (C : ℝ)
    (hbd : ∀ ω, ∀ y ∈ X, |h ω y| ≤ C) :
    Integrable (fun ω => h ω (x t ω).val) μ ∧
    Integrable (fun ω => ∫ y, continuousDensity X T (fun s => f s ω) t y * h ω y
      ∂bodyMeasure X) μ ∧
    ∫ ω, h ω (x t ω).val ∂μ =
      ∫ ω, ∫ y, continuousDensity X T (fun s => f s ω) t y * h ω y ∂bodyMeasure X ∂μ := by sorry
end MinimaxAltRegret.Main
