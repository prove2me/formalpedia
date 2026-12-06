-- Prove2me | Theorems.hex_47.hex_49.Thm_FiniteEnergyPlane_hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex
-- name    : FiniteEnergyPlane.hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:47:10.414157+00:00
-- url     : https://prove2.me/theorems/47495faf-6848-51f3-9a6e-985d61f33d2f
-- title:
--   Derivative of a limit of maps on a convex set with uniformly convergent derivatives
-- statement:
--   Let $F$, $E$ be real normed spaces and $s \subseteq F$ convex. Let $f_n : F \to E$ ($n \in \mathbb{N}$) be differentiable on $s$, let $g : F \to E$ with $f_n(x) \to g(x)$ for every $x \in s$, and let $L : F \to \mathcal{L}(F, E)$ be continuous on $s$ with $D_s f_n \to L$ uniformly on $s$, where $D_s f_n$ is the derivative of $f_n$ within $s$.
--
--   Then for every $x \in s$, $g$ has derivative $L(x)$ within $s$ at $x$.
--
--   Role: identifies the derivative of a limit map up to the boundary of a convex domain (for example a closed disk), where derivatives are only taken within the set; used to show that a $C^1$-Cauchy sequence on a closed disk has a $C^1$ limit.
--
--   Formalization note: derivatives within $s$ are `fderivWithin ℝ (f n) s`; the conclusion is `HasFDerivWithinAt g (L x) s x`; no completeness of $E$ is assumed.
-- source:
--   Standard real analysis (uniform limits of derivatives); used for Hofer 1993 § 3 / Hryniewicz 2014 Lemma 3.5

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- Derivative of a limit on a convex set. Let `fₙ` be differentiable on a convex set `s`, with
`fₙ → g` pointwise on `s` and with derivatives within `s` converging uniformly on `s` to a map `L`
that is continuous on `s`. Then `g` has derivative `L x` within `s` at every `x ∈ s`. -/
theorem hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set F} (hs : Convex ℝ s) (f : ℕ → F → E) (g : F → E) (L : F → F →L[ℝ] E)
    (hf : ∀ n, DifferentiableOn ℝ (f n) s)
    (hL : TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) s) L atTop s)
    (hLc : ContinuousOn L s)
    (hg : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {x : F} (hx : x ∈ s) :
    HasFDerivWithinAt g (L x) s x := by
  sorry

end FiniteEnergyPlane
