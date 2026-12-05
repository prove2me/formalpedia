-- Prove2me | Theorems.hex_18.hex_24.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
-- name    : FlowCalculus.exists_smooth_flow_of_compact_support
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:03:30.643266+00:00
-- url     : https://prove2.me/theorems/1824741c-e204-5d0b-bbaf-c7fc61c596e4
-- title:
--   Smooth flow of a compactly supported smooth autonomous vector field
-- statement:
--   Let $E$ be a finite-dimensional real normed space and $X:E\to E$ a $C^\infty$ vector field that vanishes outside a compact set. Then there is a map $\Phi:\mathbb{R}\times E\to E$, $(t,x)\mapsto\Phi_t(x)$, such that
--
--   1. $\Phi$ is jointly $C^\infty$;
--   2. $\Phi_0=\mathrm{id}$ and $\Phi_s\circ\Phi_t=\Phi_{s+t}$ for all $s,t$;
--   3. $\frac{d}{dt}\Phi_t(x)=X(\Phi_t(x))$ for all $t,x$;
--   4. the spatial differential $D\Phi_t(x)$ is injective for all $t,x$;
--   5. $D\Phi_t(x)\,X(x)=X(\Phi_t(x))$ for all $t,x$.
--
--   This packages the complete flow of an autonomous compactly supported field as a smooth one-parameter group that carries $X$ to itself, for reuse whenever a global flow extending a local one is needed.
--
--   **Formalization Note** $\Phi_t(x)$ is `Φ t x`, smoothness is `ContDiff ℝ ∞` of `fun p : ℝ × E => Φ p.1 p.2`, and $D\Phi_t(x)$ is `fderiv ℝ (Φ t) x`. Compact support is stated as the existence of a compact $K$ with $X(y)=0$ for $y\notin K$.
-- source:
--   Standard ODE theory, e.g. S. Lang, Fundamentals of Differential Geometry, Ch. IV; supports U. Hryniewicz, J. Symplectic Geom. 12 (2014), Lemma 3.5

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped ContDiff

set_option autoImplicit false

/-- The flow of a compactly supported smooth autonomous vector field. A smooth vector field `X`
on a finite-dimensional real normed space with compact support generates a jointly smooth
one-parameter group `Φ` (`Φ 0 = id`, `Φ s ∘ Φ t = Φ (s + t)`) whose orbits are integral curves
of `X`, whose spatial differentials are injective, and which carries `X` to itself:
`DΦₜ(x) X(x) = X(Φₜ x)`. -/
theorem FlowCalculus.exists_smooth_flow_of_compact_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E → E) (hX : ContDiff ℝ ∞ X)
    (hsupp : ∃ K : Set E, IsCompact K ∧ ∀ y, y ∉ K → X y = 0) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      (∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)) := by
  sorry
