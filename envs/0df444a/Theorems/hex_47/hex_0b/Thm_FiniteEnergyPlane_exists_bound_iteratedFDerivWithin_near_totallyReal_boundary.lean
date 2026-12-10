-- Prove2me | Theorems.hex_47.hex_0b.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_near_totallyReal_boundary
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_near_totallyReal_boundary
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:29:29.262873+00:00
-- url     : https://prove2.me/theorems/470b6c92-2cb5-5a9c-a537-c2f8c8c2b343
-- title:
--   Uniform derivative bounds near a boundary point for converging holomorphic disks with totally real boundary
-- statement:
--   Let $E$, $F$ be finite-dimensional real normed spaces, $D\subset\mathbb{C}$ the open unit disk and $\bar D$ the closed unit disk. Let $J$ be a smooth almost complex structure on an open set $O\subseteq E$. Let $f:F\to E$ be smooth, injective and with injective derivative on an open set $U\subseteq F$, and let $K\subseteq U$ be compact such that $Df(y)F$ and $J(f(y))Df(y)F$ are complementary subspaces of $E$ for every $y\in K$.
--
--   Let $u_\nu:\bar D\to O$, $\nu\in\mathbb{N}$, be $C^1$ on $\bar D$, $J$-holomorphic on $D$, with $u_\nu(z)\in f(K)$ for $|z|=1$ and $\|Du_\nu\|\le C$ on $D$. Suppose that $u_\nu\to v$ uniformly on $\bar D$, with $v$ continuous on $\bar D$ and $v(\bar D)\subseteq O$.
--
--   Then for every $z_0$ with $|z_0|=1$ there is $r>0$ such that for every $m\in\mathbb{N}$ there is $M$ with
--   $$\|D^mu_\nu(z)\|\le M\qquad\text{for all large }\nu\text{ and all }z\in\bar D,\ |z-z_0|<r .$$
--
--   Role: local elliptic estimates up to a nonlinear totally real boundary condition; the radius $r$ does not depend on $m$.
--
--   **Formalization Note** Almost complex structures are `JHolomorphic.IsAlmostComplexOn J O` (open $O$, $J$ smooth on $O$, $J^2=-1$); $J$-holomorphy is `JHolomorphic.IsJHolomorphicOn J (ball 0 1)`; complementarity is `IsCompl` of `LinearMap.range (fderiv ℝ f y)` and its image under `J (f y)`; derivatives on $\bar D$ are derivatives within `closedBall 0 1`. $D^m$ is `iteratedFDerivWithin ℝ m · (closedBall 0 1)`, and "all large $\nu$" is `∀ᶠ ν in atTop` (the threshold may depend on $m$).
-- source:
--   Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), Theorems 22-24

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Uniform bounds for all derivatives near a boundary point. Let `J` be an almost complex structure on an open
set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on an open `U ⊆ F`, with `K ⊆ U` compact and `Df(y)(F)`,
`J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `u ν` be maps of the closed unit disk `D` into `O`, `C¹` on `D`,
`J`-holomorphic on the open disk with `‖Du ν‖ ≤ C` there, mapping the unit circle into `f(K)`, and converging
uniformly on `D` to a continuous map `v` with values in `O`. Then every `z₀` with `|z₀| = 1` has a neighbourhood in `D`
on which, for each `m`, the `m`-th derivatives of `u ν` within `D` are bounded uniformly in all large `ν`. -/
theorem exists_bound_iteratedFDerivWithin_near_totallyReal_boundary {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (u : ℕ → ℂ → E) (v : ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) (closedBall 0 1))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (u ν))
    (hmaps : ∀ ν, Set.MapsTo (u ν) (closedBall 0 1) O)
    (hbd : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1, u ν z ∈ f '' K)
    (hv : ContinuousOn v (closedBall 0 1)) (hvO : Set.MapsTo v (closedBall 0 1) O)
    (hlim : TendstoUniformlyOn u v atTop (closedBall 0 1))
    (C : ℝ) (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (u ν) z‖ ≤ C)
    (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) :
    ∃ r > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ‖z - z₀‖ < r →
      ‖iteratedFDerivWithin ℝ m (u ν) (closedBall 0 1) z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
