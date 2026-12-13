-- Prove2me | Theorems.hex_10.hex_93.Thm_FiniteEnergyPlane_dense_injective_proj_puncturedDisk
-- name    : FiniteEnergyPlane.dense_injective_proj_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T18:05:12.327284+00:00
-- url     : https://prove2.me/theorems/1093deae-7c91-5178-9aef-16c7f3c79de8
-- title:
--   Injective points of the contact-manifold part of an embedded punctured pseudoholomorphic disk are dense
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact form $\lambda$, contact planes $\xi$ and Reeb field $R$, and identify the symplectization $\mathbb{R}\times S$ with $\mathbb{R}^4\setminus\{0\}$; write $\pi:\mathbb{R}^4\setminus\{0\}\to S$ for the radial projection. Let $J$ be a $d\lambda$-compatible complex structure on $\xi$ and $\tilde J$ its $\mathbb{R}$-invariant extension. Let $e$ embed the disk $B_\rho$ ($\rho>1$) into $S$.
--
--   Let $\Gamma$ be a finite subset of the open unit disk $D$ and let $u:\overline D\setminus\Gamma\to\mathbb{R}^4\setminus\{0\}$ be a finite-energy $\tilde J$-holomorphic punctured disk whose boundary loop lies in $e(B_\rho)$ and winds once around $e(z_0)$. Assume that $u$ is an embedding of $\overline D\setminus\Gamma$, that
--   $$\int_{D\setminus\Gamma}u^*d\lambda>0,$$
--   and that every puncture is negative and asymptotic to a nondegenerate periodic Reeb orbit. Then the set of points $z\in D\setminus\Gamma$ such that
--   $$(u^*d\lambda)(z)\neq0\quad\text{and}\quad \pi(u(z'))\neq\pi(u(z))\ \text{ for all } z'\in\overline D\setminus\Gamma,\ z'\neq z,$$
--   is dense in $D\setminus\Gamma$.
--
--   Role: the boundary version of the density of injective points for the $S$-part of a finite-energy surface (Theorem 1.14 of Hofer–Wysocki–Zehnder 1999), specialized to the punctured disks with boundary on a spanning disk of Theorem 1.15; it locates points where perturbations of $J$ act on a single sheet of the projected surface.
--
--   **Formalization Note** The hypotheses are `IsStrictlyStarShapedLevel H`, `IsCompatibleXiStructure H J`, `IsEmbeddedDisk H e ρ`, `IsDiskCurve H J e z₀ (ball 0 ρ) Γ u`, `IsEmbeddedOnDisk Γ u`, `0 < dlambdaEnergy H (ball 0 1 \ Γ) u`, and for each `z ∈ Γ` some `ReebOrbit H` $Q$ with `Q.IsNondegenerate` and `IsNondegenerateEnd H u (cylEndAt z) Q (-1)`. $(u^*d\lambda)(z)\neq0$ is `dlambdaDensity H u z ≠ 0`, $\pi$ is `proj H`, and density is `ball 0 1 \ Γ ⊆ closure {…}`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, Theorem 1.14 (p. 396)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, Theorem 1.14, for an embedded punctured disk
with boundary on a spanning disk: if `∫ u*dλ > 0`, then the points `z` of the open punctured disk at
which `u*dλ ≠ 0` and `proj H ∘ u` takes the value `proj H (u z)` only at `z` (on the closed unit disk
minus the punctures) are dense in the open punctured disk. -/
theorem dense_injective_proj_puncturedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hpos : 0 < dlambdaEnergy H (ball 0 1 \ Γ) u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) :
    ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆
      closure {z | z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) ∧ dlambdaDensity H u z ≠ 0 ∧
        ∀ z' ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), proj H (u z') = proj H (u z) → z' = z} := by
  sorry

end FiniteEnergyPlane
