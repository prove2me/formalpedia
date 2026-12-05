-- Prove2me | Theorems.hex_48.hex_65.Thm_FiniteEnergyPlane_exists_radial_chart_of_positive_source
-- name    : FiniteEnergyPlane.exists_radial_chart_of_positive_source
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:31:50.23394+00:00
-- url     : https://prove2.me/theorems/486524dc-1ce0-5435-838f-cd82f01f9ec7
-- title:
--   Radial normal form of a planar source after a small exact perturbation
-- statement:
--   Let $X$ be a smooth vector field on $\mathbb{C}=\mathbb{R}^2$ with $X(z_0)=0$, whose linearization $DX(z_0)$ has trace $a+b$ and determinant $ab$ for some $a,b>0$. Let $W$ be a neighbourhood of $z_0$ and $\varepsilon>0$. Then there are a smooth function $h:\mathbb{C}\to\mathbb{R}$ with $|h|<\varepsilon$ and $h(z_0)=0$ and, writing
--   $$Y=X+(\partial_t h,\,-\partial_s h),$$
--
--   1. a smooth function $Q$ and $q>0$ such that $N=\{Q\le q\}$ is compact and contained in $W$, $h$ is supported in $\{Q<q\}$, $Q(z_0)=0$, and for every $z\in N\setminus\{z_0\}$: $Q(z)>0$, $dQ(z)X(z)>0$ and $dQ(z)Y(z)>0$;
--   2. numbers $a',b'>0$ with $\operatorname{tr}DY(z_0)=a'+b'$ and $\det DY(z_0)=a'b'$;
--   3. a smooth map $\varphi:\mathbb{C}\to\mathbb{C}$ and constants $c,r>0$ with $\varphi(0)=z_0$, $\varphi$ injective with $\det D\varphi>0$ on $|\zeta|<r$ and mapping this disk into $W$, such that for $|\zeta|<r$
--   $$D\varphi(\zeta)(c\,\zeta)=\det D\varphi(\zeta)\;Y(\varphi(\zeta)).$$
--
--   So a source of a planar field whose linearization has positive real eigenvalues can be changed, by an arbitrarily small exact perturbation localized near it, into a field that in a suitable orientation-preserving chart (after division by the Jacobian) is exactly the radial field $\zeta\mapsto c\zeta$, while a common sublevel neighbourhood on which both fields point outward is kept. This is the planar model behind the normal form of a spanning disk at its singular point.
--
--   **Formalization Note** $\partial_s h,\partial_t h$ are `ds h z`, `dt h z`; the field $Y$ is written out as `X z + ⟨dt h z, -ds h z⟩`. Trace and determinant are `LinearMap.trace ℝ ℂ` and `LinearMap.det` of the real derivative; the support condition is `tsupport h ⊆ {z | Q z < q}`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Normal form of a planar source under a small exact change (planar part of Hofer (1993), § 4).
Let `X` be a smooth vector field on `ℂ` with a zero at `z₀` whose linearization has trace `a + b` and
determinant `a b` with `a, b > 0`, let `W` be a neighbourhood of `z₀` and `ε > 0`. There are a smooth
`h : ℂ → ℝ` with `|h| < ε` and `h z₀ = 0`, and, writing `Y = X + (∂ₜh, -∂ₛh)`:
* a smooth `Q` and `q > 0` such that `N = {Q ≤ q}` is compact and contained in `W`, `h` is supported
  in `{Q < q}`, `Q z₀ = 0`, and at every point `z ≠ z₀` of `N` both `Q z > 0` and the derivatives of
  `Q` along `X` and along `Y` are positive;
* the linearization of `Y` at `z₀` has trace `a' + b'` and determinant `a' b'` with `a', b' > 0`;
* a smooth map `φ` with `φ 0 = z₀`, injective with positive Jacobian on a disk `ball 0 r` that it
  maps into `W`, and a constant `c > 0` with `Dφ(ζ)(c ζ) = det Dφ(ζ) · Y(φ ζ)` on `ball 0 r`, i.e. the
  field `Y` divided by the Jacobian is the radial field `ζ ↦ c ζ` in the chart `φ`. -/
theorem exists_radial_chart_of_positive_source (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₀ : ℂ)
    (hX0 : X z₀ = 0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (htr : LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) = a + b)
    (hdet : LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) = a * b) (W : Set ℂ) (hW : W ∈ 𝓝 z₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (h Q : ℂ → ℝ) (q : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ Q ∧ 0 < q ∧
      IsCompact {z | Q z ≤ q} ∧ {z | Q z ≤ q} ⊆ W ∧ tsupport h ⊆ {z | Q z < q} ∧
      (∀ z, |h z| < ε) ∧ h z₀ = 0 ∧ Q z₀ = 0 ∧
      (∀ z, Q z ≤ q → z ≠ z₀ → 0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧
        0 < fderiv ℝ Q z (X z + (⟨dt h z, -ds h z⟩ : ℂ))) ∧
      (∃ a' b' : ℝ, 0 < a' ∧ 0 < b' ∧
        LinearMap.trace ℝ ℂ
            (fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ : ℂ →ₗ[ℝ] ℂ) = a' + b' ∧
        LinearMap.det
            (fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ : ℂ →ₗ[ℝ] ℂ) = a' * b') ∧
      ∃ (φ : ℂ → ℂ) (c r : ℝ), 0 < c ∧ 0 < r ∧ ContDiff ℝ ∞ φ ∧ φ 0 = z₀ ∧
        Set.InjOn φ (ball 0 r) ∧ Set.MapsTo φ (ball 0 r) W ∧
        (∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ)) ∧
        ∀ ζ ∈ ball (0 : ℂ) r, fderiv ℝ φ ζ ((c : ℂ) * ζ) =
          LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) •
            (X (φ ζ) + (⟨dt h (φ ζ), -ds h (φ ζ)⟩ : ℂ)) := by
  sorry

end FiniteEnergyPlane
