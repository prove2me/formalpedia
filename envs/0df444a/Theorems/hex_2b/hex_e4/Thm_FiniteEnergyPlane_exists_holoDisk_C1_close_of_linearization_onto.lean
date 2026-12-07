-- Prove2me | Theorems.hex_2b.hex_e4.Thm_FiniteEnergyPlane_exists_holoDisk_C1_close_of_linearization_onto
-- name    : FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:04:17.25176+00:00
-- url     : https://prove2.me/theorems/2be4ce65-b8ac-575c-b392-3067ed322a30
-- title:
--   If the linearization at an embedded holomorphic disk is onto, C^1-close holomorphic disks exist for every C^k-close J
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$.
--
--   For a vector field $\xi:\bar D\to\mathbb{R}^4$ along $u_0$ put
--   $$L\xi(z)=\frac{d}{d\tau}\Big|_{\tau=0}\Big(\partial_s(u_0+\tau\xi)+\tilde J_0(u_0+\tau\xi)\,\partial_t(u_0+\tau\xi)\Big)(z),\qquad z\in D,$$
--   the linearization at $u_0$ of the Cauchy–Riemann operator of $\tilde J_0$. Assume that for every $f$ smooth on $\bar D$ there is $\xi$ smooth on $\bar D$ with $\xi(e^{2\pi it})\in De(c_0(t))\,\mathbb{R}^2$ for all $t$ and $L\xi=f$ on $D$. Then for every $\delta>0$ there are $k\in\mathbb{N}$ and $\varepsilon>0$ such that for every smooth compatible $J$ on $\xi$ whose difference $J-J_0$ has all derivatives of order $\le k$ bounded by $\varepsilon$ on $S$, there are $u$ smooth on $\bar D$ and a continuous $c:\mathbb{R}\to D$ with
--   * $\partial_su+\tilde J(u)\,\partial_tu=0$ on $D$;
--   * $u(e^{2\pi it})=e(c(t))$ and $|c(t)-c_0(t)|\le\delta$ for all $t$;
--   * $|u(z)-u_0(z)|\le\delta$ and $\|Du(z)-Du_0(z)\|\le\delta$ for all $z\in\bar D$.
--
--   Role: the nonlinear step from the linear surjectivity at $u_0$ to holomorphic disks for all nearby $J$; together with `FiniteEnergyPlane.exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk` it gives `FiniteEnergyPlane.exists_holoDisk_C1_close_of_isXiClose`.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J_0$ is `Jtilde H J₀`, and the operator $u\mapsto\partial_su+\tilde J_0(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J₀)`; the linearization is `deriv` in $\tau$ at $0$ of `dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, and the tangent plane of $e$ at $c_0(t)$ is `Set.range (fderiv ℝ e (c₀ t))`. The closeness of $J$ is `IsXiClose H k ε J J₀`, and $Du$ on $\bar D$ is `fderivWithin ℝ u (closedBall 0 1)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 17; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Let `e` embed the disk of radius `ρ > 1` into `S` with
exactly one characteristic zero `z₀` there, positive and nicely elliptic, and let `u₀` be an embedded
`J̃₀`-holomorphic disk whose boundary loop is `t ↦ e (c₀ t)` with `c₀` in the open unit disk, winding once
around `z₀`. Assume that the linearization of `u ↦ ∂ₛu + J̃₀(u) ∂ₜu` at `u₀`, on smooth vector fields along
`u₀` tangent to `e` along the boundary, is onto the smooth maps on the closed unit disk. Then for every
`δ > 0` there are `k` and `ε > 0` such that for every compatible `J` that is `ε`-close to `J₀` in `C^k`
there is a map `u`, smooth on the closed unit disk and `J̃`-holomorphic on the open disk, whose boundary
loop is `t ↦ e (c t)` for a continuous loop `c` in the open unit disk, with `c` uniformly `δ`-close to
`c₀`, and with `u` and its derivative (within the closed disk) uniformly `δ`-close to `u₀` and its
derivative on the closed disk. -/
theorem exists_holoDisk_C1_close_of_linearization_onto (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ (u : ℂ → V 1) (c : ℝ → ℂ), ContDiffOn ℝ ∞ u (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧ Continuous c ∧
          (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ u (ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u₀ z‖ ≤ δ ∧
            ‖fderivWithin ℝ u (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ := by
  sorry

end FiniteEnergyPlane
