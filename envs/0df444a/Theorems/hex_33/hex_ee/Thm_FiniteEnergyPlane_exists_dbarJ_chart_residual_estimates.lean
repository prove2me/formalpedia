-- Prove2me | Theorems.hex_33.hex_ee.Thm_FiniteEnergyPlane_exists_dbarJ_chart_residual_estimates
-- name    : FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:55:34.262117+00:00
-- url     : https://prove2.me/theorems/33ee83c1-57c8-598f-80d1-c35dd9706c85
-- title:
--   Residual estimates for the Cauchy-Riemann operator of a C^k-close J in charts around an embedded holomorphic disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$.
--
--   For a vector field $\eta:\bar D\to\mathbb{R}^4$ put $L\eta(z)=\frac{d}{d\tau}\big|_{\tau=0}\big(\partial_s+\tilde J_0(u_0+\tau\eta)\partial_t\big)(u_0+\tau\eta)(z)$ for $z\in D$, the linearization at $u_0$ of the Cauchy–Riemann operator of $\tilde J_0$. $\|\varphi\|_{W^{k,p}(D)}=\sum_{j\le k}\|D^j\varphi\|_{L^p(D)}$ denotes the Sobolev norm on the open unit disk. Let $r>0$ and let $\Phi:\bar D\times B_r(0)\to\mathbb{R}^4$ be smooth with $\Phi(z,0)=u_0(z)$ and $D_v\Phi(z,0)=\mathrm{id}$ for $z\in\bar D$. Let $2<p<\infty$, and for a compatible $J$ and a field $\xi$ write $F_J(\xi)(z)=\big(\partial_s+\tilde J(u_\xi)\partial_t\big)u_\xi(z)$ with $u_\xi(z)=\Phi(z,\xi(z))$.
--
--   Then there are $k\in\mathbb{N}$ and $r_1>0$, $C,K\ge0$ such that for every $0<\varepsilon\le1$ and every smooth compatible $J$ with $J-J_0$ $\varepsilon$-close to $0$ in $C^k$ on $S$:
--   * there is $g$ smooth on $\bar D$ with $g=-F_J(0)$ on $D$ and $\|g\|_{W^{1,p}(D)}\le C\varepsilon$;
--   * for all $\xi,\eta$ smooth on $\bar D$ with $\|\xi\|_{W^{2,p}(D)},\|\eta\|_{W^{2,p}(D)}\le r_1$ and $L\eta+F_J(\xi)=0$ on $D$, there is $g'$ smooth on $\bar D$ with $g'=-F_J(\xi+\eta)$ on $D$ and
--   $$\|g'\|_{W^{1,p}(D)}\le K\big(\varepsilon+\|\xi\|_{W^{2,p}(D)}+\|\eta\|_{W^{2,p}(D)}\big)\|\eta\|_{W^{2,p}(D)}.$$
--
--   Role: one of the inputs of `FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto` (holomorphic disks with boundary on $e$ for all $J$ close to $J_0$); it controls the Cauchy–Riemann operator of $\tilde J$ near $u_0$ in terms of $L$.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J$ is `Jtilde H J`, and $u\mapsto\partial_su+\tilde J(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J)`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, and $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`. The Sobolev norm is `DbarRegularity.sobolevNorm k p (ball 0 1)` (values in `ℝ≥0∞`, with Fréchet derivatives `iteratedFDeriv`). The chart is `Φ : ℂ × V 1 → V 1`, smooth on `closedBall 0 1 ×ˢ ball 0 r`, and $D_v\Phi(z,0)$ is `fderiv ℝ (fun v => Φ (z, v)) 0`. The closeness of $J$ is `IsXiClose H k ε J J₀` (all derivatives of $J-J_0$ of order $\le k$ bounded by $\varepsilon$ on $S$).
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`; `Φ` is smooth on
`closedBall 0 1 ×ˢ ball 0 r` with `Φ (z, 0) = u₀ z` and derivative in `v` at `0` the identity, and
`2 < p < ∞`. Write `F_J ξ = ∂̄_{J̃} (z ↦ Φ (z, ξ z))` and `L η = d/dτ|₀ ∂̄_{J̃₀}(u₀ + τ η)`. There are `k`,
`r₁ > 0`, `C` and `K` such that for every `0 < ε ≤ 1` and every compatible `J` that is `ε`-close to `J₀`
in `C^k`:
* `-F_J 0` agrees on the open disk with a map `g` smooth on the closed disk with
  `‖g‖_{W^{1,p}(D)} ≤ C ε`;
* for `ξ, η` smooth on the closed disk with `W^{2,p}(D)` norms at most `r₁` and `L η + F_J ξ = 0` on the
  open disk, `-F_J (ξ + η)` agrees on the open disk with a map `g'` smooth on the closed disk with
  `‖g'‖_{W^{1,p}(D)} ≤ K (ε + ‖ξ‖_{W^{2,p}(D)} + ‖η‖_{W^{2,p}(D)}) ‖η‖_{W^{2,p}(D)}`. -/
theorem exists_dbarJ_chart_residual_estimates (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (k : ℕ) (r₁ C K : ℝ≥0), 0 < r₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        (∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1,
            g z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, 0)) z = 0) ∧
          DbarRegularity.sobolevNorm 1 p (ball 0 1) g ≤ C * ENNReal.ofReal ε) ∧
        ∀ ξ η : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) → ContDiffOn ℝ ∞ η (closedBall 0 1) →
          DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤ r₁ →
          DbarRegularity.sobolevNorm 2 p (ball 0 1) η ≤ r₁ →
          (∀ z ∈ ball (0 : ℂ) 1,
            deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0 +
              JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w)) z = 0) →
          ∃ g' : ℂ → V 1, ContDiffOn ℝ ∞ g' (closedBall 0 1) ∧
            (∀ z ∈ ball (0 : ℂ) 1,
              g' z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w + η w)) z = 0) ∧
            DbarRegularity.sobolevNorm 1 p (ball 0 1) g' ≤
              K * (ENNReal.ofReal ε + DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ +
                DbarRegularity.sobolevNorm 2 p (ball 0 1) η) *
                DbarRegularity.sobolevNorm 2 p (ball 0 1) η := by
  sorry

end FiniteEnergyPlane
