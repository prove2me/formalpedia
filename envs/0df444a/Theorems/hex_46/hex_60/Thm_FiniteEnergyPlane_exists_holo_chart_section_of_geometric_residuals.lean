-- Prove2me | Theorems.hex_46.hex_60.Thm_FiniteEnergyPlane_exists_holo_chart_section_of_geometric_residuals
-- name    : FiniteEnergyPlane.exists_holo_chart_section_of_geometric_residuals
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:55:35.389161+00:00
-- url     : https://prove2.me/theorems/46605ae6-6e04-5a7b-bc1f-5ba3276252ba
-- title:
--   Fields with geometrically decaying Cauchy-Riemann residuals in a boundary chart yield a holomorphic disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$.
--
--   $\|\varphi\|_{W^{k,p}(D)}=\sum_{j\le k}\|D^j\varphi\|_{L^p(D)}$ denotes the Sobolev norm on the open unit disk. Let $r>0$ and let $\Phi:\bar D\times B_r(0)\to\mathbb{R}^4$ be smooth with $\Phi(z,0)=u_0(z)$ and $D_v\Phi(z,0)=\mathrm{id}$ for $z\in\bar D$. Assume moreover $\Phi(e^{2\pi it},v)\in e(D)$ for all $t$ and all $v\in T_t$ with $|v|<r$, and let $2<p<\infty$. For a compatible $J$ and a field $\xi$ write $F_J(\xi)(z)=\big(\partial_s+\tilde J(u_\xi)\partial_t\big)u_\xi(z)$ with $u_\xi(z)=\Phi(z,\xi(z))$.
--
--   Then there are $M\in\mathbb{R}$ and $a_0>0$ with the following property. Let $J$ be a smooth compatible complex structure on $\xi$, $0\le a\le a_0$, and let $\xi_n$ ($n\ge0$) be fields smooth on $\bar D$ with $\xi_n(e^{2\pi it})\in T_t$ for all $t$, $\xi_0=0$,
--   $$\|\xi_{n+1}-\xi_n\|_{W^{2,p}(D)}\le a\,2^{-n},$$
--   and such that for each $n$ some $g_n$ smooth on $\bar D$ with $g_n=-F_J(\xi_n)$ on $D$ has $\|g_n\|_{W^{1,p}(D)}\le a\,2^{-n}$. Then there is a field $\xi$ smooth on $\bar D$ with $\xi(e^{2\pi it})\in T_t$ for all $t$, $|\xi(z)|\le Ma$ and $\|D\xi(z)\|\le Ma$ for all $z\in\bar D$, and $F_J(\xi)=0$ on $D$, i.e. $u_\xi$ is $\tilde J$-holomorphic on $D$.
--
--   Role: one of the inputs of `FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto` (holomorphic disks with boundary on $e$ for all $J$ close to $J_0$); it produces an exact holomorphic disk with boundary on $e$ from a sequence of approximate ones.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J$ is `Jtilde H J`, and $u\mapsto\partial_su+\tilde J(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J)`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, and $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`. The Sobolev norm is `DbarRegularity.sobolevNorm k p (ball 0 1)` (values in `ℝ≥0∞`, with Fréchet derivatives `iteratedFDeriv`). The chart is `Φ : ℂ × V 1 → V 1`, smooth on `closedBall 0 1 ×ˢ ball 0 r`, and $D_v\Phi(z,0)$ is `fderiv ℝ (fun v => Φ (z, v)) 0`. $D\xi$ on $\bar D$ is `fderivWithin ℝ ξ (closedBall 0 1)`, and $\tilde J$-holomorphic on $D$ is `JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`; `Φ` is smooth on
`closedBall 0 1 ×ˢ ball 0 r` with `Φ (z, 0) = u₀ z`, derivative in `v` at `0` the identity, and
`Φ (e^{2πit}, v) ∈ e(D)` for `v` tangent to `e` at `c₀ t` with `‖v‖ < r`; and `2 < p < ∞`. There are
`M` and `a₀ > 0` with the following property for every compatible `J` and every `a ≤ a₀`. Let `ξₙ` be
fields smooth on the closed unit disk, tangent to `e` at `c₀ t` at the boundary point `e^{2πit}`, with
`ξ₀ = 0`, `‖ξₙ₊₁ - ξₙ‖_{W^{2,p}(D)} ≤ a 2⁻ⁿ`, and such that `∂̄_{J̃}(z ↦ Φ (z, ξₙ z))` agrees on the
open disk with minus a map smooth on the closed disk of `W^{1,p}(D)` norm at most `a 2⁻ⁿ`. Then there is
a field `ξ` smooth on the closed disk, tangent to `e` along the boundary in the same way, with
`|ξ| ≤ M a` and `‖Dξ‖ ≤ M a` on the closed disk (derivative within the closed disk), such that
`z ↦ Φ (z, ξ z)` is `J̃`-holomorphic on the open disk. -/
theorem exists_holo_chart_section_of_geometric_residuals (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hΦbd : ∀ t, ∀ v ∈ Set.range (fderiv ℝ e (c₀ t)), ‖v‖ < r →
      Φ (ccwLoop 1 t, v) ∈ e '' ball 0 1)
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (M : ℝ) (a₀ : ℝ≥0), 0 < a₀ ∧ ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J →
      ∀ (ξ : ℕ → ℂ → V 1) (a : ℝ≥0), a ≤ a₀ → ξ 0 = 0 →
        (∀ n, ContDiffOn ℝ ∞ (ξ n) (closedBall 0 1)) →
        (∀ n t, ξ n (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
        (∀ n, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ (n + 1) - ξ n) ≤ a * 2⁻¹ ^ n) →
        (∀ n, ∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1,
            g z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ n w)) z = 0) ∧
          DbarRegularity.sobolevNorm 1 p (ball 0 1) g ≤ a * 2⁻¹ ^ n) →
        ∃ ξ' : ℂ → V 1, ContDiffOn ℝ ∞ ξ' (closedBall 0 1) ∧
          (∀ t, ξ' (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ' z‖ ≤ M * a ∧
            ‖fderivWithin ℝ ξ' (closedBall 0 1) z‖ ≤ M * a) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (fun w => Φ (w, ξ' w)) := by
  sorry

end FiniteEnergyPlane
