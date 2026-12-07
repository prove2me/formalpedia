-- Prove2me | Theorems.hex_0b.hex_98.Thm_FiniteEnergyPlane_exists_boundary_chart_inverse_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.exists_boundary_chart_inverse_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-07T17:55:36.544578+00:00
-- url     : https://prove2.me/theorems/0b98dbf5-a81e-5f54-a044-2f996f7e9bb9
-- title:
--   Every map C¹-close to an embedded holomorphic disk with boundary on e is a small tangent section in a boundary chart
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and let $e$ embed the disk of radius $\rho>1$ into $S$ with exactly one characteristic zero $z_0$ on $B_\rho$, positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk whose boundary loop is $t\mapsto e(c_0(t))$ with $c_0$ in the open unit disk and $c_0-z_0$ of winding number $1$. Write $\bar D$ for the closed unit disk.
--
--   Then there are $r>0$, $K\ge0$, $\delta_0>0$ with $K\delta_0<r$ and a map $\Phi:\mathbb{C}\times\mathbb{R}^4\to\mathbb{R}^4$, smooth on $\bar D\times B_r$, such that
--   1. $\Phi(z,0)=u_0(z)$ and $D_v\Phi(z,0)=\mathrm{id}$ for $z\in\bar D$;
--   2. $|\Phi(z,v')-\Phi(z,v)-(v'-v)|\le K(|v|+|v'|)\,|v'-v|$ for $z\in\bar D$ and $v,v'\in B_r$;
--   3. if $0\le\delta\le\delta_0$ and $w$ is smooth on $\bar D$ with $w(e^{2\pi it})\in e(B_1)$ for all $t$ and $|w-u_0|\le\delta$, $\|Dw-Du_0\|\le\delta$ on $\bar D$ (derivatives within $\bar D$), then there is $\xi$ smooth on $\bar D$ with $\xi(e^{2\pi it})$ tangent to $e$ at $c_0(t)$ for every $t$, $w(z)=\Phi(z,\xi(z))$ on $\bar D$, and $|\xi|\le K\delta$, $\|D\xi\|\le K\delta$ on $\bar D$.
--
--   Role: a two-sided chart around $u_0$ for maps with boundary on $e$: every map $C^1$-close to $u_0$ with boundary on $e$ is the image of a small section that satisfies the linear (tangent) boundary condition. Complements `FiniteEnergyPlane.exists_boundary_chart_of_isEmbeddedHoloDisk`; used for local uniqueness of embedded holomorphic disks (Hofer 1993, Theorem 18).
--
--   **Formalization Note** Same hypotheses as `FiniteEnergyPlane.exists_boundary_chart_of_isEmbeddedHoloDisk`. Smoothness is `ContDiffOn ℝ ∞ Φ (closedBall 0 1 ×ˢ ball 0 r)`; $D_v\Phi(z,0)$ is `fderiv ℝ (fun v => Φ (z, v)) 0`. The boundary hypothesis on $w$ is `∀ t, w (ccwLoop 1 t) ∈ e '' ball 0 1` and tangency is `ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))`. Derivatives of $w$, $u_0$, $\xi$ are `fderivWithin ℝ · (closedBall 0 1)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3. Setting as in `FiniteEnergyPlane.exists_boundary_chart_of_isEmbeddedHoloDisk`.
There is a smooth family of local charts `v ↦ Φ (z, v)` around `u₀ z`, `z` in the closed unit disk and
`v` in the ball of radius `r`, with `Φ (z, 0) = u₀ z`, derivative in `v` at `0` the identity, and
`‖Φ (z, v') - Φ (z, v) - (v' - v)‖ ≤ K (‖v‖ + ‖v'‖) ‖v' - v‖`, which represents every nearby disk with
boundary on `e`: if `w` is smooth on the closed unit disk, its boundary loop lies in `e` of the open unit
disk, and `w` is `δ`-close to `u₀` in `C¹` on the closed disk with `δ ≤ δ₀`, then `w = Φ (·, ξ)` on the
closed disk for some `ξ` smooth on the closed disk, tangent to `e` at `c₀ t` at the boundary point
`e^{2πit}`, with `‖ξ‖ ≤ K δ` and `‖Dξ‖ ≤ K δ` there (derivatives within the closed disk); and `K δ₀ < r`. -/
theorem exists_boundary_chart_inverse_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ (r K δ₀ : ℝ) (Φ : ℂ × V 1 → V 1), 0 < r ∧ 0 ≤ K ∧ 0 < δ₀ ∧ K * δ₀ < r ∧
      ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
        fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v ∈ ball (0 : V 1) r, ∀ v' ∈ ball (0 : V 1) r,
        ‖Φ (z, v') - Φ (z, v) - (v' - v)‖ ≤ K * (‖v‖ + ‖v'‖) * ‖v' - v‖) ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ w : ℂ → V 1, ContDiffOn ℝ ∞ w (closedBall 0 1) →
        (∀ t, w (ccwLoop 1 t) ∈ e '' ball 0 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u₀ z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ) →
        ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
          (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, w z = Φ (z, ξ z) ∧ ‖ξ z‖ ≤ K * δ ∧
            ‖fderivWithin ℝ ξ (closedBall 0 1) z‖ ≤ K * δ := by
  sorry

end FiniteEnergyPlane
