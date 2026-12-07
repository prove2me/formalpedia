-- Prove2me | Theorems.hex_19.hex_63.Thm_FiniteEnergyPlane_exists_subseq_tendsto_linearization_kernel
-- name    : FiniteEnergyPlane.exists_subseq_tendsto_linearization_kernel
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T17:50:05.10562+00:00
-- url     : https://prove2.me/theorems/19634dd2-0a07-5a47-a918-d19fc85b5174
-- title:
--   Bounded fields with vanishing linearized Cauchy-Riemann image converge, along a subsequence, to a kernel element
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Write $T_t=De(c_0(t))\,\mathbb{R}^2$ for the tangent plane of $e$ at $c_0(t)$.
--
--   For a vector field $\eta:\bar D\to\mathbb{R}^4$ put $L\eta(z)=\frac{d}{d\tau}\big|_{\tau=0}\big(\partial_s+\tilde J_0(u_0+\tau\eta)\partial_t\big)(u_0+\tau\eta)(z)$ for $z\in D$, the linearization at $u_0$ of the Cauchy–Riemann operator of $\tilde J_0$. $\|\varphi\|_{W^{k,p}(D)}=\sum_{j\le k}\|D^j\varphi\|_{L^p(D)}$ denotes the Sobolev norm on the open unit disk. Let $2<p<\infty$.
--
--   Let $\xi_n$ ($n\in\mathbb{N}$) be smooth on $\bar D$ with $\xi_n(e^{2\pi it})\in T_t$ for all $t$ and $\|\xi_n\|_{W^{2,p}(D)}\le B$ for some constant $B$, and let $g_n$ be smooth on $\bar D$ with $L\xi_n=g_n$ on $D$ and $\|g_n\|_{W^{1,p}(D)}\to0$. Then there are a subsequence $\xi_{\varphi(n)}$ and a field $\kappa$ smooth on $\bar D$ with $\kappa(e^{2\pi it})\in T_t$ for all $t$ and $L\kappa=0$ on $D$ such that
--   $$\|\xi_{\varphi(n)}-\kappa\|_{W^{2,p}(D)}\to0.$$
--
--   Role: one of the inputs of `FiniteEnergyPlane.exists_linearization_rightInverse_sobolevNorm_le` (uniform bounds for solutions of the linearized Cauchy–Riemann equation at an embedded holomorphic disk); it describes the bounded sequences of fields along which $L$ tends to zero.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J$ is `Jtilde H J`, and $u\mapsto\partial_su+\tilde J(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J)`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. Smoothness on $\bar D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, and $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`. The Sobolev norm is `DbarRegularity.sobolevNorm k p (ball 0 1)` (values in `ℝ≥0∞`, with Fréchet derivatives `iteratedFDeriv`). The subsequence is given by a strictly monotone `φ : ℕ → ℕ`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Setting as in
`FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`, and `2 < p < ∞`. Write
`L ξ = d/dτ|₀ (∂ₛ + J̃₀ ∂ₜ)(u₀ + τ ξ)`. Let `ξ n` be smooth on the closed unit disk, tangent to `e` at
`c₀ t` at the boundary point `e^{2πit}`, with `‖ξ n‖_{W^{2,p}(D)}` bounded, and let `L (ξ n) = g n` on the
open disk with `g n` smooth on the closed disk and `‖g n‖_{W^{1,p}(D)} → 0`. Then a subsequence of
`ξ n` converges in `W^{2,p}(D)` to some `κ` smooth on the closed disk, tangent to `e` at the boundary,
with `L κ = 0` on the open disk. -/
theorem exists_subseq_tendsto_linearization_kernel (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤)
    (ξ g : ℕ → ℂ → V 1) (B : ℝ≥0)
    (hξ : ∀ n, ContDiffOn ℝ ∞ (ξ n) (closedBall 0 1))
    (hξb : ∀ n t, ξ n (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξB : ∀ n, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ n) ≤ B)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) (closedBall 0 1))
    (hL : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ n) z) 0 = g n z)
    (hg0 : Tendsto (fun n => DbarRegularity.sobolevNorm 1 p (ball 0 1) (g n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) ∧
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • κ) z) 0 = 0) ∧
      Tendsto (fun n => DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ (φ n) - κ)) atTop (𝓝 0) := by
  sorry

end FiniteEnergyPlane
