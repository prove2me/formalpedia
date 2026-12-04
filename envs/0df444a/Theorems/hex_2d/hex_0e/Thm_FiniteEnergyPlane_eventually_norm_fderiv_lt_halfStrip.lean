-- Prove2me | Theorems.hex_2d.hex_0e.Thm_FiniteEnergyPlane_eventually_norm_fderiv_lt_halfStrip
-- name    : FiniteEnergyPlane.eventually_norm_fderiv_lt_halfStrip
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T12:23:57.168865+00:00
-- url     : https://prove2.me/theorems/2d0ec701-68e0-5430-90f8-ca2e3dbffb24
-- title:
--   Decay of the derivative along the end of a pseudoholomorphic half-strip with edges on a totally real disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact form $\lambda$ and contact planes $\xi$, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the associated almost complex structure on $\mathbb{R}^4\setminus\{0\}=\mathbb{R}\times S$. Let $e$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero. For a map $v$ we write $|\nabla v|=|D(a\circ v)|+|D(\operatorname{pr}\circ v)|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Write $\Sigma=\{z\in\mathbb{C}: 0\le\operatorname{Im}z\le\pi\}$ for the closed strip and $\mathring\Sigma$ for the open one.
--
--   Let $s_0\in\mathbb{R}$ and let $v$ be smooth and nonvanishing on the closed half-strip $\{z\in\Sigma:\operatorname{Re}z<s_0\}$, $\tilde J$-holomorphic on its interior $\Sigma_0=\{z\in\mathring\Sigma:\operatorname{Re}z<s_0\}$, with
--   $$v(x)\in e(K),\qquad v(x+i\pi)\in e(K)\qquad(x<s_0),$$
--   $$\int_{\Sigma_0}v^*d\lambda<\infty,\qquad |\nabla v|\le C\ \text{ on }\Sigma_0 .$$
--   Then $\|Dv(z)\|\to0$ as $\operatorname{Re}z\to-\infty$ with $z\in\mathring\Sigma$: for every $\varepsilon>0$ there is $s_1$ such that $\|Dv(z)\|<\varepsilon$ whenever $0<\operatorname{Im}z<\pi$ and $\operatorname{Re}z<s_1$.
--
--   Role: the derivative of a finite-energy pseudoholomorphic disk decays at a boundary puncture, stated in strip coordinates around the puncture (Hofer 1993, Theorem 32).
--
--   **Formalization Note** $\|Dv(z)\|$ is the operator norm `‖fderiv ℝ v z‖` of the derivative as a map into $\mathbb{R}^4$; $|\nabla v|$ is `gradNorm H v`; $\int v^*d\lambda$ is `dlambdaEnergy H`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Decay of the derivative along the end of a `J̃`-holomorphic half-strip with both edges on
`e(K)`. Let `e` embed the disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with no
zero of the characteristic field of `e`. Let `v` be smooth and nonvanishing on the closed
half-strip `{0 ≤ Im z ≤ π, Re z < s₀}`, `J̃`-holomorphic on its interior, with both edges mapped
into `e(K)`, finite `dλ`-energy and `|∇v| ≤ C` on the interior. Then `‖Dv(z)‖ → 0` as `Re z → -∞`
in the open strip. -/
theorem eventually_norm_fderiv_lt_halfStrip (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℂ → V 1) (s₀ : ℝ)
    (hv : ContDiffOn ℝ ∞ v {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < s₀})
    (hv₀ : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < s₀ → v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} v)
    (hb : ∀ x : ℝ, x < s₀ → v x ∈ e '' K ∧ v (x + π * Complex.I) ∈ e '' K)
    (hE : dlambdaEnergy H {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} v < ⊤) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → z.im < π → z.re < s₀ → gradNorm H v z ≤ C) :
    ∀ ε > 0, ∃ s₁ : ℝ, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < s₁ → ‖fderiv ℝ v z‖ < ε := by
  sorry

end FiniteEnergyPlane
