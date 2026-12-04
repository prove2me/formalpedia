-- Prove2me | Theorems.hex_25.hex_7c.Thm_FiniteEnergyPlane_exists_subseq_bound_iteratedFDerivWithin_halfBall_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_subseq_bound_iteratedFDerivWithin_halfBall_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T19:12:37.527496+00:00
-- url     : https://prove2.me/theorems/257cb5d2-1c8c-5ab8-8d41-4cd93e44d220
-- title:
--   Uniform derivative bounds near a boundary point, along a subsequence, for pseudoholomorphic half-disks with boundary on a surface transverse to the Reeb field
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero.
--
--   Let $R_k\to\infty$, and for each $k$ let $v_k$ be smooth and nonvanishing on the closed half-disk $\{\operatorname{Im}z\ge0,\ |z|<R_k\}$ and $\tilde J$-holomorphic on its interior, with
--   $$v_k(x)\in e(K)\ \ (x\in\mathbb{R},\ |x|<R_k),\qquad |\nabla v_k|\le 2\ \text{ on the interior}.$$
--   Then for every real $x_0$ there are a strictly increasing $\psi:\mathbb{N}\to\mathbb{N}$ and $\delta>0$ such that for every $m\ge0$ there is $M$ with
--   $$\|D^m v_{\psi(j)}(z)\|\le M\qquad (\operatorname{Im}z\ge0,\ |z-x_0|<\delta)$$
--   for all sufficiently large $j$, the derivatives being taken within the closed upper half-plane $\overline{\mathbb{H}}$.
--
--   Here $|\nabla v(z)|=\|D(a\circ v)(z)\|+\|D(\operatorname{pr}\circ v)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: boundary part of uniform higher-derivative bounds, up to the real axis, for $\tilde J$-holomorphic half-disks with bounded gradient and boundary on a surface transverse to the Reeb field.
--
--   **Formalization Note** $|\nabla v|$ is `gradNorm H v`, used at interior points only. Derivatives are `iteratedFDerivWithin ℝ m (v (ψ j)) {z | 0 ≤ z.im}`, and "for all sufficiently large $j$" is `∀ᶠ j in atTop`.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform local `C^m` bounds at boundary points, along a subsequence, for `J̃`-holomorphic half-disks with
boundary on `e(K)`. Let `e` embed the disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with no
zero of the characteristic field of `e`. Let `R k → ∞` and let `v k` be `C^∞` and nonvanishing on the closed
half-disk `{0 ≤ Im z, |z| < R k}`, `J̃`-holomorphic on its interior, with real boundary points mapped into
`e(K)` and `|∇v k| ≤ 2` on the interior. Then for every real `x₀` there are a subsequence `v (ψ j)` and a
radius `δ > 0` such that, for each `m`, the `m`-th derivative of `v (ψ j)` within the closed upper half-plane
is bounded on the half-ball `{0 ≤ Im z, |z - x₀| < δ}` uniformly in all sufficiently large `j`. -/
theorem exists_subseq_bound_iteratedFDerivWithin_halfBall_of_gradNorm_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (x₀ : ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ δ > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ j in atTop, ∀ z : ℂ, 0 ≤ z.im →
      ‖z - x₀‖ < δ → ‖iteratedFDerivWithin ℝ m (v (ψ j)) {z : ℂ | 0 ≤ z.im} z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
