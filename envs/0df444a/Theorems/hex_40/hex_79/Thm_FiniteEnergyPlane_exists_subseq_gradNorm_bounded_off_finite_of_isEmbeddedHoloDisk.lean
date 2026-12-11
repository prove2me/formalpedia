-- Prove2me | Theorems.hex_40.hex_79.Thm_FiniteEnergyPlane_exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T22:47:53.092965+00:00
-- url     : https://prove2.me/theorems/4079dec2-b4b5-5dd2-8ade-3f34b508495b
-- title:
--   Normalized pseudoholomorphic disks have finitely many singular points with definite energy
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$. Let $P=(x,T)$ be a periodic Reeb orbit and $e$ a special spanning disk for $P$ with singular point $e(z_0)$. Let $K\subset D\setminus\{z_0\}$ be compact. Here $D$ is the closed unit disk and $\mathring D$ the open one. Let $q_1,q_2,q_3$ be distinct points of the unit circle.
--
--   Let $(u_k)$ be embedded $\tilde J$-holomorphic disks whose boundary loops $t\mapsto e(c_k(t))$ lie in $e(K)$ and have winding number $1$ around $e(z_0)$, and have $c_k(0),c_k(\tfrac14),c_k(\tfrac12)$ on the characteristic leaves through $q_1,q_2,q_3$.
--
--   Then there are a subsequence $u_{\varphi(j)}$, a number $\gamma>0$ and a finite set $\Gamma\subset D$ such that
--   1. for every compact $K'\subset D\setminus\Gamma$ there is $M$ with $|\nabla u_{\varphi(j)}(z)|\le M$ for all $j$ and all $z\in K'\cap\mathring D$;
--   2. for every $z\in\Gamma$ and every $\delta>0$, eventually $\int_{\mathring D\cap B_\delta(z)}u_{\varphi(j)}^*d\lambda>\gamma$.
--
--   Here $|\nabla u(z)|=\|D(a\circ u)(z)\|+\|D(\operatorname{pr}\circ u)(z)\|$ at interior points, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$; the $d\lambda$-energy of $u$ on $U$ is $\int_U u^*d\lambda$.
--
--   Role: the singular (bubbling-off) points of a sequence of normalized disks, interior or on the boundary, form a finite set; off it the gradients are locally uniformly bounded up to the boundary, and each singular point keeps a definite amount of $d\lambda$-energy.
--
--   **Formalization Note** $|\nabla u|$ is `gradNorm`, used at points of the open disk only, and the $d\lambda$-energy is `dlambdaEnergy`. The disk data are `IsEmbeddedHoloDisk`, `HasDiskBoundary` and `SameLeaf` of `FiniteEnergyPlane_SpanningDisk`, exactly as in `FiniteEnergyPlane.exists_gradNorm_le_near_boundary`. The unit circle is parametrized as `ccwLoop 1 t` $=e^{2\pi i t}$.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, Theorem 2.1

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Finitely many singular points of a sequence of normalized disks. Let `e` be a special spanning disk,
`K` a compact set of parameters in the closed unit disk not containing `z₀`, and `q₁, q₂, q₃` three
distinct points of the unit circle. Let `u k` be embedded `J̃`-holomorphic disks whose boundary loops
`t ↦ e(c k t)` lie in `e(K)`, wind once around `e z₀`, and meet the characteristic leaves through
`q₁, q₂, q₃` at `c k 0, c k (1/4), c k (1/2)`. There are a subsequence, a number `γ > 0` and a finite set
`Γ` of the closed unit disk such that `|∇(u (φ j))|` is bounded, uniformly in `j`, at the points of the
open disk that lie in any compact subset of the closed disk minus `Γ`, and for every `z ∈ Γ` and
`δ > 0` the `dλ`-energy of `u (φ j)` on the open disk within distance `δ` of `z` eventually exceeds `γ`. -/
theorem exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hc₁ : ∀ k, SameLeaf e (c k 0) q₁)
    (hc₂ : ∀ k, SameLeaf e (c k (1 / 4)) q₂) (hc₃ : ∀ k, SameLeaf e (c k (1 / 2)) q₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ Γ : Finset ℂ,
      (↑Γ : Set ℂ) ⊆ closedBall 0 1 ∧
      (∀ Kc : Set ℂ, IsCompact Kc → Kc ⊆ closedBall 0 1 \ ↑Γ →
        ∃ M : ℝ, ∀ j, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u (φ j)) z ≤ M) ∧
      ∀ z ∈ Γ, ∀ δ > 0, ∀ᶠ j in atTop,
        ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball z δ) (u (φ j)) := by
  sorry

end FiniteEnergyPlane
