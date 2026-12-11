-- Prove2me | Theorems.hex_18.hex_09.Thm_FiniteEnergyPlane_exists_lintegral_norm_fderiv_sq_lt_top_local_boundary_puncture
-- name    : FiniteEnergyPlane.exists_lintegral_norm_fderiv_sq_lt_top_local_boundary_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T15:18:29.350726+00:00
-- url     : https://prove2.me/theorems/18092108-b82b-5da7-811f-ebaf2f1d0dc4
-- title:
--   Finite Dirichlet energy near a boundary puncture from hypotheses near the puncture only
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$. Let $e:\mathbb{C}\to\mathbb{R}^4$ be smooth and embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho(0)$ be a compact set of parameters at which the characteristic field of $e$ does not vanish. Let $D$ be the closed unit disk, $\mathring D$ the open one, and $r>0$.
--
--   Let $u$ be smooth and nonvanishing on $(D\cap B_r(1))\setminus\{1\}$, $\tilde J$-holomorphic on $\mathring D\cap B_r(1)$ with finite Hofer energy $E(u;\mathring D\cap B_r(1))<\infty$, and mapping $(\partial D\cap B_r(1))\setminus\{1\}$ into $e(K)$. Assume moreover that there are $s>0$ and $C$ with $|z-1|\,|\nabla u(z)|\le C$ for all $z\in\mathring D$ with $|z-1|<s$.
--
--   Then there is $s>0$ with $\int_{\mathring D\cap B_s(1)}\|Du\|^2<\infty$.
--
--   Here $|\nabla u(z)|=\|D(a\circ u)(z)\|+\|D(\operatorname{pr}\circ u)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: the local form of `FiniteEnergyPlane.exists_lintegral_norm_fderiv_sq_lt_top_boundary_puncture`, with no hypothesis away from the boundary point $1$.
--
--   **Formalization Note** Same conventions as `FiniteEnergyPlane.exists_extension_boundary_puncture` (`IsEmbeddedDisk`, `charField`, `energy`, `Jtilde`, `gradNorm`), with every hypothesis restricted to `ball 1 r`: $(D\cap B_r(1))\setminus\{1\}$ is `(closedBall 0 1 ∩ ball 1 r) \ {1}`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 32 (local form)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Finite Dirichlet energy near a boundary puncture, local form. Let `e` embed a disk of radius `ρ > 1` into `S`, let `K ⊆ ball 0 ρ` be a compact set of parameters at
which the characteristic field of `e` does not vanish, and let `r > 0`. Let `u` be smooth and nonvanishing on
`(D ∩ B_r(1)) \ {1}` (`D` the closed unit disk), `J̃`-holomorphic with finite Hofer energy on the open disk
within distance `r` of `1`, and mapping the unit circle within distance `r` of `1`, minus `1`, into `e(K)`.
Assume moreover that `|z - 1| · |∇u(z)|` is bounded for interior `z` near `1`.
Then `∫ |Du|²` is finite on the open disk near `1`. -/
theorem exists_lintegral_norm_fderiv_sq_lt_top_local_boundary_puncture (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ∫⁻ z in ball 0 1 ∩ ball 1 s, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤ := by
  sorry

end FiniteEnergyPlane
