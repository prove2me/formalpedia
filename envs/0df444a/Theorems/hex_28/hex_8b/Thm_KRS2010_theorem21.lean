-- Prove2me | Theorems.hex_28.hex_8b.Thm_KRS2010_theorem21
-- name    : KRS2010.theorem21
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:32:16.606962+00:00
-- url     : https://prove2.me/theorems/288b28dd-b1d7-53da-90b3-a5252925e83a
-- title:
--   Theorem 2.1: tilted scale concavity and convexity of the derivative
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. Fix $q\ge0$ and its $q$-scale function $W$. Write $b=\Phi(q)$ for the largest nonnegative root of $\psi(b)=q$, $g(x)=e^{-bx}W(x)$ and $T(x)=\int_x^\infty\pi(y)\,dy$. Suppose $T$ is log-convex. Then $g$ is concave on $(0,\infty)$. If $b=q=0$, $W'$ is convex on $(0,\infty)$ and $W\in C^2(0,\infty)$ when $\sigma>0$. If $b>0$ or $q>0$, and $\pi$ is additionally log-convex, then $T$ is log-convex, $g'$ is nonincreasing and convex, the greatest minimiser $a^*$ of the extended scale derivative on $[0,\infty)$ exists, $W\in C^1(0,\infty)$, both $W$ and $W'$ are strictly convex on $(a^*,\infty)$, and $\sigma>0$ implies $W\in C^2(0,\infty)$.
-- source:
--   Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf p. 552, Theorem 2.1: tilted scale concavity and convexity of the derivative.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KRS2010.theorem21
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (b : ℝ) (hb : KRS2010.root X.ψ q b)
    (htail : KRS2010.LogConvexPositive (KRS2010.tail π)) :
    ConcaveOn ℝ (Ioi 0) (KRS2010.tilted W b) ∧
      (b = 0 → q = 0 → ConvexOn ℝ (Ioi 0) (deriv W) ∧
        (0 < X.σ → ContDiffOn ℝ 2 W (Ioi 0))) ∧
      ((0 < b ∨ 0 < q) → KRS2010.LogConvexPositive π →
        KRS2010.LogConvexPositive (KRS2010.tail π) ∧
        AntitoneOn (deriv (KRS2010.tilted W b)) (Ioi 0) ∧
        ConvexOn ℝ (Ioi 0) (deriv (KRS2010.tilted W b)) ∧
        IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧
      ContDiffOn ℝ 1 W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) W ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) (deriv W) ∧
      (0 < X.σ → ContDiffOn ℝ 2 W (Ioi 0))) := by sorry
