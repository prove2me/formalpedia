-- Prove2me | Theorems.hex_14.hex_36.Thm_LoeffenRenaud2010_theorem11
-- name    : LoeffenRenaud2010.theorem11
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:05:28.590024+00:00
-- url     : https://prove2.me/theorems/1436f267-ebf3-5e8b-9612-732916b799cf
-- title:
--   Theorem 1.1: barrier or immediate-liquidation optimality
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume its filtration is right-continuous and complete at time zero. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Let $S\in\mathbb R$ and $0<K\le1$. Assume the tail $T(x)=\nu((-\infty,-x))$ is log-convex on $(0,\infty)$, allowing the identically zero tail. For ordinary admissible strategies, the dividend process is adapted, nondecreasing, left-continuous and initially zero. Right-jump payments cannot exceed reserves before ruin or at time zero; no dividend is paid at a strictly positive ruin time. Ruin is the first time the controlled surplus is strictly negative, interpreted as an infimum. The terminal reserve is the post-payment reserve at finite ruin. The value is expected discounted dividends on $[0,\tau)\cup\{0\}$ plus the discounted terminal payoff $S+KU_\tau$, zero terminal payoff at infinite ruin, in the extended reals. A separate immediate liquidation action pays $x+S$ at initial reserve $x\ge0$. The optimal value is the supremum over ordinary admissible strategies and this action. In the finite-mean case put $m=\psi'(0+)$. Define $\overline W(x)=\int_0^x W(y)\,dy$, $A(x)=K(1-mW(x)+q\overline W(x))+SqW(x)$, $F(x)=(1-A(x))/d(x)$ with $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Division by $+\infty$ is zero. Let $B=\{b\ge0:F(b)\ge F(x)\text{ for every }x\ge0\}$ and $b^*=\sup B$ in the reals. Then: (i) If the large-jump first moment is finite and either $\sigma>0$, the jump intensity is infinite, or the jump intensity is finite with bounded-variation premium rate $c\ge K\int_{(-\infty,0)}(-y)\nu(dy)+Sq$, $b^*$ is the greatest element of $B$, and the barrier at $b^*$ is admissible and optimal for every $x\ge0$. (ii) If the first moment is finite, $\sigma=0$, the jump intensity is finite and $c<K\int_{(-\infty,0)}(-y)\nu(dy)+Sq$, immediate liquidation is optimal for every $x\ge0$. (iii) If the large-jump first moment is infinite, immediate liquidation is optimal for every $x\ge0$.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 4–5, 19–20. The immediate liquidation action is explicitly included, as in Section 1.3. The finite-mean barrier is specified by the candidate from Section 4.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.theorem11
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν)) :
    (LoeffenRenaud2010.finiteMean X.ν →
      (0 < X.σ ∨ X.ν (Iio (0 : ℝ)) = ⊤ ∨
        (X.ν (Iio (0 : ℝ)) < ⊤ ∧
          K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q ≤ X.drift)) →
      IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K) ∧
        LoeffenRenaud2010.barrierOptimal X q S K (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K)) ∧
    (LoeffenRenaud2010.finiteMean X.ν → X.σ = 0 →
      X.ν (Iio (0 : ℝ)) < ⊤ →
      X.drift < K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q →
      LoeffenRenaud2010.runOptimal X q S K) ∧
    (¬ LoeffenRenaud2010.finiteMean X.ν → LoeffenRenaud2010.runOptimal X q S K) := by sorry
