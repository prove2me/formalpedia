-- Prove2me | Theorems.hex_23.hex_e7.Thm_IdentityTesting39_ExactRadius_sec9_eq_20_normalization_closeness
-- name    : IdentityTesting39.ExactRadius.sec9_eq_20_normalization_closeness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:14.369619+00:00
-- url     : https://prove2.me/theorems/23e7391d-3591-5115-9f7d-5f19729b2f2d
-- title:
--   Normalization changes the sample mixture little (display (20))
-- statement:
--   Throughout, $q$ is a reference vector on a finite label set $\iota$, and a prepared two-point family $(\ell_i,u_i,\pi_i)$ describes independent scalar laws $U_i$ with $\mathbb P(U_i=\ell_i)=\pi_i$, $\mathbb P(U_i=u_i)=1-\pi_i$, mean $r_i=\pi_i\ell_i+(1-\pi_i)u_i$ and expected squared displacement $w_i=\mathbb E(U_i-q_i)^2$ (see the definition `IdentityTesting39_ExactRadius_Sec9Prior`). The costs are $T_q(r)=(r-q)^2/(r+q)$ and $\Phi_q(w)=w^2/(q^2+w)$.
--
--   Let $q$ be a probability vector, $\varepsilon>0$, $n\ge0$, and let $(\ell_i,u_i,\pi_i)$ be a prepared two-point family. Let $P_U$ be the Poisson-$n$ observation law of the independent draw $U$, and $P_p$ that of the normalized vector $p$ of (18). With $Z=\sum_iU_i$ and $G$ the good event,
--
--   $$\operatorname{TV}(P_p,P_U)\le\mathbb P(G^c)+2\sqrt{\frac{2n\,\mathbb E(Z-1)^2}{\varepsilon}}.$$
--
--   For each draw the product Poisson laws are compared through the Poisson Hellinger bound, charging one unit outside $G$, and the comparisons are averaged using Cauchy–Schwarz.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §9.2, display (20) (printed p.13, PDF p.14)

import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §9.2, display (20) (printed p.13 / PDF p.14): normalization changes the sample mixture by
at most P(Gᶜ) plus a Hellinger term. -/
theorem sec9_eq_20_normalization_closeness {ι : Type} [Fintype ι] (q : ι → ℝ) (ε : ℝ)
    (ℓ u π : ι → ℝ) (n : ℝ) (hq : ProbabilityVector q) (hprep : PreparedLaws q ε ℓ u π)
    (hε : 0 < ε) (hn : 0 ≤ n) :
    MarkovChainCLT.tvDist
      (poissonMixture n (Measure.map (fun s => deficitNormalization q ε (twoPointDraw ℓ u s))
        (bernoulliProduct π)))
      (poissonMixture n (Measure.map (twoPointDraw ℓ u) (bernoulliProduct π))) ≤
    (bernoulliProduct π {s | ¬ GoodNormalization q ε (twoPointDraw ℓ u s)}).toReal +
      2 * Real.sqrt (2 * n * (∫ s, (∑ i, twoPointDraw ℓ u s i - 1)^2 ∂bernoulliProduct π) / ε) := by
  sorry

end IdentityTesting39.ExactRadius
