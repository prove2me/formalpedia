-- Prove2me | Theorems.hex_41.hex_81.Thm_MultiunitProphetEVT_dp_ratio_gamma_one
-- name    : MultiunitProphetEVT.dp_ratio_gamma_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:34:46.876092+00:00
-- url     : https://prove2.me/theorems/41811b7a-adc8-5781-ac39-b30f1815c92f
-- title:
--   Theorem 3.1 at $\gamma=1$ with finite mean: $ACR_k(F)=1$
-- statement:
--   Let $F$ be a distribution on $[0,\infty)$ with finite mean in the max-domain of attraction $D_1$. Then for every $k\ge1$
--
--   $$\lim_{n\to\infty}\frac{V^{dp}(n,k)}{\mu_{n,k}}=1,$$
--
--   where $V^{dp}(n,k)$ is the optimal online value (DP equation (4)) and $\mu_{n,k}=E[X_{n:n}+\dots+X_{n-k+1:n}]$ is the prophet value.
--
--   This is the "otherwise" clause of Theorem 3.1 at the boundary index $\gamma=1$. The paper excludes this case on the grounds that $\gamma\ge1$ forces an infinite mean, but finite-mean laws with $\gamma=1$ exist, e.g. $\bar F(x)=1/(x\log^2x)$. For such laws both values are dominated by rare very large rewards, $V^{dp}(n,k)\sim\mu_{n,k}\sim n\int_{U(n)}^\infty\bar F$, and the ratio tends to $1$.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Theorem 3.1, p. 6 (PDF 6), 'otherwise' clause at γ = 1 (case left open by the paper's remark on p. 5; mission correction).

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem dp_ratio_gamma_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 1))
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => dpVal μ n k / prophetVal μ n k) atTop (nhds 1) := by sorry

end MultiunitProphetEVT
