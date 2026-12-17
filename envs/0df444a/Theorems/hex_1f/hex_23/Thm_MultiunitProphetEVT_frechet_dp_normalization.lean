-- Prove2me | Theorems.hex_1f.hex_23.Thm_MultiunitProphetEVT_frechet_dp_normalization
-- name    : MultiunitProphetEVT.frechet_dp_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:59:15.523708+00:00
-- url     : https://prove2.me/theorems/1f2329c8-2253-5ac0-bdb0-63859fe088e1
-- title:
--   Fréchet domain: smooth normalization $\tilde U\sim U$ with the DP tail limit $nR(\tilde U(n-1)y)/\tilde U(n)\to\frac{\gamma}{1-\gamma}y^{-(1-\gamma)/\gamma}$
-- statement:
--   Let $F$ satisfy the extreme value condition with index $\gamma\in(0,1)$. Let $U(t)=F^{\leftarrow}(1-1/t)$ and $R(t)=\int_t^\infty\bar F(u)\,du$. Then there is a positive sequence $(\tilde U(n))_{n\ge0}$ such that, as $n\to\infty$:
--
--   1. $\tilde U(n)/U(n)\to1$;
--   2. $n\big(1-\tilde U(n-1)/\tilde U(n)\big)\to\gamma$, that is, $\tilde U(n-1)/\tilde U(n)=1-\gamma/n+o(1/n)$;
--   3. for every $y>0$,
--   $$\frac{n\,R\big(\tilde U(n-1)\,y\big)}{\tilde U(n)}\longrightarrow\frac{\gamma}{1-\gamma}\,y^{-(1-\gamma)/\gamma}.$$
--
--   Items 1–2 are the smooth normalization (60) used in the proof of Lemma C.1. Item 3 is the tail limit (12)/(58) used in the proof of Proposition 6.3, written along the normalization $\tilde U$ (with argument $\tilde U(n-1)y$) in which the dynamic-programming recursion (61) is expressed. Together they are the analytic input for the asymptotics of $V^{dp}(n,k)/U(n)$ in the Fréchet regime.
--
--   **Formalization Note.** The convergence in item 3 is stated pointwise in $y$. The tail integral $R(t)$ is `∫ u in Ioi t, tailF μ u`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proof of Proposition 6.3, p. 13 (PDF 13), eq. (12): 'nR(U(n)y)/U(n) → γ/(1−γ) y^{−(1−γ)/γ}'; Lemma C.1 proof, p. A14 (PDF 33), eq. (60): 'Ũ(n−1)/Ũ(n) = 1 − γ/n + o(1/n)' and eq. (61).

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem frechet_dp_normalization (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ V : ℕ → ℝ, (∀ n : ℕ, 0 < V n) ∧
      Tendsto (fun n : ℕ => V n / U μ n) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - V (n - 1) / V n)) atTop (nhds γ) ∧
      ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * (∫ u in Ioi (V (n - 1) * y), tailF μ u) /
        V n) atTop (nhds (γ / (1 - γ) * y ^ (-((1 - γ) / γ)))) := by sorry

end MultiunitProphetEVT
