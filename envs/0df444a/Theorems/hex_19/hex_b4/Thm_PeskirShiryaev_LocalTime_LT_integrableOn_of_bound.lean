-- Prove2me | Theorems.hex_19.hex_b4.Thm_PeskirShiryaev_LocalTime_LT_integrableOn_of_bound
-- name    : PeskirShiryaev.LocalTime.LT.integrableOn_of_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:05.261142+00:00
-- url     : https://prove2.me/theorems/19b48114-9db5-5f6b-880f-2b8542290931
-- title:
--   Locally bounded integrands are locally integrable
-- statement:
--   An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   Fix $\omega$. If $s\mapsto H_s(\omega)$ is measurable and $|H_t(\omega)|\le B_t(\omega)$ for all $t$, where $t\mapsto B_t(\omega)$ is continuous, then $H(\omega)$ is integrable on every $(0,t]$ with respect to $dK(\omega)$, for every increasing clock $K$.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.integrableOn_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {K : IncreasingClock Ω} {H B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hHm : Measurable (fun s : ℝ => H s.toNNReal ω)) (hB : Continuous (fun t => B t ω))
    (hHB : ∀ t, |H t ω| ≤ B t ω) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure := by sorry
