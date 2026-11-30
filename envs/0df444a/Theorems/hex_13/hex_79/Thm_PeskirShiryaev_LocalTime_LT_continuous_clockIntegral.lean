-- Prove2me | Theorems.hex_13.hex_79.Thm_PeskirShiryaev_LocalTime_LT_continuous_clockIntegral
-- name    : PeskirShiryaev.LocalTime.LT.continuous_clockIntegral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:52.399984+00:00
-- url     : https://prove2.me/theorems/13794e34-cbcd-4820-8885-72a4de5e7799
-- title:
--   Continuity of clock integrals in the upper limit
-- statement:
--   An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   Fix $\omega$ and suppose $H(\omega)$ is integrable on every $(0,t]$ with respect to $dK(\omega)$. Then
--
--   $$
--   t\longmapsto\int_{(0,t]}H_s(\omega)\,dK_s(\omega)
--   $$
--
--   is continuous on $[0,\infty)$. (Clock measures have no atoms because clocks are continuous.)
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.continuous_clockIntegral {Ω : Type*} [MeasurableSpace Ω]
    {K : IncreasingClock Ω} {H : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hint : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure) :
    Continuous (fun t => clockIntegral K H t ω) := by sorry
