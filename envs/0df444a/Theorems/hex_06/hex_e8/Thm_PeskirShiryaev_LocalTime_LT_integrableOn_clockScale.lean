-- Prove2me | Theorems.hex_06.hex_e8.Thm_PeskirShiryaev_LocalTime_LT_integrableOn_clockScale
-- name    : PeskirShiryaev.LocalTime.LT.integrableOn_clockScale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:43.352828+00:00
-- url     : https://prove2.me/theorems/06e8b640-2112-4657-b902-ab6230fbedb2
-- title:
--   Integrability against a scaled clock
-- statement:
--   An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   If $H(\omega)$ is integrable on $(0,t]$ with respect to $dK(\omega)$, then it is integrable there with respect to $d(aK)(\omega)$ for every constant $a\ge0$.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.integrableOn_clockScale {Ω : Type*} [MeasurableSpace Ω]
    {a : ℝ≥0} {K : IncreasingClock Ω} {H : ℝ≥0 → Ω → ℝ}
    {ω : Ω} {t : ℝ≥0}
    (h : IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K.path ω).measure) :
    IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ))
      ((clockScale a K).path ω).measure := by sorry
