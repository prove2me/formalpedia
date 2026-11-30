-- Prove2me | Theorems.hex_01.hex_f6.Thm_PeskirShiryaev_LocalTime_LT_clockIntegral_clockAdd
-- name    : PeskirShiryaev.LocalTime.LT.clockIntegral_clockAdd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:54.357935+00:00
-- url     : https://prove2.me/theorems/01f699f6-f9ae-47a2-85d6-bdfbcffb2f6a
-- title:
--   Integral against a sum of clocks
-- statement:
--   An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   For increasing clocks $K_1,K_2$, a process $H$, a sample point $\omega$ and $t\ge0$ such that $H(\omega)$ is integrable on $(0,t]$ against both $dK_1(\omega)$ and $dK_2(\omega)$,
--
--   $$
--   \int_{(0,t]}H\,d(K_1+K_2)=\int_{(0,t]}H\,dK_1+\int_{(0,t]}H\,dK_2 .
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.clockIntegral_clockAdd {Ω : Type*} [MeasurableSpace Ω]
    {K₁ K₂ : IncreasingClock Ω} {H : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {t : ℝ≥0}
    (h₁ : IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₁.path ω).measure)
    (h₂ : IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Ioc 0 (t : ℝ)) (K₂.path ω).measure) :
    clockIntegral (clockAdd K₁ K₂) H t ω = clockIntegral K₁ H t ω + clockIntegral K₂ H t ω := by sorry
