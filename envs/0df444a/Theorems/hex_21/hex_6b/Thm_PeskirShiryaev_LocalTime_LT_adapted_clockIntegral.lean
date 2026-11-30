-- Prove2me | Theorems.hex_21.hex_6b.Thm_PeskirShiryaev_LocalTime_LT_adapted_clockIntegral
-- name    : PeskirShiryaev.LocalTime.LT.adapted_clockIntegral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:11.844812+00:00
-- url     : https://prove2.me/theorems/216b2dc6-e1a0-5734-9405-d3d2a14a121c
-- title:
--   Integrals of progressive processes against adapted clocks are adapted
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   If the clock $K$ is adapted and the process $H$ is progressively measurable, then the process $t\mapsto\int_{(0,t]}H\,dK$ is adapted.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.adapted_clockIntegral {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {K : IncreasingClock Ω}
    {H : ℝ≥0 → Ω → ℝ} (hK : Adapted ℱ K.value) (hH : IsProgressive ℱ H) :
    Adapted ℱ (clockIntegral K H) := by sorry
