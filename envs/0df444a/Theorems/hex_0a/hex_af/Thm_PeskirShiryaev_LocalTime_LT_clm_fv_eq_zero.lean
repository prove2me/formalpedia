-- Prove2me | Theorems.hex_0a.hex_af.Thm_PeskirShiryaev_LocalTime_LT_clm_fv_eq_zero
-- name    : PeskirShiryaev.LocalTime.LT.clm_fv_eq_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:00.562051+00:00
-- url     : https://prove2.me/theorems/0aaf132c-99e6-42f9-b837-ddfdb9d8084d
-- title:
--   Continuous local martingales of finite variation vanish
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. A *continuous local martingale* is an adapted process, a.s. continuous and a.s. zero at time $0$, which is localised to martingales by a sequence of stopping times. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. An *increasing clock* $K$ assigns to each $\omega$ a continuous nondecreasing function $r\mapsto K_r(\omega)$ vanishing for $r\le0$, with Lebesgue–Stieltjes measure $dK(\omega)$; integrals $\int_{(0,t]}H\,dK$ are taken pathwise.
--
--   If $N$ is a continuous local martingale and almost surely $N_t=A^1_t-A^2_t$ for all $t$, where $A^1,A^2$ are adapted increasing clocks, then almost surely $N_t=0$ for all $t$.
--
--   This is the uniqueness principle behind the Doob–Meyer decomposition: it identifies martingale parts and brackets of semimartingales.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.clm_fv_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    [P.IsComplete]
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {N : ℝ≥0 → Ω → ℝ} (hN : ContinuousLocalMartingale P ℱ N)
    {A₁ A₂ : IncreasingClock Ω} (hA₁ : Adapted ℱ A₁.value) (hA₂ : Adapted ℱ A₂.value)
    (h : ∀ᵐ ω ∂P, ∀ t, N t ω = A₁.value t ω - A₂.value t ω) : ∀ᵐ ω ∂P, ∀ t, N t ω = 0 := by sorry
