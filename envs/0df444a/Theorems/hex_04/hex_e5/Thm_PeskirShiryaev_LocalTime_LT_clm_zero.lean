-- Prove2me | Theorems.hex_04.hex_e5.Thm_PeskirShiryaev_LocalTime_LT_clm_zero
-- name    : PeskirShiryaev.LocalTime.LT.clm_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:03.302051+00:00
-- url     : https://prove2.me/theorems/04e5128d-5326-4d26-91a5-bd660df9b64e
-- title:
--   The zero process is a continuous local martingale
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. A *continuous local martingale* is an adapted process, a.s. continuous and a.s. zero at time $0$, which is localised to martingales by a sequence of stopping times.
--
--   The process identically equal to $0$ is a continuous local martingale.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.clm_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    : ContinuousLocalMartingale P ℱ (fun _ _ => 0) := by sorry
