-- Prove2me | Theorems.hex_3f.hex_c5.Thm_PeskirShiryaev_LocalTime_LT_isStochInt_unique
-- name    : PeskirShiryaev.LocalTime.LT.isStochInt_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:21.481198+00:00
-- url     : https://prove2.me/theorems/3fc5f812-808a-461a-9d78-4291a3b997c2
-- title:
--   Uniqueness of the martingale integral
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Assume $P$ is complete and every $P$-null set belongs to $\mathcal F_0$. Here $J=\int H\,dM$ is understood in the sense of `IsStochInt`: $J$ is the martingale integral of $H$ against $M$ with bracket clock $Q$ (characterised by the compensated products $J^2-\int H^2dQ$ and $JM-\int H\,dQ$ being continuous local martingales), and it has the Kunita–Watanabe covariation property with every continuous local martingale $N$ whose covariation with $M$ is a difference of two adapted clocks.
--
--   If $J=\int H\,dM$ in the `IsStochInt` sense and $J'$ is any martingale integral of $H$ against $M$ with clock $Q$ (in the sense of `HasMartingaleIntegral`), then $J$ and $J'$ are indistinguishable: almost surely $J'_t=J_t$ for all $t$.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.isStochInt_unique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {M : ℝ≥0 → Ω → ℝ} {Q : IncreasingClock Ω} {H J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsStochInt P ℱ M Q H J) (hJ' : HasMartingaleIntegral P ℱ M Q H J') :
    ∀ᵐ ω ∂P, ∀ t, J' t ω = J t ω := by sorry
