-- Prove2me | Theorems.hex_13.hex_be.Thm_PeskirShiryaev_UltimateMaximum_maximum_identDistrib_abs
-- name    : PeskirShiryaev.UltimateMaximum.maximum_identDistrib_abs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:46:10.970868+00:00
-- url     : https://prove2.me/theorems/13be0ef1-ee69-588e-bc3e-8be740e83f4f
-- title:
--   $S_u\overset{law}{=}|B_u|$ (reflection principle)
-- statement:
--   Let $W=(W_t)_{t\ge 0}$ be a standard Brownian motion on a probability space $(\Omega,\mathcal F,P)$ with everywhere continuous paths and measurable coordinates, and let $S_u=\sup_{0\le s\le u}W_s$. Then for every $u\ge 0$ the running maximum has the same law as the absolute value of the current position:
--
--   $$S_u\overset{\text{law}}{=}|W_u|.$$
--
--   Equivalently $P(S_u\ge a)=2P(W_u\ge a)$ for all $a>0$, which is the classical reflection principle. In Section 30.1 it is used in Eq. (30.1.10) ("recall that $S_1\overset{law}{=}|B_1|$"), and it identifies the conditional law of the remaining maximum $\max_{t\le s\le 1}B_s-B_t$ given the past, which is the basis of the explicit formulas (30.1.8) and of the reduction of the prediction problem.
--
--   **Formalization Note** `IdentDistrib` asserts that both random variables are almost everywhere measurable and have equal push-forward laws.
-- source:
--   Peskir & Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Section 30.1, p. 443, Eq. (30.1.10) (S_1 =law |B_1|); reflection principle, e.g. Revuz & Yor, Ch. III, Prop. 3.7.

import Mathlib
import Definitions.hex_e8.hex_09.Def_PeskirShiryaev_UltimateMaximum_predictionModel

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PeskirShiryaev.UltimateMaximum
theorem maximum_identDistrib_abs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (fun t => W t ω)) (u : ℝ≥0) :
    IdentDistrib (maximum W u) (fun ω => |W u ω|) P P := by sorry

end PeskirShiryaev.UltimateMaximum
