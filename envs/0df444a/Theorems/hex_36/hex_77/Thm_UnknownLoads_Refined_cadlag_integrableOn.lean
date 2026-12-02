-- Prove2me | Theorems.hex_36.hex_77.Thm_UnknownLoads_Refined_cadlag_integrableOn
-- name    : UnknownLoads.Refined.cadlag_integrableOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:40:58.87869+00:00
-- url     : https://prove2.me/theorems/3677bd7b-8aa8-59d2-adb9-03506e0a3956
-- title:
--   A bounded càdlàg function on $[0,T]$ is integrable on $[0,T]$
-- statement:
--   Let $T\in\mathbb R$ and let $f:\mathbb R\to\mathbb R$ be càdlàg on $[0,T]$, i.e. right-continuous at every $t\in[0,T)$ and with a finite left limit at every $t\in(0,T]$. If $|f(t)|\le B$ for all $t\in[0,T]$, then $f$ is Lebesgue integrable on $[0,T]$:
--
--   $$
--   \int_{[0,T]}|f(t)|\,dt<\infty .
--   $$
--
--   The occupancy processes $q_n(\cdot,i)$ of the coupled construction are càdlàg with values in $[0,1]$, and the departure clocks $\int_0^t \mu i\,[q_n(s,i)-q_n(s,i+1)]\,ds$ of (9a) and the total-mass equation in the proof of Proposition 8 integrate them in time; this lemma provides the integrability needed to manipulate those integrals (splitting sums, applying Grönwall's inequality).
--
--   **Formalization Note** Càdlàg on $[0,T]$ is the predicate `IsCadlagOn` of `Def_UnknownLoads_Refined_Load`; only right-continuity and boundedness are used.
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, arXiv:2012.10142v3, Section 5.1.1 (pp. 22–24: sample paths in D[0,T]) and Appendix B, proof of Proposition 8 (p. 50), where time integrals of the càdlàg occupancy coordinates are taken

import Mathlib
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load

open MeasureTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem cadlag_integrableOn (f : ℝ → ℝ) (T : ℝ) (hf : IsCadlagOn f T) (B : ℝ)
    (hB : ∀ t ∈ Icc 0 T, |f t| ≤ B) : IntegrableOn f (Icc 0 T) := by sorry

end UnknownLoads.Refined
