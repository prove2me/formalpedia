-- Prove2me | Theorems.hex_00.hex_fc.Thm_FoundationsML_ModelSelection_measure_gt_sInf_le
-- name    : FoundationsML.ModelSelection.measure_gt_sInf_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:12:39.89255+00:00
-- url     : https://prove2.me/theorems/00fc345d-7af0-52bb-82fc-3ec4a1e9acd4
-- title:
--   Bounds against each comparison point transfer to the infimum (outer measure)
-- statement:
--   Passing from a fixed comparison point to the infimum, without any measurability.
--
--   Let $\mu$ be a measure on a measurable space $\Omega$, let $f:\Omega\to\mathbb R$ be an arbitrary function, and let $G:\iota\to\mathbb R$ be a function on an index set, with $U\subseteq\iota$ nonempty. Let $\delta\in[0,\infty]$. Suppose that for every $i\in U$ the (outer) measure of $\{\omega: f(\omega)>G(i)\}$ is at most $\delta$. Then
--   $$\mu\Big(\Big\{\omega:\ f(\omega)>\inf_{i\in U}G(i)\Big\}\Big)\le\delta.$$
--
--   In the proof of the SRM guarantee, $f(S)=R(h_S^{SRM})-\varepsilon$ and $G(h)=R(h)+2\mathfrak R_m(H_{k(h)})+\sqrt{\log k(h)/m}$. The argument there establishes the bound against each fixed $h$, and this lemma upgrades it to the infimum over the countable union $\bigcup_k H_k$, which may be uncountable as a set of functions. No measurability of $f$, of $h\mapsto G(h)$, or of the infimum is required. The events form an increasing sequence and outer measures are continuous from below.
--
--   **Formalization Note.** $\inf$ is `sInf (G '' U)`. In Lean `sInf` of a set that is not bounded below is $0$, and the statement holds in that case too. $\mu$ is applied to arbitrary sets as an outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67 (final step: the bound holds for all h in H, hence for the infimum)

import Mathlib

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The infimum step in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 67): a bound holding against every fixed
comparison point transfers to the infimum, for an arbitrary (possibly non-measurable) `f`. -/
theorem measure_gt_sInf_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (G : ι → ℝ) (U : Set ι) (hU : U.Nonempty) (δ : ENNReal)
    (h : ∀ i ∈ U, μ {ω | G i < f ω} ≤ δ) :
    μ {ω | sInf (G '' U) < f ω} ≤ δ := by sorry

end FoundationsML.ModelSelection
