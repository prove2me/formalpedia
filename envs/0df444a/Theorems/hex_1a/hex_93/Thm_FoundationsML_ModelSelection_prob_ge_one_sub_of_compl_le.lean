-- Prove2me | Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le
-- name    : FoundationsML.ModelSelection.prob_ge_one_sub_of_compl_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:53:38.359568+00:00
-- url     : https://prove2.me/theorems/1a93bebc-315b-40dd-8e08-570f68bd6a19
-- title:
--   Failure probability at most $\delta$ implies success probability at least $1-\delta$ (outer measure)
-- statement:
--   From a bound on the failure probability to a bound on the success probability, for possibly non-measurable events.
--
--   Let $\mu$ be a probability measure on a measurable space $\Omega$, let $E\subseteq\Omega$ be an **arbitrary** set, and let $\delta\ge0$. If the complement of $E$ has outer measure at most $\delta$, then the outer measure of $E$ is at least $1-\delta$:
--   $$\mu(E^{\mathrm c})\le\delta\quad\Longrightarrow\quad\mu(E)\ge1-\delta.$$
--
--   This is the last step of the proof of the SRM guarantee (Theorem 4.2): the failure event $\{S: R(h_S^{SRM})>\inf_h G(h)+\varepsilon\}$ is shown to have probability at most $\delta$, and the guarantee is then stated for the success event. Neither event need be measurable, since $h_S^{SRM}$ is an arbitrary selection. The bound is the one that makes the formal conclusion meaningful.
--
--   **Formalization Note.** Measures in Mathlib are outer measures on all sets, so the statement uses subadditivity $\mu(\Omega)\le\mu(E)+\mu(E^{\mathrm c})$ rather than additivity.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67 (concluding step: with probability at least 1 - delta)

import Mathlib

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Final step of high-probability bounds such as Theorem 4.2 (SRM; Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 67): if the failure event has
(outer) probability at most `δ`, the success event has (outer) probability at least `1 - δ`,
with no measurability assumption. -/
theorem prob_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (δ : ℝ) (hδ : 0 ≤ δ) (h : μ Eᶜ ≤ ENNReal.ofReal δ) :
    1 - δ ≤ (μ E).toReal := by sorry

end FoundationsML.ModelSelection
