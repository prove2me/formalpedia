-- Prove2me | Theorems.hex_1d.hex_f7.Thm_RankBasedSDI_LoadBalancing_doob_maximal_ineq_rc
-- name    : RankBasedSDI.LoadBalancing.doob_maximal_ineq_rc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:23:48.403603+00:00
-- url     : https://prove2.me/theorems/1df792bb-ef02-5c4c-a69e-a1209385a75e
-- title:
--   Doob's maximal inequality for right-continuous martingales
-- statement:
--   **Doob's maximal inequality for right-continuous martingales.**
--
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t \ge 0}$, and let $M = (M_t)_{t\ge 0}$ be a real-valued $(\mathcal F_t)$-martingale whose sample paths are almost surely right-continuous. Then for every $t \ge 0$ and every $\varepsilon > 0$,
--
--   $$
--   P\Big( \sup_{0 \le s \le t} |M_s| > \varepsilon \Big) \;\le\; \frac{E\,|M_t|}{\varepsilon}.
--   $$
--
--   This is the continuous-time form of Doob's weak-type $L^1$ maximal inequality (Revuz–Yor, Theorem II.1.7; Karatzas–Shreve, Theorem 1.3.8(i)). It is the tool by which the martingales $\hat M^n_i$ of Lemma 4.3 are shown to vanish uniformly on compact time intervals in the proof of Lemma 4.4(iii).
--
--   **Formalization Note** The event is written as $\{\exists s \le t : |M_s| > \varepsilon\}$, which equals $\{\sup_{s\le t}|M_s| > \varepsilon\}$; no measurability of this event is assumed, since the bound holds for the outer measure. Time is indexed by $\mathbb R_{\ge 0}$, and right-continuity is required on an event of full probability.
-- source:
--   Revuz–Yor, Continuous Martingales and Brownian Motion (3rd ed.), Theorem II.1.7; Karatzas–Shreve, Brownian Motion and Stochastic Calculus, Theorem 1.3.8(i); used in Atar–Ichiba, arXiv:2409.15121v1, proof of Lemma 4.4(iii)

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace RankBasedSDI.LoadBalancing

theorem doob_maximal_ineq_rc {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hrc : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ContinuousWithinAt (fun r => M r ω) (Set.Ici s) s)
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ s ≤ t, ε < |M s ω|} ≤ ENNReal.ofReal ((∫ ω, |M t ω| ∂P) / ε) := by sorry

end RankBasedSDI.LoadBalancing
