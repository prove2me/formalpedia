-- Prove2me | Theorems.hex_21.hex_38.Thm_BatchMaxService_Metric_phaseRun_trace
-- name    : BatchMaxService.Metric.phaseRun_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:11:47.366133+00:00
-- url     : https://prove2.me/theorems/2138c8d7-aa17-57e2-92a1-7bcbf9c855c1
-- title:
--   Operational analysis of the phase algorithm
-- statement:
--   Let $\rho>0$ and let the tree procedure return, for every nonempty terminal set $A$, a tree $F(A)$ containing $A$ with $w(F(A))\le\rho\,\mathrm{ST}_X(A)$. Run the phase algorithm (Algorithm 4 with this procedure and waiting threshold $E(t)/\rho$, where $E(t)$ is the retained maximum tree weight of the current phase) on any finite input $I$. Then the run finishes with all arrivals delivered and nothing pending, its service log is a feasible elective schedule, and there is a phase trace $(s_{h-1},p_{h-1},P_h,\alpha_h,b_h,p_h)_{h=1}^H$ for $I$ with
--   $$\mathrm{ALG}(I)=\mathrm{cost}(\text{log})\le(2\rho+1)\sum_{h=1}^H b_h .$$
--
--   Here $b_h=E_h/\rho$ is the waiting time of phase $h$: anchor arrivals cost nothing, the traversal costs at most $2E_h=2\rho b_h$ and the batch delay is $b_h$.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Proposition 5.6 and its proof (printed pp. 17-18), Algorithm 4 (printed p. 19), Section 4.1-4.2 (printed pp. 9-11)

import Mathlib
import Definitions.hex_3a.hex_2e.Def_BatchMaxService_Metric_PhaseAlgorithm
import Definitions.hex_6e.hex_fb.Def_BatchMaxService_Metric_PhaseTrace

namespace BatchMaxService.Metric

/-- Operational analysis of the phase algorithm with a ρ-approximate tree procedure:
    the run finishes feasibly and its cost is at most `(2ρ+1)` times the total phase wait. -/
theorem phaseRun_trace {n : ℕ} [MetricSpace (Fin n)] (ρ : ℝ) (hρ : 0 < ρ)
    (f : TreeProcedure n) (hf : TreeApproximation ρ f) (I : RequestInput n) :
    (phaseRun ρ f I).finished = true ∧ (phaseRun ρ f I).undelivered = [] ∧
    (phaseRun ρ f I).state.pending = ∅ ∧ Feasible I (phaseRun ρ f I).state.log ∧
    ∃ phs : List (PhaseRecord n), PhaseTrace I phs ∧
      cost I (phaseRun ρ f I).state.log ≤ (2 * ρ + 1) * (phs.map PhaseRecord.wait).sum := by sorry

end BatchMaxService.Metric
