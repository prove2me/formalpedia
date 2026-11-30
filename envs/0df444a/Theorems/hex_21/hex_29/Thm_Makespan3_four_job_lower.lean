-- Prove2me | Theorems.hex_21.hex_29.Thm_Makespan3_four_job_lower
-- name    : Makespan3.four_job_lower
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:09:29.635015+00:00
-- url     : https://prove2.me/theorems/21298918-2bee-4b02-8f51-8022fa344ce4
-- title:
--   Four-job lower bound $1+\frac{1-A}{2-A}$ for both guards
-- statement:
--   For every short-lock guard (history or residual) and every admissible pair $0<L\le A<1$, the two-rate locking rule cannot beat
--   $$G(A)=1+\frac{1-A}{2-A}.$$
--   That is, for every $\rho<G(A)$ there is a valid instance with a feasible offline deadline $T$, on which the rule has a complete run and every complete run, whatever its machine choices, finishes some job after $\rho T$.
--
--   With $b=\frac1{2-A}$, $g=\frac{1-A}{2-A}$ and small $\varepsilon>0$, the witness releases jobs of sizes $b$ and $g$ at time $0$ and two jobs of size $2g-\varepsilon$ at time $Ab+\varepsilon$; offline, the deadline $T=1$ is feasible. This is the four-job half of the milestone *Four- and six-job lower bounds*, stated for both guards so that it also gives the residual rule's lower bound.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem four_job_lower (g : Guard) (A L : ℝ) (h : Admissible A L) :
    ForcedLower (twoRate g A L) (1 + (1-A)/(2-A)) := by sorry

end Makespan3
