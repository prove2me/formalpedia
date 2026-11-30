-- Prove2me | Theorems.hex_29.hex_bc.Thm_Makespan3_three_job_lower
-- name    : Makespan3.three_job_lower
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T23:05:15.069133+00:00
-- url     : https://prove2.me/theorems/29bc2842-ae89-4eda-83c4-3cec2aae542b
-- title:
--   Three unit jobs force ratio $1+2A$ for the history guard
-- statement:
--   For every admissible pair $0<L\le A<1$, the two-rate rule with the history guard cannot beat
--   $$1+2A.$$
--   The witness is three unit jobs released at time $0$, with offline deadline $T=1$ (one job per machine). The first lock is long because the history is empty. The second is long because the first job is longer than $\tfrac{7}{10}$ of the second. So the third job starts at $2A$ and finishes at $1+2A$ in every run. This is the bound used for $A>\tfrac{9}{40}$ in the optimality of the two-rate history rule.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem three_job_lower (A L : ℝ) (h : Admissible A L) :
    ForcedLower (twoRate .history A L) (1 + 2*A) := by sorry

end Makespan3
