-- Prove2me | Theorems.hex_12.hex_4f.Thm_Makespan3_sleepy_two
-- name    : Makespan3.sleepy_two
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T18:10:03.772532+00:00
-- url     : https://prove2.me/theorems/124f1672-4d68-5a2e-b06b-599bea59aaac
-- title:
--   SLEEPY two-job lower bound
-- statement:
--   For $0\le\alpha\le\frac12$, static SLEEPY with fraction $\alpha$ has forced ratio at least $1+\frac{1-\alpha}{2-\alpha}$. Two jobs of sizes $x=\frac1{2-\alpha}$ and $1-x$ arrive at $0$, followed by two jobs of size $2(1-x)-\varepsilon$ just after the second start.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem sleepy_two (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1/2) :
    ForcedLower (sleepy α) (1 + (1 - α)/(2 - α)) := by sorry

end Makespan3
