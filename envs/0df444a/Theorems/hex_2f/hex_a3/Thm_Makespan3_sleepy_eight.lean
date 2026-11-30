-- Prove2me | Theorems.hex_2f.hex_a3.Thm_Makespan3_sleepy_eight
-- name    : Makespan3.sleepy_eight
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T18:10:06.946312+00:00
-- url     : https://prove2.me/theorems/2fa3f97f-4419-5d02-9ba8-b25051941099
-- title:
--   SLEEPY eight-job lower bound
-- statement:
--   Let $w$ be a real root of $2w^3-w^2+2w-2=0$. For $1-w\le\alpha\le0.201$, static SLEEPY with fraction $\alpha$ has forced ratio at least $\varphi(\alpha)$, the value of the eight-job gadget at $m=y=\alpha$.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem sleepy_eight (w : ℝ) (hw : RootW w) (α : ℝ) (h0 : 1 - w ≤ α) (h1 : α ≤ 201/1000) :
    ForcedLower (sleepy α) (3/2 + α + (2*w - 1) / (2*w*(w*(1+w)) - α*(1+w)/(1-α)) *
      (1 - α - w*(1+w) + (1/2 - w) * (α*(1+w)/(1-α)))) := by sorry

end Makespan3
