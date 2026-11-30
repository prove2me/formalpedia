-- Prove2me | Theorems.hex_12.hex_69.Thm_Makespan3_online_lower
-- name    : Makespan3.online_lower
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T01:24:25.986123+00:00
-- url     : https://prove2.me/theorems/12692bd0-7ec4-4969-9d47-4c516c0f3392
-- title:
--   Lower bound for every online scheduler
-- statement:
--   Let $a$ be the root of $a^3+a^2-6a+2$ in $(0.36,0.37)$. Every $\rho$-competitive online scheduler on three machines has $\rho\ge1+a=1.36332\ldots$

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem online_lower : Makespan3.OnlineLower := by sorry

end Makespan3
