-- Prove2me | Theorems.hex_16.hex_ba.Thm_Makespan3_adaptive_no_gain
-- name    : Makespan3.adaptive_no_gain
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T00:28:24.135031+00:00
-- url     : https://prove2.me/theorems/16ba74aa-5df9-4e38-a280-6974e9e2ff41
-- title:
--   Adaptive fractions do not beat static locking
-- statement:
--   If the lock fraction $\beta_k(p)\in[0,1]$ may depend arbitrarily on the dispatch count $k$ and the job size $p$, every strict bound is still at least $H_*$.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem adaptive_no_gain : Makespan3.AdaptiveNoGain := by sorry

end Makespan3
