-- Prove2me | Theorems.hex_33.hex_e8.Thm_Makespan3_residual_online
-- name    : Makespan3.residual_online
-- status  : Open
-- author  : @axhoover
-- created : 2026-11-28T01:15:26.639506+00:00
-- url     : https://prove2.me/theorems/33e8428b-f31a-42f3-8395-1e3ef5f48412
-- title:
--   The residual rule as an online scheduler
-- statement:
--   Taking the least free machine on ties, the residual rule at these rates is an online scheduler with competitive ratio $\frac{26038}{18019}$. Hence $\rho_3^\star\le\frac{26038}{18019}$.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem residual_online : Makespan3.ResidualOnline := by sorry

end Makespan3
