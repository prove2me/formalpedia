-- Prove2me | Theorems.hex_39.hex_52.Thm_RobertsonSeymour1986_GM5_ExGrid_kbig_le_theta9
-- name    : RobertsonSeymour1986.GM5.ExGrid.kbig_le_theta9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:27:55.628493+00:00
-- url     : https://prove2.me/theorems/39529194-d906-4786-a6b7-b864a357e729
-- title:
--   $K_{\mathrm{big}}(\theta)\le\theta_9+2$
-- statement:
--   For every even $\theta\ge6$, the haven order $K_{\mathrm{big}}(\theta)=(\theta^2+1)\,K(\theta,\theta^4)$ that forces a $\theta\times\theta$ grid minor is at most $\theta_9+2$, where $\theta_9$ is the parameter of Robertson–Seymour, Graph Minors V, Section 2.
--
--   This compares the explicit bound of the DJGT-style argument with the paper's (much larger) constant $\theta_9$.
-- source:
--   Robertson-Seymour, Graph Minors V, JCTB 41 (1986), Section 2 (definition of theta_1..theta_9).

import Mathlib
import Definitions.hex_37.hex_6a.Def_RobertsonSeymour1986_GM5_Params
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace RobertsonSeymour1986.GM5.ExGrid

theorem kbig_le_theta9 (θ : ℕ) (hθe : Even θ) (hθ6 : 6 ≤ θ) : Kbig θ ≤ theta9 θ + 2 := by sorry

end RobertsonSeymour1986.GM5.ExGrid
