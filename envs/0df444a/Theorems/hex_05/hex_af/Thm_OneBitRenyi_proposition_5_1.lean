-- Prove2me | Theorems.hex_05.hex_af.Thm_OneBitRenyi_proposition_5_1
-- name    : OneBitRenyi.proposition_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:14.129814+00:00
-- url     : https://prove2.me/theorems/05af0093-b7c1-50e3-b0f0-587e207db77b
-- title:
--   Proposition 5.1 — regular radius bound $\Gamma_{r,d}\le\sqrt{16r^2-7r}$
-- statement:
--   For every $r,d\ge2$, $\Gamma_{r,d}\le C_r=\sqrt{16r^2-7r}$ (60), where $\Gamma_{r,d}$ is the quadratic radius (58) of the branch set $S$ in the left regular representation of $G_{r,d}$ on $\ell^2(G_{r,d})$.
--
--   Differences from the source: none.
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Proposition 5.1, p. 18

import Mathlib
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular

namespace OneBitRenyi

/-- **Proposition 5.1** (regular radius bound), arXiv:2609.18747v1, p. 18. For every `r, d ≥ 2`,
`Γ_{r,d} ≤ C_r = √(16r² − 7r)` (60). -/
theorem proposition_5_1 (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    GammaRD r d ≤ Real.sqrt (16 * (r : ℝ) ^ 2 - 7 * r) := by sorry

end OneBitRenyi
