-- Prove2me | Theorems.hex_48.hex_aa.Thm_PNPMission_hastad_gap_decides
-- name    : PNPMission.hastad_gap_decides
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-11-30T21:28:23.274817+00:00
-- url     : https://prove2.me/theorems/48aa19a0-d522-5260-8981-909b8a157459
-- title:
--   The Håstad parameters lie below the ratio $0.977$
-- statement:
--   For rationals $0<\varepsilon<\frac{227}{1977}$ and $r\ge 0.977$, one has $\frac34+\varepsilon<r\,(1-\varepsilon)$. Thus Håstad's soundness $\frac34+\varepsilon$ is strictly below $r$ times his completeness $1-\varepsilon$ whenever $r\ge0.977$ and $0<\varepsilon<\frac{0.227}{1.977}\approx0.1148$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L137, Proposition 6 (Precondition Satisfaction and Quantitative Comparison with Håstad's 3/4 Threshold); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics

theorem PNPMission.hastad_gap_decides (ε r : ℚ) (_hε0 : 0 < ε) (hε : ε < 227 / 1977)
    (hr : 977 / 1000 ≤ r) : 3 / 4 + ε < r * (1 - ε) := by sorry
