-- Prove2me | Theorems.hex_3a.hex_5f.Thm_NSWUGHard_observation_3_5
-- name    : NSWUGHard.observation_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:52.032488+00:00
-- url     : https://prove2.me/theorems/3a5f2d43-ec5e-5a4d-82c0-1af9f74ccbc1
-- title:
--   Observation 3.5 — E_{y∼η'_ε}[1{χ(y) > 0}] ≥ 1 − ε
-- statement:
--   For every $\varepsilon\in(0,1)$, $\mathbb E_{y\sim\eta'_\varepsilon}[\mathbb 1\{\chi(y)>0\}]=\sum_{y\in\{0,1,2\}^4}\eta'_\varepsilon(y)\,\mathbb 1\{\chi(y)>0\}\ge1-\varepsilon$.
--
--   Differences from the source:
--   - generalization: ε is a small rational constant ε ∈ (0, 1) (Section 3 standing assumption, p. 10) → every real ε ∈ (0, 1); reason: rationality is never used; the rational case is a special case
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Observation 3.5, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_77.hex_d7.Def_NSWUGHard_Eta
import Definitions.hex_da.hex_f2.Def_NSWUGHard_Chi

noncomputable section
open Classical

namespace NSWUGHard

/-- **Observation 3.5** (arXiv:2605.27098v2, p. 11). For `ε ∈ (0, 1)`,
`E_{y∼η'_ε}[1{χ(y) > 0}] ≥ 1 − ε`. -/
theorem observation_3_5 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤ ∑ y : Fin 4 → Fin 3, etaPrime ε y * (if 0 < chi y then 1 else 0) := by sorry

end NSWUGHard
