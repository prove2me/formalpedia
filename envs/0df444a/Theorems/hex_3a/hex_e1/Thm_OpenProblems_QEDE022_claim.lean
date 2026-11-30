-- Prove2me | Theorems.hex_3a.hex_e1.Thm_OpenProblems_QEDE022_claim
-- name    : OpenProblems.QEDE022.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:55:40.456525+00:00
-- url     : https://prove2.me/theorems/3ae1f872-6507-49b6-b5c8-8b8782c78459
-- title:
--   Four-colour triangle Ramsey number R(3,3,3,3)
-- statement:
--   Let $R_4(3)=R(3,3,3,3)$ be the least $n$ such that every 4-edge-colouring of $K_n$ contains a monochromatic triangle. Known: $51\le R_4(3)\le 62$ (refereed), and $\le 60$ in a 2026 computer-assisted preprint. Claim: every 4-edge-colouring of $K_{51}$ contains a monochromatic triangle, i.e. $R_4(3)\le51$ and hence $R_4(3)=51$ (conjectured). Prove or disprove; a disproof is a 4-colouring of $K_{51}$ with no monochromatic triangle (giving $R_4(3)\ge52$). Further questions (not part of the formal claim): lower the upper bound (below 60, or confirm 60 rigorously).
-- source:
--   QED open problem QED-E022, https://floration.github.io/QED/#QED-E022

import Mathlib
import Definitions.hex_e8.hex_fc.Def_QED_E022

namespace OpenProblems.QEDE022
theorem claim : Claim := by sorry
end OpenProblems.QEDE022
