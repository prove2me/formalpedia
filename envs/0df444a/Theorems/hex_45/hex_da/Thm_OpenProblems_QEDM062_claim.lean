-- Prove2me | Theorems.hex_45.hex_da.Thm_OpenProblems_QEDM062_claim
-- name    : OpenProblems.QEDM062.claim
-- status  : Proved
-- author  : @floration
-- created : 2026-11-28T10:48:44.36362+00:00
-- url     : https://prove2.me/theorems/45da3c39-be5e-542d-aa76-730d3194a45d
-- title:
--   How nearly can tetrahedra close up: the exponent
-- statement:
--   Let g(k) be the minimal Hausdorff distance between T_k and T_0 over non-backtracking face-reflection chains of length k, and κ := liminf_{n→∞} −(1/n) log₃ min_{1≤k≤n} g(k). Known: 1/12 ≤ κ ≤ 1/2 (heuristic κ = 1/6). Prove κ > 1/12, i.e. there are δ > 0 and N such that for every n ≥ N some non-backtracking chain of length between 1 and n ends within 3^{−(1/12+δ)n} of T_0.
-- source:
--   QED open problem QED-M062, https://floration.github.io/QED/#QED-M062

import Mathlib
import Definitions.hex_75.hex_e1.Def_QED_M062

namespace OpenProblems.QEDM062
theorem claim : Claim := by sorry
end OpenProblems.QEDM062
