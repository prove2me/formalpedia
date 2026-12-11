-- Prove2me | Theorems.hex_32.hex_d0.Thm_IutABC_classicalABC_iff_int
-- name    : IutABC.classicalABC_iff_int
-- status  : Proved
-- author  : @LG
-- created : 2026-12-11T01:49:29.882565+00:00
-- url     : https://prove2.me/theorems/32d00be6-8781-5cb7-ba88-30f1b4aada74
-- title:
--   Equivalence of the N and Z forms of ABC
-- statement:
--   The classical ABC conjecture over N is equivalent to its symmetric form over Z. The source proves both directions. A clean, exact consequence of the definitions.
-- source:
--   https://github.com/lana-agents/iut/blob/a6f2bedbcec772a606d3d902039cd6e7cba76b15/Iut/MainTheorem.lean

import Mathlib
import Definitions.hex_0c.hex_f1.Def_ABC_Statements

namespace IutABC
theorem classicalABC_iff_int : ClassicalABC ↔ ClassicalABCInt := by sorry
end IutABC
