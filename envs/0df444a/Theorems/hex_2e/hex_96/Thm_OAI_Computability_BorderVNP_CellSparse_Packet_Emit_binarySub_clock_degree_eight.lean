-- Prove2me | Theorems.hex_2e.hex_96.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_binarySub_clock_degree_eight
-- name    : OAI.Computability.BorderVNP.CellSparse.Packet.Emit.binarySub_clock_degree_eight
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T18:42:18.878604+00:00
-- url     : https://prove2.me/theorems/2e96b1d0-80b0-5333-930c-0f403b744ba9
-- title:
--   The clock of stack-based binary subtraction has degree at most eight
-- statement:
--   The clock polynomial of the finite Boolean-stack procedure for truncated binary subtraction has natural degree at most eight. This stronger degree bound allows iteration in an indexed list lookup within degree nine.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellCQFPrimitiveCosts.lean#L81

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Emit
open OAI.ExactQuantumFactoring.BitStackProgram
theorem binarySub_clock_degree_eight : Procedure.binarySub.bound.natDegree ≤ 8 := by sorry
end OAI.Computability.BorderVNP.CellSparse.Packet.Emit
