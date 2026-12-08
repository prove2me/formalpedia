-- Prove2me | Theorems.hex_13.hex_a9.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_dropWeights_clock_degree
-- name    : OAI.Computability.BorderVNP.CellSparse.Packet.Emit.dropWeights_clock_degree
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T17:01:28.818286+00:00
-- url     : https://prove2.me/theorems/13a9c1cd-f276-5af6-81bb-340fd887fed6
-- title:
--   A clock degree bound for dropping a prefix of a list of binary weights
-- statement:
--   The natural degree of the cost polynomial for dropping a prefix of a list of binary weights is at most 9. The estimate concerns the fixed polynomial of the concrete procedure.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellBoxPrimitiveMeter.lean#L44

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
-- Reduced names in polynomial degree certificates.
set_option autoImplicit false
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Emit
open OAI.ExactQuantumFactoring.BitStackProgram
theorem dropWeights_clock_degree : (Procedure.listDrop Nat.bits).bound.natDegree ≤ 9 := by sorry
end OAI.Computability.BorderVNP.CellSparse.Packet.Emit
