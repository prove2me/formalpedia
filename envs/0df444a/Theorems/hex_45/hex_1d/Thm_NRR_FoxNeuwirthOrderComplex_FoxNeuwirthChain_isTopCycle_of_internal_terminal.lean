-- Prove2me | Theorems.hex_45.hex_1d.Thm_NRR_FoxNeuwirthOrderComplex_FoxNeuwirthChain_isTopCycle_of_internal_terminal
-- name    : NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.isTopCycle_of_internal_terminal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:31:10.49529+00:00
-- url     : https://prove2.me/theorems/451d4755-74a1-5782-bc11-e1998959e18a
-- title:
--   Fox Neuwirth Chain: is Top Cycle of internal terminal
-- statement:
--   Local internal-diamond cancellation plus terminal prime-orbit cancellation imply that the
--   determinant chain is a genuine cycle.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L304-L313
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L304-L313

import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain
noncomputable section

theorem NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.isTopCycle_of_internal_terminal
    (hp : Nat.Prime p)
    (hint : InternalExtensionCancellation hp)
    (hterminal : TerminalExtensionCancellation hp) :
    IsTopCycle hp := by sorry
