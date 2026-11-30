-- Prove2me | Theorems.hex_0f.hex_96.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_simplex_cast_apply
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.simplex_cast_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:46:32.658918+00:00
-- url     : https://prove2.me/theorems/0f962772-685f-52b9-a036-86b3c11669b1
-- title:
--   Top Flag Subdivision: simplex cast apply
-- statement:
--   Evaluating a dimension-transported simplex is evaluation at the reindexed vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L286-L288
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L286-L288

import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.simplex_cast_apply {p d d' : Nat} (h : d = d') (s : Simplex p d) (j : Fin (d' + 1)) :
    (h ▸ s) j = s (Fin.cast (by rw [h]) j) := by sorry
