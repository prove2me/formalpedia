-- Prove2me | Theorems.hex_41.hex_9a.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_maximal_last_dualDimension
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.maximal_last_dualDimension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:08.108474+00:00
-- url     : https://prove2.me/theorems/419a77f2-d890-5f60-8ac5-b9cc0fd9b589
-- title:
--   Top Flag Subdivision: maximal last dual Dimension
-- statement:
--   The final vertex of a maximal strict flag has top dual dimension.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L110-L115
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L110-L115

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

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.maximal_last_dualDimension
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    (s (Fin.last (p - 1))).dualDimension = p - 1 := by sorry
