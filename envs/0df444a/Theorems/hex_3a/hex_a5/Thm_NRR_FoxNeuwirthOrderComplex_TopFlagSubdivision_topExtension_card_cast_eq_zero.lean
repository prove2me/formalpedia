-- Prove2me | Theorems.hex_3a.hex_a5.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_topExtension_card_cast_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.topExtension_card_cast_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:46:32.660528+00:00
-- url     : https://prove2.me/theorems/3aa5c53d-3033-517b-ab9f-2b3cee60b34f
-- title:
--   Top Flag Subdivision: top Extension card cast eq zero
-- statement:
--   The cardinality of the top-extension type vanishes in `ZMod p`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L392-L402
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L392-L402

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

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.topExtension_card_cast_eq_zero
    (hp : Nat.Prime p) (a : BarredPermutation p) :
    (Fintype.card (FoxNeuwirth.TopExtension a) : ZMod p) = 0 := by sorry
