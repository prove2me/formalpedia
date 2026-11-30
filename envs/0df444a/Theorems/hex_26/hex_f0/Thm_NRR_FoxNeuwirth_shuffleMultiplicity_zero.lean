-- Prove2me | Theorems.hex_26.hex_f0.Thm_NRR_FoxNeuwirth_shuffleMultiplicity_zero
-- name    : NRR.FoxNeuwirth.shuffleMultiplicity_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:15:27.654404+00:00
-- url     : https://prove2.me/theorems/26f0a633-477f-5b43-ae68-b85218837391
-- title:
--   Fox Neuwirth: shuffle Multiplicity zero
-- statement:
--   The Fox Neuwirth construction uses the shuffle Multiplicity zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L51-L53
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L51-L53

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
variable {p k : ℕ}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.shuffleMultiplicity_zero (p : ℕ) :
    shuffleMultiplicity p 0 = 1 := by sorry
