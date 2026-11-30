-- Prove2me | Theorems.hex_0d.hex_bb.Thm_NRR_primeSymmetrySubgroup_eq_top
-- name    : NRR.primeSymmetrySubgroup_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:07:22.195801+00:00
-- url     : https://prove2.me/theorems/0dbb635f-8ae1-5f95-8854-33f44fbf6b44
-- title:
--   NRR: prime Symmetry Subgroup eq top
-- statement:
--   The NRR construction uses the prime Symmetry Subgroup eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean#L45-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean#L45-L49

import Definitions.hex_13.hex_aa.Def_NRR_PrimeModel_CoordinateDecomposition
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open Equiv
variable {p : ℕ}

theorem NRR.primeSymmetrySubgroup_eq_top
    (hp : Nat.Prime p) (h2 : p = 2) :
    primeSymmetrySubgroup hp = ⊤ := by sorry
