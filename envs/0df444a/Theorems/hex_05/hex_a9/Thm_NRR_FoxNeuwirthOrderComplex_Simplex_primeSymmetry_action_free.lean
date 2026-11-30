-- Prove2me | Theorems.hex_05.hex_a9.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_primeSymmetry_action_free
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.primeSymmetry_action_free
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:29.66704+00:00
-- url     : https://prove2.me/theorems/05a91e82-9c28-52c2-85d4-9587afad1292
-- title:
--   Simplex: prime Symmetry action free
-- statement:
--   The prime symmetry action is free on every order-complex simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeOrbitCycle.lean#L62-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeOrbitCycle.lean#L62-L68

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_4e.hex_dd.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepTwo
import Definitions.hex_3d.hex_a8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitIncidenceQuotient
import Definitions.hex_56.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitRepresentatives
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.primeSymmetry_action_free
    (hp : Nat.Prime p) {g : PrimeSymmetry hp} {s : Simplex p d}
    (hgs : g • s = s) : g = 1 := by sorry
