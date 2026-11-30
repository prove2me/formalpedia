-- Prove2me | Theorems.hex_16.hex_44.Thm_NRR_FiniteIncidenceCycle_orbitQuotient_coefficient
-- name    : NRR.FiniteIncidenceCycle.orbitQuotient_coefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:35:52.012987+00:00
-- url     : https://prove2.me/theorems/16446eb5-7cec-57f4-9e5f-b55196280a24
-- title:
--   Finite Incidence Cycle: orbit Quotient coefficient
-- statement:
--   The Finite Incidence Cycle construction uses the orbit Quotient coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrbitIncidenceQuotient.lean#L137-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrbitIncidenceQuotient.lean#L137-L141

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
import Definitions.hex_3d.hex_a8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitIncidenceQuotient
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open scoped BigOperators
open NRR.FiniteIncidenceCycle
variable {R G : Type*} [CommRing R] [Group G] [Fintype G]
variable (C : FiniteIncidenceCycle R)
variable [MulAction G C.TopCell] [MulAction G C.Facet]

theorem NRR.FiniteIncidenceCycle.orbitQuotient_coefficient
    (E : EquivariantData (G := G) C)
    (q : TopOrbit (G := G) C) :
    (orbitQuotient (G := G) C E).coefficient q = orbitCoefficient (G := G) C q := by sorry

attribute [defeq] NRR.FiniteIncidenceCycle.orbitQuotient_coefficient
