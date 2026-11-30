-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.PrimeOrbitCycle.orbitCycle_boundary_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:02:37.848888+00:00
-- url     : https://prove2.me/submissions/9d360889-8912-4c7a-a010-7e2589944cf9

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
open NRR.FoxNeuwirthOrderComplex.PrimeOrbitCycle
open TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.PrimeOrbitCycle
theorem _root_.solution
    (hp : Nat.Prime p) (f : (orbitCycle hp).Facet) :
    ∑ c : (orbitCycle hp).TopCell,
      (orbitCycle hp).incidence f c * (orbitCycle hp).coefficient c = 0 :=
  (orbitCycle hp).boundary_zero f
end NRR.FoxNeuwirthOrderComplex.PrimeOrbitCycle
