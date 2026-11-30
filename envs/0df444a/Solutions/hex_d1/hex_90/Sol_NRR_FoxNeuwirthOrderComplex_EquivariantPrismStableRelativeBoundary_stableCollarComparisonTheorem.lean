-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.stableCollarComparisonTheorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:19.330621+00:00
-- url     : https://prove2.me/submissions/53dc9d4d-d1a8-4de9-a9c4-d006d6003f79

import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Definitions.hex_fb.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarComparison
import Theorems.hex_fe.hex_1a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollar_zeroCount_eq
import Theorems.hex_69.hex_c7.Thm_NRR_FiniteIncidenceCycle_IndexHomotopy_zeroCount_eq
import Theorems.hex_e3.hex_b7.Thm_NRR_FoxNeuwirthOrderComplex_AffinePrismObstruction_Transgression_zeroCount_eq


set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismGenericPerturbation
open RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
theorem _root_.solution : StableCollarComparisonTheorem := by
  intro p hp F₀ F₁ H A₀ A₁ C
  exact C.zeroCount_eq
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
