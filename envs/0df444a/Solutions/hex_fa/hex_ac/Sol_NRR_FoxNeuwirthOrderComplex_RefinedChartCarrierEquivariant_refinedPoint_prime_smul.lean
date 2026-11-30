-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.refinedPoint_prime_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:14.789275+00:00
-- url     : https://prove2.me/submissions/02e73c7c-58b4-4837-b60c-8d9b461dad42

import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Theorems.hex_7d.hex_0d.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierEquivariant_realizationPoint_prime_smul

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open RefinedChartCarrierCore
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant
theorem _root_.solution
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (s : Simplex p (p - 1)) (N : Nat) (rho : RefinementWord p N)
    (w : StandardSimplex (p - 1)) :
    (g • s).refinedPoint N rho w = g • s.refinedPoint N rho w := by
  change (g • s).realizationPoint
      (StandardSimplex.ofDelta (affineCompMap (p - 1) N
        (maximalRefinementWord N rho) (StandardSimplex.toDelta w))) =
    g • s.realizationPoint
      (StandardSimplex.ofDelta (affineCompMap (p - 1) N
        (maximalRefinementWord N rho) (StandardSimplex.toDelta w)))
  exact realizationPoint_prime_smul hp g s _
end NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant
