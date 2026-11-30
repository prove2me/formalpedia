-- Prove2me | Theorems.hex_40.hex_ea.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_orbit_boundary_pairing_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbit_boundary_pairing_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:33.622563+00:00
-- url     : https://prove2.me/theorems/40ea13c4-3181-533c-9209-b498266ae3e0
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: orbit boundary pairing eq zero
-- statement:
--   Weighted boundary pairing of the orbit cycle vanishes for every equivariant facet weight.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1816-L1847
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1816-L1847

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.topOrbitMemberFintype
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbitFaceWitnessFintype

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbit_boundary_pairing_eq_zero
    (hp : Nat.Prime p)
    (W : Simplex p (p - 2) -> ZMod p)
    (hW : ∀ (g : PrimeSymmetry hp) (f : Simplex p (p - 2)),
      W (g • f) = W f) :
    (∑ c : PrimeOrbitCycle.TopOrbit hp,
      (PrimeOrbitCycle.orbitCycle hp).coefficient c *
        ∑ k : Fin p,
          SimplicialChain.faceSign (R := ZMod p) (d := p - 2) (orbitFacetIndex hp k) *
            W ((PrimeOrbitCycle.topRepresentative hp c).restrict
              (FaceMap.delete (orbitFacetIndex hp k)))) = 0 := by sorry
