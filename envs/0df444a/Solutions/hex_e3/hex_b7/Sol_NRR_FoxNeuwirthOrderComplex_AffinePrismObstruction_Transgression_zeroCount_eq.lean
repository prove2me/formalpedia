-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.Transgression.zeroCount_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:04:08.323017+00:00
-- url     : https://prove2.me/submissions/3d03ecaf-490e-497b-8a22-a00c9e3f37d9

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_69.hex_c7.Thm_NRR_FiniteIncidenceCycle_IndexHomotopy_zeroCount_eq


set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction
open CoordinateAffineVertexMap
open NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.Transgression
namespace NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.Transgression
theorem _root_.solution
    {hp : Nat.Prime p}
    {F₀ F₁ : CoordinateAffineVertexMap p}
    (H : Transgression hp F₀ F₁) :
    (PrimeOrbitCycle.orbitCycle hp).zeroCount (positiveIndex hp F₀) =
      (PrimeOrbitCycle.orbitCycle hp).zeroCount (positiveIndex hp F₁) := by
  exact (FiniteIncidenceCycle.IndexHomotopy.mk H.facetIndex H.index_difference).zeroCount_eq
end NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.Transgression
