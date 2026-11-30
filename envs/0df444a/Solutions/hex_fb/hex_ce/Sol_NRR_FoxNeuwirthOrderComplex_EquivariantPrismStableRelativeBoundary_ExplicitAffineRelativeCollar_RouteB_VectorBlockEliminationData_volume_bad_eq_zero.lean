-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.VectorBlockEliminationData.volume_bad_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:40:07.83264+00:00
-- url     : https://prove2.me/submissions/2d6ca94c-7dbf-467b-8f12-be56e27eaef1

import Definitions.hex_4e.hex_1a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBBadSetNullity
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_ba.hex_64.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBVectorFiberElimination
import Theorems.hex_7d.hex_3a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_volume_prod_eq_zero_of_fiberwise_eq_zero

set_option autoImplicit true
open NRR
open MeasureTheory
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
open EquivariantPrismGenericPerturbation
attribute [instance]
  VectorBlockEliminationData.instMeasureSpaceRest
  VectorBlockEliminationData.instSFiniteVolumeRest
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
namespace VectorBlockEliminationData
theorem _root_.solution
    {p : Nat} (D : VectorBlockEliminationData p) :
    ((volume : Measure D.Rest).prod volume) D.badInSplitCoordinates = 0 := by
  letI : MeasureSpace D.Rest := D.instMeasureSpaceRest
  letI : SFinite (volume : Measure D.Rest) := D.instSFiniteVolumeRest
  exact volume_prod_eq_zero_of_fiberwise_eq_zero
    (volume : Measure D.Rest) volume D.badInSplitCoordinates
    D.measurable_bad D.fiber_null
end VectorBlockEliminationData
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
