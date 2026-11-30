-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_mem_ball_avoiding_all_of_vectorBlockCertificates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:16.813572+00:00
-- url     : https://prove2.me/submissions/d2527857-a47c-4fea-9faf-d9cadf5b2e8a

import Definitions.hex_4e.hex_1a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBBadSetNullity
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_ba.hex_64.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBVectorFiberElimination
import Theorems.hex_94.hex_e8.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_hasNullElimination_of_vectorBlockCertificate
import Theorems.hex_c3.hex_7c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_certificate_of_hasNullElimination
import Theorems.hex_03.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_mem_ball_avoiding_all_mixedFaceBadSets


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
theorem _root_.solution
    {p N₀ N₁ M L : Nat}
    (hp : Nat.Prime p)
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (base : Assignment hp C)
    (center : MovableParameterSpace hp C)
    (radius : Real)
    (hball : volume (Metric.ball center radius) ≠ 0)
    (hcert : ∀ κ : MixedFaceCase hp C,
      MixedFaceVectorBlockCertificate hp C base κ) :
    ∃ x ∈ Metric.ball center radius,
      ∀ κ : MixedFaceCase hp C, x ∉ mixedFaceBadSet hp C base κ := by
  apply exists_mem_ball_avoiding_all_mixedFaceBadSets hp C base center radius hball
  intro κ
  apply certificate_of_hasNullElimination hp C base κ
  exact hasNullElimination_of_vectorBlockCertificate hp C base κ (hcert κ)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
