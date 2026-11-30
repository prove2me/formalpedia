-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.BaseChange.linearIndependent_of_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:45:46.46313+00:00
-- url     : https://prove2.me/submissions/d2f23404-8bb1-428a-be9f-d20d852ba8b5

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
import Theorems.hex_a8.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_linearDisjoint_algebraicClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
open scoped IntermediateField
namespace GlobalTheory.CompanionTheory.Ar.Num.BaseChange
theorem _root_.solution {F Ω L : Type} [Field F] [CharZero F] [Field Ω] [Field L]
    [Algebra F Ω] [Algebra Ω L] [Algebra F L] [IsScalarTower F Ω L]
    (h : ∀ a : Ω, IsAlgebraic F a → a ∈ Set.range (algebraMap F Ω))
    {ι : Type} {e : ι → L} (he : ∀ i, IsAlgebraic F (e i)) (hli : LinearIndependent F e) :
    LinearIndependent Ω e := by
  have H := linearDisjoint_algebraicClosure (L := L) h
  let a : ι → algebraicClosure F L := fun i => ⟨e i, mem_algebraicClosure_iff.2 (he i)⟩
  have ha : LinearIndependent F a :=
    LinearIndependent.of_comp (algebraicClosure F L).val.toLinearMap hli
  exact H.linearIndependent_left ha
end GlobalTheory.CompanionTheory.Ar.Num.BaseChange
