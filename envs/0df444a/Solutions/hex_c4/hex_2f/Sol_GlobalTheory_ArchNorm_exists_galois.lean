-- Prove2me | solution 1 for GlobalTheory.ArchNorm.exists_galois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:41.48926+00:00
-- url     : https://prove2.me/submissions/74106dcf-28a7-4cc4-85fd-d3d0954d3c4d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_90.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanInfPosLogLe
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_18.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPairCoordinatesConjugateBoundStatement
import Definitions.hex_de.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedThetaStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ArchNorm
namespace GlobalTheory.ArchNorm
theorem _root_.solution (S : Set ℂ) (hS : S.Finite) (h : ∀ x ∈ S, x ∈ Qbar) :
    ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ IsGalois ℚ M ∧ ∀ x ∈ S, x ∈ M := by
  have hint : ∀ x ∈ hS.toFinset, IsIntegral ℚ x := fun x hx =>
    (mem_algebraicClosure_iff.1 (h x (hS.mem_toFinset.1 hx))).isIntegral
  let p : Polynomial ℚ := ∏ x ∈ hS.toFinset, minpoly ℚ x
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx => minpoly.ne_zero (hint x hx)
  have hsp : p.IsSplittingField ℚ (IntermediateField.adjoin ℚ (p.rootSet ℂ)) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have := Polynomial.IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (p.rootSet ℂ)) p
  have := Normal.of_isSplittingField (F := ℚ) (E := IntermediateField.adjoin ℚ (p.rootSet ℂ)) p
  refine ⟨IntermediateField.adjoin ℚ (p.rootSet ℂ), inferInstance, ⟨⟩, fun x hx => ?_⟩
  apply IntermediateField.subset_adjoin
  rw [Polynomial.mem_rootSet]
  refine ⟨hp, ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (hS.mem_toFinset.2 hx) (minpoly.aeval ℚ x)
end GlobalTheory.ArchNorm
