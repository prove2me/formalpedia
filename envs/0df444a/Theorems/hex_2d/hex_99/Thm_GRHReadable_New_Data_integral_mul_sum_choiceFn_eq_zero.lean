-- Prove2me | Theorems.hex_2d.hex_99.Thm_GRHReadable_New_Data_integral_mul_sum_choiceFn_eq_zero
-- name    : GRHReadable.New.Data.integral_mul_sum_choiceFn_eq_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:43.887132+00:00
-- url     : https://prove2.me/theorems/2d997ef6-cfa4-53c9-9d92-cf5de5ed6870
-- title:
--   GRHReadable.New.Data.integral_mul_sum_choiceFn_eq_zero: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.DescentPair.GRHReadable.New.Fock.GRHReadable.New.Parameters.GRHReadable.New.Rows.GRHReadable.New.WeilData.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.ComplexConjugate _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Rows _root_.Submodule _root_.GRHReadable.New.WeilData _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Fock _root_.GRHReadable.New.DescentPair`):
--
--   ```lean
--   lemma integral_mul_sum_choiceFn_eq_zero (F : D.goodForms (D.spaceW j))
--       (h_orth : ∀ (i : ChoiceIndex j) (ζ : D.SecondFactorClasses →
--           WeylIndexFamily (fun _ : D.Φ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus → ℂ),
--         ∫ g : New.G D.E (D.signsW j), (F : New.G D.E (D.signsW j) → ℂ) g * choiceFn j i g *
--           thetaKernelPairing j ζ g ∂(D.spaceW j).quotMeasure = 0)
--       (h_int : MeasureTheory.Integrable (holMinorsPi (D.signsW j) (kernelWeight j)))
--       (c : ChoiceIndex j → ℂ) (g : New.G D.E (D.signsW j)) :
--       ∫ h : GInf D.E (D.signsW j), (F : New.G D.E (D.signsW j) → ℂ) (g * (h, 1)) *
--         (∑ i : ChoiceIndex j, c i * choiceFn j i (g * (h, 1))) *
--         holMinorsPi (D.signsW j) (kernelWeight j) h = 0
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.G`, `GRHReadable.New.GInf`, `GRHReadable.New.Gf`, `GRHReadable.New.USign`, `GRHReadable.New.instMeasurableSpaceMatrix_solutions` and `GRHReadable.New.signMatrix` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.WeylIndexFamily` and `GRHReadable.New.instDecidableEqInfinitePlace_solutions` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.stdSpace`, `GRHReadable.New.CMType` and `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.measureSpaceU` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.instIsHermitianInvolutionSignMatrix` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.instIsLevelPrincipalLevelOfFactNeRingOfIntegersOfNat` and `GRHReadable.New.principalLevel` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Space.quotMeasure` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.holMinorsPi` (definitions bundle `GRHReadableT050` of this split); `GRHReadable.New.Space.hasFiniteType_of_isLevel` (definitions bundle `GRHReadableT063` of this split); `GRHReadable.New.Modulus.ResidueRing` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Space.Form` and `GRHReadable.New.Space.formSubmodule` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Modulus.instFintypeResidueRing` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.StdClasses` (definitions bundle `GRHReadableT108` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex`, `GRHReadable.New.Data.piM`, `GRHReadable.New.Data.t` and `GRHReadable.New.Data.Φ` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.instFintypeStdClasses` and `GRHReadable.New.DescentPair` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.CarrierIndex`, `GRHReadable.New.Data.ChoiceIndex`, `GRHReadable.New.Data.FirstFactorIndex`, `GRHReadable.New.Data.FlatIndex`, `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.PadIndex`, `GRHReadable.New.Data.RowChoice`, `GRHReadable.New.Data.goodForms`, `GRHReadable.New.Data.paramW`, `GRHReadable.New.Data.principalForms`, `GRHReadable.New.Data.reducedHalfGap`, `GRHReadable.New.Data.signsW`, `GRHReadable.New.Data.spaceW` and `GRHReadable.New.Data.untwistedModulus` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.SecondFactorClasses`, `GRHReadable.New.Data.SecondFactorIndex` and `GRHReadable.New.Data.untwistedDescentPair` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.fact_piM_pow_ne_zero` (definitions bundle `GRHReadableT159` of this split); `GRHReadable.New.Data.choiceFn` (definitions bundle `GRHReadableT172` of this split); `GRHReadable.New.Data.kernelWeight` and `GRHReadable.New.Data.thetaKernelPairing` (definitions bundle `GRHReadableT175` of this split).
--
--   **Used by.** The proofs of `GRHReadable_New_Data_eq_zero_of_integral_choiceFn_thetaKernelPairing` and `GRHReadable.New.Rows.periodLift_injective` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_30.hex_87.Def_GRHReadableT172
import Definitions.hex_b8.hex_29.Def_GRHReadableT175

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Data

section Separation

open _root_.ComplexConjugate _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Rows _root_.Submodule _root_.GRHReadable.New.WeilData _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Fock _root_.GRHReadable.New.DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable {j}

seal Finset.sum in
lemma integral_mul_sum_choiceFn_eq_zero (F : D.goodForms (D.spaceW j))
    (h_orth : ∀ (i : ChoiceIndex j) (ζ : D.SecondFactorClasses →
        WeylIndexFamily (fun _ : D.Φ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus → ℂ),
      ∫ g : New.G D.E (D.signsW j), (F : New.G D.E (D.signsW j) → ℂ) g * choiceFn j i g *
        thetaKernelPairing j ζ g ∂(D.spaceW j).quotMeasure = 0)
    (h_int : MeasureTheory.Integrable (holMinorsPi (D.signsW j) (kernelWeight j)))
    (c : ChoiceIndex j → ℂ) (g : New.G D.E (D.signsW j)) :
    ∫ h : GInf D.E (D.signsW j), (F : New.G D.E (D.signsW j) → ℂ) (g * (h, 1)) *
      (∑ i : ChoiceIndex j, c i * choiceFn j i (g * (h, 1))) *
      holMinorsPi (D.signsW j) (kernelWeight j) h = 0 := by
  sorry

end Separation

end New.Data
end GRHReadable
end
