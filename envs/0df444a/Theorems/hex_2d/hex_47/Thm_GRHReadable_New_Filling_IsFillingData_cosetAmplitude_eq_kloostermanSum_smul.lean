-- Prove2me | Theorems.hex_2d.hex_47.Thm_GRHReadable_New_Filling_IsFillingData_cosetAmplitude_eq_kloostermanSum_smul
-- name    : GRHReadable.New.Filling.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:51:49.465025+00:00
-- url     : https://prove2.me/theorems/2d47b461-ffde-52df-876a-12f45615a5f2
-- title:
--   GRHReadable.New.Filling.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Function.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.New.Floors.GRHReadable.New.Floors.FloorGroups.GRHReadable.New.SemilocalField.GRHReadable.Set.GRHReadable.New.Filling`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Function _root_.Function _root_.ComplexOrder _root_.GRHReadable.New.SemilocalField _root_.Measure _root_.MeasureTheory.Measure _root_.Filter _root_.Complex _root_.Function.Complex _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set`):
--
--   ```lean
--   theorem IsFillingData.cosetAmplitude_eq_kloostermanSum_smul [hF : S.IsFillingData T F]
--       [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.IsAdmissible] {side : FullOrCut}
--       {σ : S.G E} {p : ℕ → Eˣ} {c c' : S.Classes} (k : S.latticeStabilizer) (hσ : σ ∈ floorGroup 𝔰.ϱ)
--       (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
--       (h_off : S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ))) :
--       S.cosetAmplitude side c (S.reduction k) c' (weylElem 𝔰.ϱ p * σ) =
--         F.kloostermanSum (S.toPlaces T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)))
--           (S.toPlaces T k) •
--           besselOrbitalIntegral volume
--             (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y))
--             (S.ratToInf (weylElem 𝔰.ϱ p * σ))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.LocField`, `GRHReadable.New.ResField`, `GRHReadable.New.U`, `GRHReadable.New.instMeasureSpaceLocField`, `GRHReadable.New.instStarRing𝔸f`, `GRHReadable.New.isIntegral_rat` and `GRHReadable.New.𝔸f` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape`, `GRHReadable.New.Shape.BesselIndex`, `GRHReadable.New.Shape.MiddleIndex`, `GRHReadable.New.Shape.middleGram` and `GRHReadable.New.Shape.Form.splitGram` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.CMType` and `GRHReadable.New.Shape.Form.G` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.measureSpaceU` and `GRHReadable.New.Shape.k` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.LocProd` and `GRHReadable.New.WeilData` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.Floors.FloorGroups.weylElem` and `GRHReadable.New.Shape.Form.floorGroup` (definitions bundle `GRHReadableT024` of this split); `GRHReadable.Finset.StarStable` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.FullOrCut`, `GRHReadable.New.besselOrbitalIntegral`, `GRHReadable.New.instSemilocalFieldLocProd`, `GRHReadable.New.RealPlace.isHermitianInvolution_J₁` and `GRHReadable.New.Shape.G₁` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Filling`, `GRHReadable.New.instStarRingLocProd`, `GRHReadable.New.Filling.Classes`, `GRHReadable.New.Filling.G`, `GRHReadable.New.Filling.GFin`, `GRHReadable.New.Filling.ResidueGL`, `GRHReadable.New.Filling.ideleM`, `GRHReadable.New.Filling.latticeMiddle`, `GRHReadable.New.Filling.latticeStabilizer`, `GRHReadable.New.Filling.ratMiddle`, `GRHReadable.New.Filling.ratToInf`, `GRHReadable.New.Filling.reduction` and `GRHReadable.New.Filling.translateByClassReps` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Floors.PlaceData` (definitions bundle `GRHReadableT050` of this split); `GRHReadable.New.Floors.IntegralPlace` (definitions bundle `GRHReadableT051` of this split); `GRHReadable.New.integralOff` and `GRHReadable.New.Filling.ratIntegralOff` (definitions bundle `GRHReadableT053` of this split); `GRHReadable.New.Filling.BesselCoord` and `GRHReadable.New.Filling.besselFn` (definitions bundle `GRHReadableT065` of this split); `GRHReadable.New.Filling.IsAdmissible` (definitions bundle `GRHReadableT080` of this split); `GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle` (definitions bundle `GRHReadableT094` of this split); `GRHReadable.New.Filling.IsFillingData`, `GRHReadable.New.Filling.IsIntegralOff` and `GRHReadable.New.Filling.cosetAmplitude` (definitions bundle `GRHReadableT138` of this split); `GRHReadable.New.Filling.toPlaces` and `GRHReadable.New.Floors.PlaceData.kloostermanSum` (definitions bundle `GRHReadableT139` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing` and `GRHReadable_New_Filling_IsFillingData_scaledOrbitalIntegral_smul_eq_cosetAmplitude` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section

attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Function _root_.Function _root_.ComplexOrder _root_.GRHReadable.New.SemilocalField _root_.Measure _root_.MeasureTheory.Measure _root_.Filter _root_.Complex _root_.Function.Complex _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

variable [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

variable [WeilData E]

theorem IsFillingData.cosetAmplitude_eq_kloostermanSum_smul [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] [S.IsAdmissible] {side : FullOrCut}
    {σ : S.G E} {p : ℕ → Eˣ} {c c' : S.Classes} (k : S.latticeStabilizer) (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hp : ∀ a : Fin 𝔰.ϱ, (p a)⁻¹.val ∈ ratIntegralOff T)
    (h_off : S.IsIntegralOff T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ))) :
    S.cosetAmplitude side c (S.reduction k) c' (weylElem 𝔰.ϱ p * σ) =
      F.kloostermanSum (S.toPlaces T (S.translateByClassReps c c' (weylElem 𝔰.ϱ p * σ)))
        (S.toPlaces T k) •
        besselOrbitalIntegral volume
          (fun y : InfinitePlace E → 𝔰.G₁ ↦ WithLp.toLp 2 (S.besselFn side y))
          (S.ratToInf (weylElem 𝔰.ϱ p * σ)) := by
  sorry

end New.Filling
end GRHReadable
end
