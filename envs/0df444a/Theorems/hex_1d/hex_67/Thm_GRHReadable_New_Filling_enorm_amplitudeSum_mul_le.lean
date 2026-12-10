-- Prove2me | Theorems.hex_1d.hex_67.Thm_GRHReadable_New_Filling_enorm_amplitudeSum_mul_le
-- name    : GRHReadable.New.Filling.enorm_amplitudeSum_mul_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:57:24.821358+00:00
-- url     : https://prove2.me/theorems/1d67fa3b-ace1-5323-9374-f5433eaf2791
-- title:
--   GRHReadable.New.Filling.enorm_amplitudeSum_mul_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.Filling`, with `open GRHReadable`, `open _root_.ENNReal _root_.Fin _root_.GRHReadable.Finset _root_.Finset _root_.Module`):
--
--   ```lean
--   lemma enorm_amplitudeSum_mul_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
--       [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c c' : S.Classes} {T T' : Set (S.G E)}
--       (hT : S.IsStable T) (hT' : S.IsStable T')
--       (h_sub : T ⊆ S.remainingTerms) (h_sub' : T' ⊆ S.remainingTerms) {s : S.ResidueGL} :
--       ‖S.amplitudeSum .cut T c s c'‖ₑ * ‖S.amplitudeSum .cut T' c s c'‖ₑ ≤
--         ∑' q : S.nearRepresentativesOver T c s c' × S.nearRepresentativesOver T' c s c',
--           .ofReal (S.unipotentCovolume ^ 2) *
--           .ofReal (S.termSize c c' q.1 * S.termSize c c' q.2)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.isIntegral_rat` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape`, `GRHReadable.New.instDecidableEqInfinitePlace_solutions`, `GRHReadable.New.Shape.BesselIndex` and `GRHReadable.New.Shape.MiddleIndex` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.Core.numInfPlaces` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.HasPrimitiveRoot5040` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.BesselSystem` and `GRHReadable.New.FullOrCut` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.Filling`, `GRHReadable.New.Filling.Classes`, `GRHReadable.New.Filling.G` and `GRHReadable.New.Filling.ResidueGL` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Filling.BesselCoord` (definitions bundle `GRHReadableT065` of this split); `GRHReadable.New.Filling.IsStable` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Filling.IsAdmissible` and `GRHReadable.New.Filling.unipotentCovolume` (definitions bundle `GRHReadableT080` of this split); `GRHReadable.New.Filling.amplitudeSum` (definitions bundle `GRHReadableT083` of this split); `GRHReadable.New.Filling.termSize` (definitions bundle `GRHReadableT138` of this split); `GRHReadable.New.Filling.remainingTerms` (definitions bundle `GRHReadableT139` of this split); `GRHReadable.New.Filling.nearRepresentativesOver` (definitions bundle `GRHReadableT154` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Filling.linkSecondMoment_le_of_le_meetNorm` and `GRHReadable.New.Filling.secondMoment_remainingTerms_le` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_ac.hex_4b.Def_GRHReadableT154

section

attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.ENNReal _root_.Fin _root_.GRHReadable.Finset _root_.Finset _root_.Module

namespace New.Filling

lemma enorm_amplitudeSum_mul_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c c' : S.Classes} {T T' : Set (S.G E)}
    (hT : S.IsStable T) (hT' : S.IsStable T')
    (h_sub : T ⊆ S.remainingTerms) (h_sub' : T' ⊆ S.remainingTerms) {s : S.ResidueGL} :
    ‖S.amplitudeSum .cut T c s c'‖ₑ * ‖S.amplitudeSum .cut T' c s c'‖ₑ ≤
      ∑' q : S.nearRepresentativesOver T c s c' × S.nearRepresentativesOver T' c s c',
        .ofReal (S.unipotentCovolume ^ 2) *
        .ofReal (S.termSize c c' q.1 * S.termSize c c' q.2) := by
  sorry

end New.Filling
end GRHReadable
end
