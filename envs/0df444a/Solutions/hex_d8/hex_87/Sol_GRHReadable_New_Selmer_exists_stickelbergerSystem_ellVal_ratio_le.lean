-- Prove2me | solution 1 for GRHReadable.New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:12:19.408175+00:00
-- url     : https://prove2.me/submissions/3fbd0640-9553-40b3-a4ff-6edbc8ca3491

import Mathlib
import Definitions.hex_10.hex_a1.Def_GRHReadableT186
import Definitions.hex_89.hex_e5.Def_GRHReadableT187
import Theorems.hex_87.hex_29.Thm_GRHReadable_New_Data_CriticalPair_integralAlgebraicPart_insert
import Theorems.hex_0d.hex_a6.Thm_GRHReadable_New_Data_CriticalPair_integralAlgebraicPart_ne_zero
import Theorems.hex_0e.hex_2b.Thm_GRHReadable_New_Data_CriticalPair_ratio_eq_integralAlgebraicPart_div

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.Basic
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.det_star _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of U(1) of a CM field: existence, weights and conjugates

This file studies characters of the idele group and of the unitary group `U(1)` of a CM field `E`.
Here `U(1)(𝔸)` is `unitary (𝔸 E)`, the group of adeles `u` with `u ū = 1`, and `(u : 𝔸 E).fst` and
`(u : 𝔸 E).snd` are the archimedean and finite components of `u`. `New.integralU1 S` denotes the
points with integral finite part that are 1 modulo the places of a finite set `S`. `μ.HasWeight e ψ`
says that `μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for integral `u` and that `ψ_w = 1` for almost
all `w`.

## Main definitions and results

* `New.AutChar`: continuous unitary characters of `U(1)(𝔸) = {u | u ū = 1}` trivial on the elements
  that come from `E`.
* `New.AdelicU1ClassGroup`, `New.finite_u1_classGroup`: the class group of level `S`, the quotient
  of `U(1)(𝔸)` by the join of the rational points `New.rationalU1` and `New.integralU1 S`, is
  finite.
* `New.AutChar.exists_hasWeight_of_prod_eq_one`: a character of weight `e` and tame part `ψ` exists
  if the formula defining `μ.HasWeight e ψ` is trivial on the integers of `E` of norm one (these
  integers are roots of unity, by `New.pow_torsionOrder_eq_one`).
* `New.AutChar.tameChars`, `New.AutChar.exists_mem_tameChars`,
  `New.AutChar.exists_classGroup_char_eq_of_hasWeight_zero`, `New.AutChar.finite_tameChars`: the
  characters of weight 0 and level `S` are those of the class group, and they are finitely many.
* `New.AutChar.finite_setOf_hasWeight`: there are finitely many characters of a given weight and
  tame part.
* `New.AutChar.HasWeight.exists_conj`: for an automorphism σ of ℂ that permutes the embeddings of
  the CM type, σ ∘ μ on points with archimedean component 1 extends to a character with permuted
  weight and tame part σ ∘ ψ.

Notions from other files:
* `New.𝔸`: The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the ring `𝔸f E` of
  finite adeles (whose units are the finite ideles): the adele ring of E when E is totally complex.
* `New.Ô`: The ring of finite adeles of E that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Hecke characters and characters of U(1), with base change

* `New.HeckeChar`: unitary Hecke characters, trivial on principal ideles.
-/

/-!
## Rational and integral points of U(1) and its class group

* `New.integralU1`: the points with integral finite part that are 1 modulo each place of a finite
  set S; an open subgroup (`New.isOpen_integralU1`).
* `New.exists_snd_div_divStar_finIdeleIncl_eq_one`: by Hilbert 90, the finite part of every point is
  y / ȳ for a finite idele y.
* `New.exists_eq_mul_star`, `New.divStar_surjective`: Hilbert 90 for a field with an involution,
  and for the ideles.
-/

/-!
## Characters of given weight and tame part

* `New.AutChar.HasWeight.exists_pow_eq_prod`: a power of a value at a finite idele is algebraic,
  explicitly.
-/

section CharacterExistence

open _root_.NumberField _root_.Units _root_.NumberField.Units _root_.QuotientGroup _root_.Unitary _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Circle _root_.Circle _root_.CStarRing _root_.GRHReadable.Function _root_.Function

namespace New

variable {E : Type*} [Field E] [CMType E] {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  (u : unitary (𝔸 E)) {S : Finset (FinPlace E)} {μ ν : AutChar E} {e e' : InfinitePlace E → ℤ}

namespace AutChar

/-! ### Weight and tame part under the group operations -/

/-! ### Existence and finiteness -/

/-- Let `χ` be a complex character of the class group `U(1)(𝔸) / (rationalU1 ⊔ integralU1 S)` of
level `S`. Its pullback to `U(1)(𝔸)` is a continuous unitary character of weight 0 whose tame part
is trivial outside `S`. That is, some pair `(μ, ψ)` in `New.AutChar.tameChars S` has `μ u = χ ↑u`
for all `u`, where `↑u` is the class of `u`. -/
lemma exists_mem_tameChars (χ : unitary (𝔸 E) ⧸ (rationalU1 ⊔ integralU1 S) →* ℂ) :
    -- `μ.val.fst` is the character of the pair `μ`, and `↑u` is the class of `u`
    ∃ μ : tameChars S, ∀ u : unitary (𝔸 E),
      ((μ.val.fst : unitary (𝔸 E) →ₜ* Circle) u : ℂ) = χ ↑u := by
  classical
  -- χ kills the integral points that are 1 modulo `S`, so on integral points it comes from a
  -- character θ of the product of the residue unit groups at `S`, that is, from a family φ.
  obtain ⟨θ, -, hθ⟩ :
      ∃ θ : (∀ w : S, (ResField (w : FinPlace E))ˣ) →* ℂˣ,
        ⊥ ≤ θ.ker ∧
        ∀ u : integralU1 (∅ : Finset (FinPlace E)),
          θ (fun w ↦ reduceU1 (w : FinPlace E) u) = χ.toHomUnits (u : unitary (𝔸 E)) := by
    refine exists_monoidHom_extend (.pi fun w : S ↦ reduceU1 (w : FinPlace E))
      ((χ.toHomUnits.comp (mk' _)).domRestrict _) ⊥ fun u hu ↦ ?_
    -- `u` reduces to 1 at every place of `S`, so it lies in `integralU1 S`, which χ kills.
    have h_mem : (u : unitary (𝔸 E)) ∈ integralU1 S := ⟨snd_mem_Ô_of_mem_integralU1 u.2,
      fun w hw ↦ congrArg Units.val (congrFun (Subgroup.mem_bot.1 hu) ⟨w, hw⟩)⟩
    exact ext (le_comap_mk' _ χ.ker (mem_sup_right h_mem))
  let e_pi := Pi.monoidHomMulEquiv (fun w : S ↦ (ResField (w : FinPlace E))ˣ) ℂˣ
  obtain ⟨φ, rfl⟩ := e_pi.symm.surjective θ
  -- The tame part is φ on `S` and trivial elsewhere.
  let ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ := updateFinset 1 S fun w ↦ .ofUnitHom (φ w)
  have hψ : ∀ w : FinPlace E, w ∉ S → ψ w = 1 := by simp +contextual [ψ, updateFinset]
  have h_rat : rationalU1 ≤ (χ.comp (mk' _)).ker := le_sup_left.trans (le_comap_mk' _ χ.ker)
  have h_formula : ∀ (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).snd ∈ Ô E),
      χ.comp (mk' _) u = (∏ v : InfinitePlace E, (u : 𝔸 E).fst v ^ (0 : InfinitePlace E → ℤ) v) *
        ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u : 𝔸 E).snd, hu⟩) := by
    intro u hu
    -- At `u`, χ is θ at the reductions of `u`, that is, the product of the `φ_w` over `S`.
    have hu_int : u ∈ integralU1 (∅ : Finset (FinPlace E)) := mem_integralU1_empty_of_snd_mem_Ô hu
    have h_χ_u : χ.comp (mk' _) u =
        (e_pi.symm φ (fun w ↦ reduceU1 (w : FinPlace E) ⟨u, hu_int⟩) : ℂ) :=
      (congrArg Units.val (hθ ⟨u, hu_int⟩)).symm
    rw [finprod_tame_eq_prod_reduceU1 u hψ, h_χ_u]
    simp [e_pi, ψ, updateFinset, ← S.prod_coe_sort, Pi.monoidHomMulEquiv]
  obtain ⟨μ, hμ, hμχ⟩ := exists_hasWeight (e := 0) _ h_rat hψ h_formula
  exact ⟨⟨(μ, ψ), hμ, hψ⟩, hμχ⟩

end AutChar

end New

end CharacterExistence

/-! ## Galois conjugates of characters of U(1) -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs

This file studies how inertia and Frobenius elements act on roots of unity and on roots of a
uniformiser over a henselian local field, and in particular over `ℚ_p`. Over `ℚ_ℓ`, with `G_ℓ`
(`New.Gp ℓ`) its absolute Galois group, a Frobenius for `q` raises roots of unity of order prime to
`ℓ` to the `q`-th power, and inertia fixes them. For Weil pairs, degrees add under products and are
determined by the Galois element.

## Main definitions and results

* `New.Cohomology.exists_inertia_smul_eq_of_orbit_subset`,
  `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`: inertia is transitive on the roots of an
  Eisenstein polynomial, in particular on the `n`-th roots of `π`.
* `New.IsLocalGalois.tame_inertia`: the tame theorem. Characters of inertia of order prime to the
  residue characteristic are governed by the action on an `n`-th root `y` of a uniformiser `π`.
  Its three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
  `New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
  `New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.
* `New.Selmer.apply_eq_pow_of_isFrob`: a Frobenius for `q` (`New.IsFrob`) raises a root of unity of
  order prime to `ℓ` to the `q`-th power.
* `New.Selmer.exists_inertia_cyclotomicGp_eq`: every natural number prime to `p` is a value of the
  `p`-adic cyclotomic character on inertia. Inertia permutes the primitive `p ^ (k + 1)`-th roots of
  unity transitively, and `New.Selmer.exists_cyclotomicGp_eq_of_isClosed` passes to the limit by
  compactness.
* `New.Period.IsWeilPair.eq_pow_of_isFrob`: for a homomorphism `j` from a group `Γ` to the absolute
  Galois group of `ℚ_p` and a Weil pair `(j s, m)`, the element `j s` determines `p ^ m`.

Notions from other files:
* `New.IsLocalGalois`: Γ = Gal(Ω/k), with Ω algebraically closed of characteristic 0, stabilises A,
  and A ∩ k is a discrete valuation ring with finite residue field. So k is a henselian local field.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Tame characters of inertia and roots of a uniformiser

`A` is a valuation ring of the algebraically closed field `Ω`; `A x` means `A.valuation x`, and
`valuationVia k A π` is `A` of the image of `π` in `Ω`, and `A.valuation` is written
multiplicatively: value `1` means a unit of `A`, value below `1` the maximal ideal.
-/

namespace New

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.IsSepClosed _root_.MulAction _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Set _root_.Set _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {Γ k Ω : Type*} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.val) {s : Γ} (hs : s ∈ inertiaGroup Γ A)
  {n : ℕ} (hn : A.valuation n = 1) {y : Ω} (hy : y ^ n = algebraMap k Ω π)

namespace Cohomology

/-! ### Inertia and roots of order prime to the residue characteristic -/

include hs hn hy

/-- Let `s` lie in the inertia group of `A` (`hs`), `n` be a unit of `A` (`hn`) and `y ^ n = π`
with `π` in `kˣ` (`hy`). Then `s ^ i • y / y = (s • y / y) ^ i` for every natural number `i`. -/
lemma inertia_pow_smul_div [SMulCommClass Γ k Ω] (i : ℕ) : s ^ i • y / y = (s • y / y) ^ i := by
  induction i with
  | zero => simp [ne_zero_of_tame_root hn hy]
  | succ i ih =>
    -- `s ^ i • y` is another `n`-th root of `π`, so `s` multiplies it by `s • y / y`.
    have root : (s ^ i • y) ^ n = algebraMap k Ω π := by simp [← smul_pow', hy]
    rw [pow_succ', mul_smul, smul_root_eq_ratio_mul hs hn hy root, mul_div_assoc, ih, pow_succ']

end Cohomology

/-! ### Transitivity of inertia on roots of a uniformiser -/

/-! ### The tame theorem -/

end New

/-!
## Weil pairs: products, powers and uniqueness of the degree

`New.Period.IsWeilPair s m` says that `s` in the absolute Galois group of `ℚ_p` acts on the residue
field of `ℚ̄_p` as `x ↦ x ^ (1 / p ^ m)`. The lemmas concern elements `j s`, where `j` is a
homomorphism from a group `Γ` to this Galois group.
-/

/-!
## Inertia and roots of unity of order prime to p

Over `ℚ_p`, inertia fixes the roots of unity of order prime to `p`
(`New.Selmer.apply_eq_self_of_mem_inertiaGroup`). For `f ≠ 0` the natural number `p ^ f - 1` is such
an order: it is nonzero (a `NeZero` instance) and prime to `p` (`New.Selmer.not_dvd_pow_sub_one`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.ArtinMap
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.IsProGalois end GRHReadable.New.IsProGalois
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local and global Artin maps, algebraic Hecke characters and tame inertia

The file defines the local Artin map `New.artinAt` with values in `Γ^ab`, the global Artin map
`New.artinMap` of a number field `K`, and algebraic Hecke characters. In the parts on number fields,
`Γ` is the Galois group (`IsProGalois Γ K Ω`) of an algebraically closed field `Ω` over `K`; `Ω` has
no binder here (it is fixed elsewhere), and `New.ClosurePlace` is the type of valuation subrings of
`Ω`. For a local field, the file shows that the local Artin map sends uniformisers to inverse
Frobenii. At a place of a number field, it proves the main properties of the local Artin map
`New.localArtin`: the defining formula, compatibility with norms, its image, its relation to
`New.artinAt`, and tame inertia.

## Main definitions and results

* `New.artinAt`: the local Artin map at `v`, with values in the topological abelianisation of `Γ`.
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the abelianised Galois
  group. It is chosen (`Classical.epsilon`) so that each character of `Γ` takes on it the product of
  its values on the local Artin maps. This file does not prove that such a map exists;
  `New.abelianLift_artinMap_eq_finprod_of_exists` gives the product formula when one does.
* `New.algHeckeChars`, `New.AlgHeckeChar`: algebraic Hecke characters, as characters of the finite
  ideles (`New.AlgHeckeChar.character`) together with their infinity type
  (`New.AlgHeckeChar.infinityType`).
* `New.IsPlaceOver.isLocalArtin_localArtin`: the formula holds; the local theory in `ℚ̄_p` then
  applies.
* `New.IsTameGenerator`, `New.IsPlaceOver.exists_eq_pow_and_apply_conj_eq_pow`: tame generators of
  inertia, and the values on inertia of a homomorphism of exponent prime to `w`.
* `New.IsPlaceOver.tameGenerator`, `New.IsPlaceOver.tame_inertia`,
  `New.IsPlaceOver.exists_isTameUnit`: a chosen tame generator, and a unit of `K_w`
  whose symbol it is and whose residue generates the units of the residue field.

Notions from other files:
* `New.localArtin Γ A w`: a chosen homomorphism from `K_w^×` to the topological abelianisation of
  the decomposition group of `A`, pinned down on `K^×` by `New.IsLocalArtin`.
* `New.IsCompletionEmb w p Γ A j`: embeddings of `K_w` and of `Ω` (by `j`) in `ℚ̄_p` that induce `A`
  and make the decomposition group of `A` the Galois group of `ℚ̄_p` over `K_w`.
* `New.IsLocalArtin`: The homomorphism `f : Lˣ → Γ^ab` satisfies `New.Cohomology.classOfInvariant (χ
  (f x)) = −(δχ ∪ x)` for all continuous characters `χ` and all `x` in `Lˣ`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring `A` of `Ω` lies over the prime `w` of `K`: an integer of
  `K` is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.

## Relation to the literature

Known result: Local class field theory, with Brauer invariant, Artin map, norms and tame symbol. It
is proved for henselian fields such as fixed fields of decomposition groups, with the norm index in
prime degree coming from Tate's lemma on the Herbrand quotient. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Places.LocalFields`.
-/

noncomputable section

/-!
## The global Artin map and algebraic Hecke characters

* `New.star_locIdele`: complex conjugation of a CM field carries an idele with one component at `v`
  to the idele with the conjugate component at the conjugate place.
-/

/-!
## The local Artin map on uniformisers

One property of a homomorphism `F` with `New.IsLocalArtin Γ k A F`, the local Artin map of a local
field `k` with absolute Galois group `Γ` (`New.IsLocalGalois`).
-/

/-!
## The local Artin map at a place of a number field

Let `A` be a valuation subring of an algebraically closed `Ω` over the prime `w` of a number field
`K`, with decomposition group `D`. The map `New.localArtin` goes from `K_w^×` to `D^ab` and is
pinned down by `New.IsLocalArtin`: writing `Art` for `New.localArtin Γ A w`,
`χ (Art x) = -inv (χ, x)`, where `inv` is the local invariant (`New.Cohomology.classOfInvariant`
read backwards); so uniformisers go to inverse Frobenii.

`Γ` is the Galois group of `Ω / K`, and `(χ, x)` is the class `cyclicClass _ χ x` in `H²(D, Ω^×)`.
Valuations are multiplicative: `Valued.v x = exp (-n)` says that `x` has order `n` at `w`.
`New.FinPlace.q w`, written `w.q` or `q`, is the number of elements of the residue field.
-/

namespace New

open _root_.Filter _root_.WithZero _root_.Units _root_.Module _root_.LinearMap _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.DFunLike _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.IsProGalois _root_.Valued
open scoped _root_.Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-! ### Continuity of homomorphisms on `K_w^×` -/

namespace IsPlaceOver

open _root_.GRHReadable.Valuation _root_.Valuation

variable {K : Type} [Field K] [NumberField K] {w : FinPlace K}
variable [Algebra K Ω] {A : ClosurePlace}
variable (h : IsPlaceOver A w) [IsGalois K Ω]

include h

/-- For every `n` that is a unit at `A`, the tame generator multiplies some `n`-th root `y` of a
uniformiser `π` of `K` at `A` by a primitive `n`-th root of unity. -/
lemma exists_isPrimitiveRoot_tameGenerator_smul_div {n : ℕ} (hn : A.valuation n = 1) :
    ∃ (π : Kˣ) (y : Ω), IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧
      IsPrimitiveRoot (h.tameGenerator • y / y) n :=
  h.exists_tameGenerator.choose_spec n hn

/-- Let the valuation subring `A` of `Ω` lie over the finite place `w` of the number field `K`, with
`Ω / K` Galois. Then some unit `u` of `K_w` lies in the valuation ring, has local Artin symbol equal
to the tame generator at `A`, and has a residue that generates the multiplicative group of the
residue field (`New.IsPlaceOver.IsTameUnit`).

A consequence of local reciprocity (units correspond to inertia). Weaker than the tame symbol
formula (Serre, Local Fields, XIV), which determines the residue of such a unit; here it is only
shown to be a generator. -/
lemma exists_isTameUnit : ∃ u : (LocField w)ˣ, h.IsTameUnit u := by
  -- Take a unit `u` with symbol `γ = h.tameGenerator` and a root `y ^ (q - 1) = π`. By
  -- `valuation_sub_lt_one_iff_of_localArtin_eq`, `u ^ d ≡ 1` forces `(γ y / y) ^ d = 1`, so the
  -- residue of `u` has order at least `q - 1`.
  have hq : A.valuation (w.q - 1 : ℕ) = 1 := by
    simp [map_sub_eq_of_lt_right, h.valuation_q_lt_one]
  let γ : decompGroup Gal(Ω/K) A := ⟨h.tameGenerator, h.tameGenerator.property.left⟩
  obtain ⟨u, hu : v u.val = 1, hu_art : localArtin Gal(Ω/K) A w u = γ⟩ :=
    h.exists_localArtin_eq_of_mem_inertiaGroup h.tameGenerator.property
  obtain ⟨π, y, hπ, hy, h_prim : IsPrimitiveRoot (γ • y / y) (w.q - 1)⟩ :=
    h.exists_isPrimitiveRoot_tameGenerator_smul_div hq
  have hu_mem : u ∈ (LocInt w).unitGroup := (mem_unitGroup_iff ..).mpr hu
  let r : (ResField w)ˣ := (LocInt w).unitGroupToResidueFieldUnits ⟨u, hu_mem⟩
  let d : ℕ := orderOf r
  have u_cong : v ((u ^ d).val - algebraMap K (LocField w) 1) < 1 :=
    residue_eq_iff_valuation_sub_lt_one.mp (val_inj.mpr (pow_orderOf_eq_one r))
  have root_cong : A.valuation ((γ • y / y) ^ d - 1) < 1 := by
    rw [← inertia_pow_smul_div (s := γ) h.tameGenerator.property hq hy d,
      ← map_one (algebraMap K Ω)]
    exact (h.valuation_sub_lt_one_iff_of_localArtin_eq hπ (s := γ ^ d) (u := u ^ d)
      (by simp [hu]) (by simp [hu_art]) hy).mp u_cong
  -- Roots of unity of order dividing `q - 1` are distinct modulo the maximal ideal.
  have root_eq : (γ • y / y) ^ d = 1 := eq_of_val_sub_lt_one hq
    (by rw [pow_right_comm, h_prim.pow_eq_one, one_pow]) (one_pow _) root_cong
  have card_le : Nat.card (ResField w)ˣ ≤ Nat.card (zpowers r) := by
    rw [Nat.card_zpowers, Nat.card_units, card_ResField]
    exact Nat.le_of_dvd (orderOf_pos r) (h_prim.dvd_of_pow_eq_one d root_eq)
  exact ⟨u, hu_mem, hu_art, (eq_top_iff' _).mp (eq_top_of_le_card _ card_le), hu⟩

end IsPlaceOver

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.PadicLimitsValuation
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraicity from ℓ-adic bounds, roots of unity as limits, and the ℓ-adic valuation

This file proves three groups of facts. `New.isAlgebraic_of_norm_complexToCp_le` shows that a
complex number that stays ℓ-adically bounded under all isomorphisms ℂ ≅ ℚ̄_ℓ, for one prime ℓ, is
algebraic. The second section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d); the third collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` of norm 1 with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.
* `New.CoeffRing.eventually_exists_isPrimitiveRoot`: all large O hold a primitive k-th root of
  unity.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

/-!
## An ℓ-adic criterion for algebraicity of complex numbers

A transcendental number can be sent to any transcendental element of `PadicAlgCl ℓ` by
`New.exists_ringEquiv_extend`, and these elements have unbounded norm.
-/

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

section Valuation

open _root_.IsDiscreteValuationRing _root_.Real _root_.ENNReal _root_.NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

/-- The valuation v = `ellVal` is antitone in the norm: if `‖y‖ ≤ ‖x‖`, then v(x) ≤ v(y). -/
lemma ellVal_le_ellVal (h_le : ‖y‖ ≤ ‖x‖) : ellVal x ≤ ellVal y := by
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  rw [ellVal, ellVal, ite_eq_right (hy_pos.trans_le h_le).ne', ite_eq_right hy_pos.ne']
  gcongr
  exact mod_cast (Fact.out : ℓ.Prime).one_lt

end Valuation

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.GaussValuation
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Gauss valuation of a polynomial over the ring of integers of ℚ̄_ℓ

The function `New.ellVal` agrees with the valuation `v` only on integral elements of `ℚ̄_ℓ`, so
almost everything is stated over their ring `ℤ̄_ℓ`. The first sections collect the rules of `v`
there and show that monic polynomials split, that every nonnegative rational number is the valuation
of some element, and that the residue field is algebraically closed. For a rational number `ρ ≥ 0`,
called the radius, and `g = ∑ y_i Y ^ i` put `v_ρ(g) = min_i (v(y_i) + ρ i)`.

* `New.Selmer.gaussVal`, `New.Selmer.gaussVal_le_eval`: `v(g(y)) ≥ v_ρ(g)` if `v(y) ≥ ρ`.
* `New.Selmer.exists_forall_ellVal_eval_eq_gaussVal`: for finitely many polynomials equality holds
  at one such point.
* `New.Selmer.gaussVal_mul`, `New.Selmer.gaussVal_eq_add_sum_roots`: `v_ρ` is additive on products,
  and it is given by `v₀(g)` and the valuations of the integral roots.
* `New.Selmer.exists_one_add_pow_eq`: a solution of `(1 + x') ^ j = 1 + x` of large valuation.
* `New.Selmer.le_ellVal_geom_sum`, `New.Selmer.ellVal_pow_sub_one_le`: bounds for the valuations of
  geometric sums of elements near `1` and of `ζ ^ j - 1` for roots of unity `ζ` of `ℓ`-power order.

Notions from other files:
* `New.ellVal`: the valuation `v` on `ℚ̄_ℓ` with `v ℓ = 1`, cut off below at `0`; `New.intQpBar ℓ`
  is the ring `ℤ̄_ℓ` of integral elements, and `x.1` is `x` as an element of `ℚ̄_ℓ`.
* `New.ThePrime ℓ`: `ℓ` is prime.

## Relation to the literature

Known result: Gauss norms and Gauss's lemma for polynomials over the integral elements of ℚ̄_ℓ.
Source: Bosch, Güntzer, Remmert, Non-Archimedean Analysis.
-/

noncomputable section

namespace New.Selmer

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing

open scoped _root_.GRHReadable.NNReal _root_.NNReal _root_.ENNReal _root_.NNRat

variable {ℓ : ℕ} [ThePrime ℓ] {ι : Type*} {ρ ρ' : ℚ≥0}

/-! ### The valuation on integral elements -/

lemma ellVal_congr_norm {x y : PadicAlgCl ℓ} (h_norm : ‖x‖ = ‖y‖) : ellVal x = ellVal y :=
  le_antisymm (ellVal_le_ellVal h_norm.ge) (ellVal_le_ellVal h_norm.le)

/-! ### Roots of monic polynomials -/

/-! ### The Gauss valuation -/

/-! ### The Gauss valuation and the roots -/

/-! ### Powers of elements near `1`, geometric sums and roots of unity -/

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.AuxiliaryPair
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Descent pairs: descent data for theta lifts to definite unitary groups

This file sets up the theta lift from U(W), with W of rank r, to the definite group U(V), with
V = `New.stdSpace` of rank n > r, and the descent from V to W. One structure, `New.DescentPair`,
holds the data: the places of the level, the space W, an embedding of the indices of its basis into
those of V, a numbering of its basis vectors, the numbers of columns k⁺ and k⁻, and a character of
U(1)(𝔸) with its weight and tame part. The level sits at two finite families of split places
(`New.LevelPlaces`): M, the chosen places `chosenPlace`, and Q, the places `twistPlace` of the
twist. The residue field at w is k_w = `New.ResField w`. The finite datum Ψ_bl ⊗ vac is a vector of
the Weil representation `New.pairWeil` on `Hom(W, V)`: the block datum Ψ_bl, a function of the
reductions of a matrix at M and Q, with the vacuum at the other finite places.

For a descent pair `O`, the character of the descent datum is `O.u1Char`, with weight `O.weight` and
tame part `O.tamePart`. The highest weight of the forms on V is `(O.columnCount, O.detExp)`, given
by numbers of columns. Vectors of the representation of this weight are written ξ, and forms on V
are written Ξ.

## Main definitions and results

* `New.DescentPair`: the data of a descent pair; `New.DescentPair.FormV`: its forms on V, with the
  action `New.DescentPair.formAction` of ∏_M GL_r and the Hecke polynomial
  `New.DescentPair.heckePolyOnForms`.
* `New.DescentPair.fockPoly`, `New.DescentPair.blockDatum`, `New.DescentPair.conjKernel`,
  `New.DescentPair.normalizedDescent`: the Fock polynomial of a vector, the finite datum Ψ_bl ⊗ vac,
  the conjugate theta kernel as a linear form on weight vectors, and the normalized descent from
  forms on V to functions on U(W)(𝔸).
* `New.DescentPair.blockDatum_eq_sum_modDatum`: Ψ_bl ⊗ vac is the sum of the translates of Ψ¹ ⊗ vac,
  with Ψ¹ = `New.DescentPair.identityBlockIndicator`, by lifts (`New.LevelPlaces.twistResidueLift`)
  of the inverses of the elements of `∏ GL(k_w)` over `Q` (`New.LevelPlaces.TwistGL`).
* `New.DescentPair.paramV`, `New.DescentPair.isHCParam_paramV`: the doubled parameter `l'` of the
  weight of forms on `V`.
* `New.DescentPair.FitsParams`: the data of a descent pair `O` are those of a parameter `l` on `W`
  and `l'` on `V`.
* `New.DescentPair.FitsParams.exists_isJointHarmonic`, `New.DescentPair.FitsParams.isEdge`: then the
  polynomial of the highest vector is a product of joint harmonics (staircases of minors), so it is
  an edge from `l` to `l'`.
* `New.DescentPair.normalizedDescent_eq_smul_star_lift_swap`: the normalized descent
  `New.DescentPair.normalizedDescent`, defined by a class sum, is a multiple of the descent by the
  datum of the highest vector, the conjugate of the transposed lift (`New.Space.lift` from `V` to
  `W`) of the conjugate form.

Notions from other files:
* `New.levelOf w H`: the subgroup of K₀ = `New.stdLevel` of the elements whose reductions at the
  places `w i` form an element of H.
* `New.levelSpace π K χ`: the vectors on which each k in K acts through π by the scalar χ(k).
* `New.HasHeckePolynomial π hw p y`: y is spherical at the split place w, and the Hecke polynomial
  at T acts on it by p(T).
* `New.IsJointHarmonic`: a nonzero polynomial that is highest, of the lowest K-types, for the row
  and the column actions and harmonic in both directions.

## Relation to the literature

See `Lib.Adelic.Unitary.CongruenceLevels` for sources.
-/

noncomputable section

namespace New

/-!
## Descent pairs, their level and their lifts

Block 0 is the image of the embedding r ↪ n, block 1 the rest (`New.rangeParabolic`).

* `New.DescentPair.HasLiftHeckePolynomial`: a form on V has the Hecke polynomials of a lift of a
  given eigensystem.
-/

section DescentPair

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.ComplexConjugate _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Rows _root_.Sum

/-! ### Descent pairs and their forms on V -/

namespace DescentPair

/-! ### The theta kernel and the normalized descent -/

/-! ### Hecke polynomials -/

end DescentPair

end DescentPair

/-!
## The block datum as a sum of translates, and the action of the level on it

In this section `n` indexes the basis of `W` and `n'` that of `V`.

* `New.DescentPair.identityBlockIndicator`: the function Ψ¹, which is Ψ_bl with the character of the
  determinant at each place of `Q` replaced by the indicator of the identity block.
-/

section AuxDatumLaw

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.LevelPlaces _root_.MulChar _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Rows _root_.GRHReadable.New.stdLevel

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] (S : LevelPlaces E) (O : DescentPair E n n')

/-- The family `twistResidue A` is 1 at the places of M. -/
lemma LevelPlaces.twistResidue_inl (A : TwistGL S n) (i : S.ChosenIndex) :
    S.twistResidue A (.inl i) = 1 := rfl

/-- For an index `i : S.TwistIndex` of a place of the twist, the family `S.twistResidue A` at
`.inr i` is `(A i)⁻¹`, the inverse of the component of `A` at that place. -/
lemma LevelPlaces.twistResidue_inr (A : TwistGL S n) (i : S.TwistIndex) :
    S.twistResidue A (.inr i) = (A i)⁻¹ := rfl

/-- The lift `twistResidueLift A` reduces to the family `twistResidue A`. -/
lemma LevelPlaces.reduceFamily_twistResidueLift (A : TwistGL S n) :
    reduceFamily S.placeAt (S.twistResidueLift A) = S.twistResidue A :=
  reduceFamily_liftResidue (S.twistResidue A)

/-- The lift `twistResidueLift A` reduces to 1 at each chosen place `S.placeAt (.inl i)`. -/
lemma LevelPlaces.reduceAt_twistResidueLift_inl (A : TwistGL S n) (i : S.ChosenIndex) :
    stdLevel.reduceAt (S.placeAt (.inl i)) (S.twistResidueLift A) = 1 :=
  (congrFun (S.reduceFamily_twistResidueLift A) (.inl i)).trans (S.twistResidue_inl A i)

/-- The lift `twistResidueLift A` reduces to `(A i)⁻¹` at each place of the twist
`S.placeAt (.inr i)`. -/
lemma LevelPlaces.reduceAt_twistResidueLift_inr (A : TwistGL S n) (i : S.TwistIndex) :
    stdLevel.reduceAt (S.placeAt (.inr i)) (S.twistResidueLift A) = (A i)⁻¹ :=
  (congrFun (S.reduceFamily_twistResidueLift A) (.inr i)).trans (S.twistResidue_inr A i)

variable [WeilData E]

omit [WeilData E] in
open scoped _root_.Classical in
/-- Here M and Q are the families of places indexed by `O.ChosenIndex` and `O.TwistIndex`, ψ_w is
`O.tamePart w`, and Ψ_bl = `New.DescentPair.residueBlockDatum`. The value of Ψ_bl at a family `X` of
residue matrices is a sum over the families `A` of invertible matrices at `Q`. The term of `A` is
`∏ ψ_w (det A_w)` if `X` is the inclusion matrix at `M` and `A` consists of the rows of `X` indexed
by `O.incl`, and `0` if not. -/
lemma DescentPair.residueBlockDatum_eq_sum
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n' n (ResField (O.placeAt i))) :
    O.residueBlockDatum X = ∑ A : O.TwistGL n,
      if (∀ i : O.ChosenIndex, X (.inl i) = inclMatrix (ResField (O.placeAt (.inl i))) O.incl) ∧
          ∀ i : O.TwistIndex, (X (.inr i)).submatrix O.incl id = (A i).val then
        ∏ i : O.TwistIndex, O.tamePart (O.placeAt (.inr i)) (A i).val.det
      else 0 := by
  rw [residueBlockDatum]
  by_cases h_blocks : ∀ i : O.TwistIndex, IsUnit ((X (.inr i)).submatrix O.incl id)
  · -- All blocks are invertible: only the family `A` of these blocks contributes.
    choose A hA using h_blocks
    simp only [← hA, Units.val_inj, ← funext_iff, ite_and, sum_ite_irrel, sum_ite_eq, mem_univ,
      ite_true, sum_const_zero]
  · -- Some block is singular: no `A` matches it, and `ψ` kills its determinant.
    obtain ⟨i, hi⟩ := not_forall.1 h_blocks
    have h_zero : O.tamePart (O.placeAt (.inr i)) ((X (.inr i)).submatrix O.incl id).det = 0 :=
      map_nonunit _ (mt (isUnit_iff_isUnit_det _).2 hi)
    rw [prod_eq_zero (mem_univ i) h_zero, ite_self, sum_eq_zero]
    exact fun A _ ↦ ite_eq_right fun ⟨_, hA⟩ ↦ hi (by simpa only [hA i] using (A i).isUnit)

/-- The finite datum Ψ_bl ⊗ vac of a descent pair (W, V) is the sum, over A in ∏_{w ∈ Q} GL_n(k_w)
(Q indexed by `O.TwistIndex`, n the rank of W), of the datum Ψ¹ ⊗ vac, moved by the element
`New.LevelPlaces.twistResidueLift` A of U(W), a lift of A⁻¹. Here Ψ¹ =
`New.DescentPair.identityBlockIndicator` is the indicator of the matrices modulo MQ that reduce to
the inclusion matrix of `O.incl` at M and whose rows indexed by `O.incl` reduce to 1 at Q, and vac
is the vacuum at the other finite places. -/
lemma DescentPair.blockDatum_eq_sum_modDatum :
    O.blockDatum.val = ∑ A : O.TwistGL n,
      O.pairThetaKernel.ω ((1, (O.twistResidueLift A).val), 1)
        (modDatum O.W (stdSpace E n') (O.levelModulus 1) O.identityBlockIndicator
          Fock.vacVector) := by
  classical
  -- Write both sides as lifts of functions of residue matrices, move the datum of
  -- `identityBlockIndicator` by `pairWeil_modDatum_stdLevel`, and compare the naming functions at a
  -- matrix `x`.
  have h_one : (1 : G E (1 : n' → ℤˣ)) = (1, (1 : stdLevel E n').val) := rfl
  simp_rw [h_one, blockDatum, liftFn_eq_residueDatum places_levelModulus,
    ← liftFn_eq_residueDatum (places_levelModulus (c := 1)), pairWeil_modDatum_stdLevel,
    modDatum_vacVector, places_levelModulus, ← _root_.smul_apply, ← _root_.sum_apply, ← map_smul,
    ← map_sum]
  congr 3 with x
  rw [Function.comp_apply, O.residueBlockDatum_eq_sum, Finset.sum_apply]
  refine sum_congr rfl fun A _ ↦ ?_
  -- As `twistResidueLift A` reduces to `1` at `M` and to `A⁻¹` at `Q`, the conditions on `x` agree,
  -- and the scalar `(O.charV (det (twistResidueLift A)))⁻¹` is `∏ ψ (det (A i))`. The lemmas
  -- `Sum.elim_inl` and `Sum.elim_inr` are removed: they would rewrite the places on which the
  -- residue fields depend.
  simp [charV_detFin_eq_prod, identityBlockIndicator, submatrix_mul (e₂ := id),
    reduceAt_twistResidueLift_inl,
    reduceAt_twistResidueLift_inr, mul_inv_eq_iff_eq_mul_of_invertible, ← inv_apply',
      inv_apply_eq_inv',
    -Sum.elim_inl, -Sum.elim_inr]

end AuxDatumLaw

end New

/-!
## The real datum and the normalized descent

This section starts from the real data of a descent pair `O : New.DescentPair` (a space `W` of rank
`r` with signs `O.signs`, and `V = I_n` definite of larger rank), whose Fock polynomials are
`New.DescentPair.fockPoly`.

Throughout, r₋ = `card {c // O.signs c = -1}` is the number of minus signs of `W`, k⁺ and k⁻ are
`O.colsPlus` and `O.colsMinus`, and P_ξ is `O.fockPoly ξ`.
-/

/-!
## Residue rings and level indices for the modulus of level places

`X.levelModulus 1` is the product of the places of `X : New.LevelPlaces E`; we consider its quotient
ring.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.SelmerHypotheses
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.integralAlgebraicPart_ne_zero _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar.HasWeight end GRHReadable.New.AutChar.HasWeight
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bad places, ℓ-adic avatars and hypotheses on conjugate self-dual representations

Fix data `D`, a prime `ℓ` and a descent pair `O` (`New.DescentPair`) with chosen places
`O.chosenPlace`. This file introduces the bad places and the `ℓ`-adic avatars of characters of
`U(1)`. It states the hypotheses on conjugate self-dual `ℓ`-adic representations `R` of the
absolute Galois group of the CM field `D.E` under which Selmer groups are bounded: conjugate
self-dual representations of given level, main summands and representations of a type. It also
defines lift settings and the idempotents of tuples of types acting on forms. The two primes
`p₀`, `p₁` of the data are `D.levelPrime 0` and `D.levelPrime 1`.

## Main definitions and results

* `New.Selmer.IsConjSelfDual`: `R` is continuous, has a non-degenerate trace form on the span of its
  image, and is conjugate self-dual up to a twist.
* `New.Selmer.IsConjSelfDualOfLevel`: moreover `R` has given jumps and is of finite type at the
  places off a set `S` and at those above `ℓ p₀ p₁`, and has good reduction at those of them prime
  to `p₀ p₁`.
* `New.Selmer.IsMainSummandLike`: the case `S = ∅`, with conditions on the jumps, the ramification
  above `p₀ p₁` and the size of the image.
* `New.Selmer.IsLiftSetting`, `New.Selmer.typeProjection`: descent pairs with type polynomials
  suited to a twist, and the idempotents of tuples of types acting on forms.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of its r indices into a set of n > r indices, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on the definite space `V = I_n` with the weight and
  level of `O`; the product of the groups `GL_r(k_w)` at the chosen places acts on them.
* `New.conjGal`: The map `g ↦ g^c = c g c`, with `c` complex conjugation.

## Relation to the literature

See `Lib.ClassField.Avatar.LocalGlobalCompatibility` for sources.
-/

noncomputable section

/-!
## Bad places and ℓ-adic avatars of characters of U(1)

For the data `D`, an embedding of `D.E` in `ℚ̄` (`New.Ω`) is fixed.

* `New.Selmer.avatar_conjGal_mul_avatar`: `μ(g^c) μ(g) = cyc(g)^{2j - k}`.
-/

namespace New.Selmer

open _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Units _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.AutChar.HasWeight

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]

/-! ### The Galois group and the bad places -/

/-- The places dividing `ℓ` and the places above `p₀` or `p₁` are bad places. -/
lemma placesDividing_union_subset_badPlaces :
    placesDividing D.E ℓ ∪ placesAboveM D ⊆ badPlaces D ℓ := by
  intro w hw
  -- A prime ideal contains `ℓ p₀ p₁ N` as soon as it contains one of the factors.
  suffices h_mem : ↑(ℓ * (D.M * D.N)) ∈ w.asIdeal by simpa [badPlaces] using h_mem
  obtain hℓ | ⟨i, hi⟩ := hw
  · simpa using w.asIdeal.mul_mem_right _ hℓ
  · have h_dvd : D.levelPrime i ∣ D.M := by fin_cases i <;> simp [Data.M]
    exact w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast ((h_dvd.mul_right D.N).mul_left ℓ)) hi

variable {D ℓ}

/-- A chosen place (`New.Data.IsChosen`) lies above `p₀` or `p₁`. -/
lemma _root_.GRHReadable.New.Data.IsChosen.mem_placesAboveM {v : FinPlace D.E} (hv : D.IsChosen v) :
    v ∈ placesAboveM D :=
  let ⟨i, _, h_above⟩ := D.isChosen_iff.1 hv
  ⟨i, h_above⟩

/-- Two distinct `N`-th roots of unity in `ℚ̄_ℓ` have distance at least `‖N‖`. -/
lemma norm_natCast_le_norm_sub_of_pow_eq_one {x y : PadicAlgCl ℓ} {N : ℕ} :
    x ^ N = 1 → y ^ N = 1 → x ≠ y → ‖(N : PadicAlgCl ℓ)‖ ≤ ‖x - y‖ := by
  intro hx hy hxy
  by_contra! h_lt
  -- Roots of unity closer than `N` in the valuation are equal.
  have h_val : intQpBar ℓ (x - y) < intQpBar ℓ N :=
    lt_of_not_ge fun h_le ↦ h_lt.not_ge ((valuation_intQpBar_le_iff _ _).1 h_le)
  exact hxy (eq_of_pow_eq_one_of_val_sub_lt hx hy h_val)

/-! ### Avatars and the cyclotomic character -/

end New.Selmer

/-!
## The chosen places of the level places

For the level places L = `D.levelPlaces ϑ`, the chosen places of L are chosen in the sense of
`New.Data.IsChosen`, lie above p₀ or p₁ and are outside the modulus of ϑ.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Kernels.ThetaLiftGauge
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperCastRealLiftWeightOfNatNatHAddLogB _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.integralAlgebraicPart_ne_zero _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Kernel end GRHReadable.New.Kernel
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic gauge bounds for one theta lift and data from functions modulo an ideal

This file derives `p`-adic bounds for one theta lift between the definite spaces with index types
`n` and `n'` from bounds on jets. A function `Ψ` on `n' × n` matrices modulo a modulus `𝔪`, put at
the places dividing `𝔪` with the integral vacuum elsewhere, gives a datum. If the values of `Ψ` are
integral away from `q`, an integer multiple of this datum is a standard datum at the primes not
dividing `q`.

## Main definitions and results

* `New.Kernel.raises`: the additive monoid of data that multiply gauges by at most `max c 0`.
* `New.Parameters.omega_mem_raises_of_schurJet_le`: a standard datum translated by `(1, x * d * y)`,
  with `d` diagonal at the places above `p` that define the gauge and `x`, `y` integral above `p`,
  raises gauges by at most `max B 0` for any bound `B` on the weighted entries of the jet matrices.
* `New.Parameters.mem_raises_of_standardData`: an explicit bound for a standard datum itself.
* `New.Parameters.smul_mem_raises_of_dvd`: if a multiple of a datum is standard and the scale is
  `p`-integral, an explicit larger multiple of the datum does not increase the gauges.
* `New.Parameters.smul_vacuumDatum_mem_standardData`: if `q * N` lies in `𝔪` and the values of `Ψ`
  are integral away from `q`, an explicit integer multiple of the datum is a standard datum at every
  prime `l` prime to `q`.
* `New.Parameters.isVacuumCombination_vacuumDatum`: the datum is a combination of translates of the
  scaled vacuum by finite adelic vectors, with coefficients of controlled size.

Notions from other files:
* `New.Kernel`: an abstract theta kernel, that is, a representation `ω` of the finite points of the
  two unitary groups on data and an equivariant map `jetMap` from data to linear maps.
* `New.thetaKernel`: the theta kernel of the definite pair `stdSpace E n`, `stdSpace E n'`; its jet
  matrix is `schurJet κ (jetSeries _ c f)`, with derivatives scaled by `c`.
* `New.weylGauge`: the `p`-adic sup norm of `g⁻¹` applied to `ιₚ ∘ ξ`, where `ιₚ : ℂ →+* ℂ_[p]` is
  the chosen `p`-adic place.
* `New.Parameters.standardData`: the span, over the ring of the complex `z` with `‖ιₚ z‖ ≤ 1`, of
  the translates of the integral vacuum `intVacuum V = vacuumScale ^ card n • V.vacElem` by the
  vectors that `δ` makes integral above `p`.
* `New.Seesaw.IsAdmissibleCombination`: a finite linear combination with conditions on the support,
  the denominators and the size of the conjugates of its coefficients.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` and
`New.UpperBound.Kernels.JetConjugatesAndBounds` for related work.
-/

/-! ## Standard data and the p-adic gauge of a theta kernel -/

section OneLift

open _root_.GRHReadable.New _root_.GRHReadable.New.G _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Kernel _root_.Fintype _root_.NeZero _root_.GRHReadable.New.Parameters _root_.IsUltrametricDist

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ} {e ea eb : NumberField.InfinitePlace (P.E s) → ℤ}

namespace New.Parameters

/-- Take the theta kernel (`New.thetaKernel`) of weight `(κ, e)`, with `κ` giving the column numbers
of the diagrams, and of scale `c * P.jetScale s`, where `P.jetScale s` is the scale of Taylor series
of theta functions and `‖ιₚ c‖ ≤ 1` for the chosen embedding `ιₚ : ℂ →+* ℂ_[p]`. Let `f` be a datum
such that `d • f` is standard for the natural number `N ≠ 0`. If `d * (N * P.d) ^ L` divides `M`,
where `L` is the number of boxes of `κ` in columns of height below `card n'`, then `M • f` does not
increase the `p`-adic gauge `New.weylGauge` (`New.Kernel.raises` with bound `1`). -/
lemma smul_mem_raises_of_dvd {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e} {N d M : ℕ} [NeZero N]
    (f : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart)
    (hf : (d : ℂ) • f.val ∈
      standardData (p := p) ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) N)
    (hc : ‖ιₚ c‖ ≤ 1) (hM_dvd : d * (N * P.d) ^ boxes κ (card n') ∣ M) :
    (M : ℂ) • f ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises (p := p) 1 1 1 := by
  -- Write `M = d * (N * P.d) ^ boxes * q`. The datum `d • f` is standard for `N`, so it raises
  -- gauges by at most `(‖ιₚ c‖ / ‖ιₚ (N * P.d)‖) ^ boxes`; `(N * P.d) ^ boxes` cancels the divisor.
  obtain ⟨q, rfl⟩ := hM_dvd
  rw [mul_rotate, Nat.cast_mul, mul_smul]
  refine smul_mem_raises _ (mem_raises_of_standardData NeZero.out hf) ?_
  -- After `‖ιₚ c‖ ≤ 1`, what remains is `‖ιₚ q‖ ≤ 1` for a natural number `q`.
  grw [hc]
  simpa [mul_pow, field, NeZero.ne] using norm_natCast_le_one ℂ_[p] q

end New.Parameters

end OneLift

/-! ## Functions modulo an ideal on the vacuum as combinations of translates -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.HeckeValues.AlgebraicPartIntegrality
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.integralAlgebraicPart_ne_zero _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.LValueData end GRHReadable.New.LValueData
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The lift of a character: denominators, and one group ring element for all twists

Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `ϑ` be a tame character with set of places
(modulus) `Q`, and let `New.Data.CriticalPair.trivialLift` be the lift of `ν ϑ`, a normalised theta
lift from `U(1)` to `U(2 z)`. The number `New.Data.CriticalPair.integralAlgebraicPart` is an integer
multiple of its normalised squared norm `New.Data.CriticalPair.algPart`.

* `New.Data.CriticalPair.trivialLift_apply`: the lift as a finite sum of values of the kernel
  `New.Data.CriticalPair.pointKernel`.
* `New.Data.CriticalPair.weylGauge_denomBound_smul_pointKernel_le_one`:
  `New.Data.CriticalPair.denomBound` times each kernel value is integral at primes prime to the norm
  of `Q`, in terms of the gauge `New.weylGauge`.
* `New.Data.CriticalPair.denomBound_smul_trivialLift_mem_integralForms`,
  `New.Data.CriticalPair.integralAlgebraicPart_mem_integralAway`: so
  `New.Data.CriticalPair.denomBound` times the lift is an integral form away from `Q`, and
  `New.Data.CriticalPair.integralAlgebraicPart` is an integral number away from `Q`.
* `New.Data.CriticalPair.norm_sq_trivialLift_eq_sum`: the squared norm of the lift as a double sum
  of values of the tame character times pairings `New.Data.CriticalPair.kernelPairing` that depend
  on `Q` only.
* `New.Data.TameChar.IsIntegralMeasure`: functions of `ϑ` given, on the tame characters with set
  `Q`, by one element of the group ring of `U(1)(𝔸)` that is integral away from `Q`.
* `New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart`: the multiple
  `New.Data.CriticalPair.integralAlgebraicPart` is such a function.

Notions from other files:
* `New.Data.TameChar`: a character of `U(1)(𝔸)` of weight 0 with tame part supported on a finite set
  `Q` of places of norm prime to `D.M * D.N`, `Q` disjoint from its conjugate.
* `New.Data.CriticalPair`: a critical pair, that is, an integer `1 ≤ z ≤ t` and a character `ν` of
  `U(1)(𝔸)` of weight `-c`, with `z ≤ c(v) ≤ 4b` and tame part supported on the chosen places.
* `New.Data.CriticalPair.HasLiftRank`: the index set `n` has `2 z` elements and `z ≥ 2`, for the
  pair `p = (ν, z)`.

## Relation to the literature

This file proves, for this data, versions of known results: integral group-ring elements that
interpolate twisted values of Hecke L-functions (see `New.Congruences.Selmer.ClassSums`), which are
squared norms of theta lifts from U(1) (see `Lib.SiegelWeil.RallisInner.SharpData`). Here only the
side of the squared norms is treated.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.LValueData _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.Parameters _root_.Complex _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Rows

variable {P : Parameters} {D : Data P} {p : CriticalPair (P := P) D} {n : Type} [Fintype n]
  [DecidableEq n] (H : p.HasLiftRank n) (ϑ : D.TameChar)

/-- If `F` is an integral measure at the modulus `Q` of the tame character `ϑ`, that is, given on
the characters of modulus `Q` by an element of the group ring of `U(1)(𝔸)` that is integral away
from `Q`, then so is `ϑ' ↦ ‖F ϑ'‖ ^ 2`. Its element is the product of that of `F` and the image of
it under the conjugate-linear map with `[u] ↦ [u⁻¹]`. -/
lemma TameChar.IsIntegralMeasure.norm_sq {F : D.TameChar → ℂ} (hF : ϑ.IsIntegralMeasure F) :
    ϑ.IsIntegralMeasure fun ϑ' : D.TameChar ↦ (‖F ϑ'‖ : ℂ) ^ 2 := by
  obtain ⟨α, _, u, c, h_int, eq_sum⟩ := hF
  -- `‖F ϑ'‖² = F ϑ' * conj (F ϑ')` is a double sum, and `conj (ϑ'.toAutChar u) = ϑ'.toAutChar u⁻¹`
  -- the conjugate of `c y` is integral at `j` since `c y` is integral at `j ∘ conj`
  refine ⟨α × α, inferInstance, fun (x, y) ↦ u x * (u y)⁻¹, fun (x, y) ↦ c x * star (c y),
    fun (x, y) ↦ mul_mem (h_int x) fun l _ hl j ↦ h_int y l hl (j.comp (starRingEnd ℂ)),
    fun ϑ' hQ ↦ ?_⟩
  calc (‖F ϑ'‖ : ℂ) ^ 2 = F ϑ' * starRingEnd ℂ (F ϑ') := (mul_conj' _).symm
    _ = ∑ x : α, ∑ y : α, c x * ϑ'.toAutChar.1 (u x) *
          starRingEnd ℂ (c y * ϑ'.toAutChar.1 (u y)) := by
      rw [eq_sum ϑ' hQ, map_sum, univ.sum_mul_sum]
    _ = _ := by
      simp only [sum_prod_type, map_mul, map_inv, Circle.coe_mul, coe_inv_eq_conj,
        mul_mul_mul_comm, RCLike.star_def]

namespace CriticalPair

/-! ### The lift as a sum of kernel values, and its integrality -/

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, and let `g`, `h` be finite adelic points of `U(1)` and `U(n)` over
`D.E`. For `X = lValueData H ϑ`, the lift data of `ν ϑ`, the form `X.kernelForm g` on `U(n)` is the
theta kernel at `g` of the block datum `X.descentPair.blockDatum`, with unscaled derivatives. Its
value at `h`, times the normalising factor, is the sum of the values of the scaled theta kernel
`pointKernel H ϑ` at `(g * twistResidueLift A, h)`. Here `A` runs over the families of units of the
residue fields at the modulus of `ϑ`, and `twistResidueLift A` is an integral lift of `A⁻¹`.

The factor is `a ^ card n * b ^ p.rowLengthSum`. The number `a = P.vacuumScale D.towerExp` makes the
vacuum Schwartz function of rank one integral. The number `b` scales the variables of the Taylor
series: it is the period scale `P.jetScale D.towerExp` times the conjugate of `D.piMBar`, an integer
of `P.K` of norm `D.M`. -/
lemma smul_kernelForm_apply (H : p.HasLiftRank n) (ϑ : D.TameChar) (g : Gf D.E Unit)
    (h : Gf D.E n) :
    (P.vacuumScale D.towerExp ^ card n * (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^
      p.rowLengthSum) •
        (lValueData H ϑ).kernelForm g h =
      ∑ A : TwistGL (D.levelPlaces ϑ) Unit,
        pointKernel H ϑ (g * (D.levelPlaces ϑ).twistResidueLift A) h := by
  let X : LValueData D.E n := lValueData H ϑ
  have boxes_eq : boxes X.descentPair.columnCount (card n) = p.rowLengthSum := by
    simp [X, boxes, DescentPair.columnCount, mixedWeight, (lValueData H ϑ).one_lt_card,
      Pi.single_apply]
  have form_eq : X.kernelForm g h = ∑ A : TwistGL (D.levelPlaces ϑ) Unit, X.kernelValue 1
      (vacuumDatum (stdSpace D.E Unit) (stdSpace D.E n) (X.descentPair.levelModulus 1)
        X.descentPair.identityBlockIndicator) (g * (D.levelPlaces ϑ).twistResidueLift A) h := by
    simp [X, vacuumDatum, kernelForm, kernelValue, DescentPair.blockDatum_eq_sum_modDatum,
      sum_mulVec, rep_apply_apply]
  -- the two scales of `pointKernel` come out of the datum and of the jets as powers
  simp [X, form_eq, smul_sum, kernelValue, pointDatum, boxes_eq, smul_smul, smul_mulVec,
    schurJet_jetSeries_eq_smul (isLiftWeight _) (_ * _)]

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character. The form `trivialLift H ϑ` is the normalised theta lift of `ν ϑ`
from `U(1)` to `U(n)`; the character is part of the Weil action, so that the function lifted is the
constant `1`. Its value at a finite adelic point `h` of `U(n)` is the sum of the values of the theta
kernel `pointKernel H ϑ` at `(c.1.out * twistResidueLift c.2, h)`. Here `c.1` runs over the double
cosets of the finite adelic `U(1)` by its rational points and `D.chosenLevel`, `c.1.out` is a
representative, `c.2` runs over the families of units of the residue fields at the modulus of `ϑ`,
and `twistResidueLift c.2` is an integral lift of the inverse family. -/
lemma trivialLift_apply (H : p.HasLiftRank n) (ϑ : D.TameChar) (h : Gf D.E n) :
    trivialLift H ϑ h =
      ∑ c : StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit,
        pointKernel H ϑ (c.1.out * (D.levelPlaces ϑ).twistResidueLift c.2) h := by
  -- the classes of `U(1)` at this level have no automorphisms, so the class sum is a plain sum
  have classAut_eq (g : Gf D.E Unit) : classAut (stdSpace D.E Unit).Γf D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g
  have lift_eq : (lValueData H ϑ).trivialLift =
      ∑ c : StdClasses (n := Unit) D.chosenLevel, (lValueData H ϑ).kernelForm c.out := by
    change classSum (stdSpace D.E Unit).Γf D.chosenLevel (lValueData H ϑ).kernelForm = _
    rw [classSum, ← finsum_eq_sum_of_fintype]
    exact finsum_congr fun c ↦ by simp [classAut_eq]
  rw [sum_prod_type, trivialLift, lift_eq]
  simp only [← smul_kernelForm_apply, apply_eq_evalForm, map_smul, map_sum, smul_sum]

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, `l` a prime that does not divide the norm of the modulus of `ϑ`, `j` an
embedding of `ℂ` into `ℂ_[l]`, and `g`, `h` finite adelic points of `U(1)` and `U(n)`. Let `M = D.M`
be the product of the two level primes, `f = D.f` the number of infinite places of `D.E`, and
`d = P.d` the prime with `P.K = ℚ(√-d)`. Then `p.denomBound = M ^ (4 f z) * (M d) ^ p.rowLengthSum`
times the value at `(g, h)` of the theta kernel `pointKernel H ϑ` has gauge at most `1` at the point
`h` with respect to `j`: the inverse of `h`, acting in the highest weight of the lift with no power
of the determinant, moves it to a vector whose coordinates have absolute value at most `1`. -/
lemma weylGauge_denomBound_smul_pointKernel_le_one (H : p.HasLiftRank n) (ϑ : D.TameChar) {l : ℕ}
    [Fact l.Prime] {j : PadicPlace l} (g : Gf D.E Unit) (h : Gf D.E n) (hl : l.Coprime ϑ.normQ) :
    weylGauge (ι := j) (lValueData H ϑ).descentPair.columnCount 0 h
      ((p.denomBound : ℂ) • pointKernel H ϑ g h) ≤ 1 := by
  -- `p.denomBound` clears the denominators of the datum `pointDatum H ϑ` and those of the jets; so
  -- the kernel of `p.denomBound • pointDatum H ϑ` does not increase gauges, and the vector `1` has
  -- gauge one.
  let X : LValueData D.E n := lValueData H ϑ
  let datumDenom : ℕ := (D.M ^ 1) ^ (2 * Core.numInfPlaces (P.E D.towerExp) * card (n × Unit))
  have h_std : (datumDenom : ℂ) • (pointDatum H ϑ).1 ∈ Parameters.standardData _ (D.M ^ 1 : ℕ) :=
    smul_vacuumDatum_mem_standardData normQ_mul_M_pow_mem_modulus
      (by grind [DescentPair.identityBlockIndicator, one_mem, zero_mem]) hl
  have h_den : datumDenom * (D.M ^ 1 * P.d) ^ boxes X.descentPair.columnCount (card n) ∣
      p.denomBound := by
    simp [X, datumDenom, denomBound, boxes, DescentPair.columnCount, mixedWeight,
      (lValueData H ϑ).one_lt_card, ← H.1, Pi.single_apply]
  have h_raises : (p.denomBound : ℂ) • pointDatum H ϑ ∈
      (thetaKernel X.isLiftWeight (star ↑D.piMBar * P.jetScale D.towerExp) X.charW_hasWeight
        X.charV_hasWeight ⊤).raises 1 1 1 :=
    smul_mem_raises_of_dvd _ h_std norm_star_piMBar_le_one h_den
  -- the jet at `(g, h)` applied to `1` is the kernel value by definition; the weight of `U(1)` is
  -- trivial, so `1` has gauge one
  simpa +contextual [weylGauge, weylRep, schur_eq_one] using! h_raises g h 1

/-! ### One group ring element for all twists -/

/-- Let `p = (ν, z)` be a pair with `z ≥ 2`, let `n` have `2 z` elements, and let `ϑ`, `ϑ'` be tame
characters with the same modulus. The value of the lift of `ν ϑ'` at a finite point `h` of `U(n)` is
the sum over `a` of `ϑ'(det (1, g))⁻¹` times the value at `(g, h)` of the theta kernel of `p`
twisted by `ϑ.pow 0`, the trivial character regarded as tame of modulus `ϑ.Q`. Here `a` is a class
of `U(1)` at the principal level at the chosen places with a family of units of the residue fields
at the modulus, `g = liftPoint ϑ a` is the finite point of `U(1)` attached to `a`, and `(1, g)` is
the adelic point with component `1` at the infinite places and finite part `g`. -/
lemma trivialLift_apply_eq_sum_smul (H : p.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) (h : Gf D.E n) :
    trivialLift H ϑ' h = ∑ a : TrivialLiftIndex ϑ,
      (ϑ'.toAutChar.1 (G.det (s := 1) (1, liftPoint ϑ a)) : ℂ)⁻¹ •
        pointKernel H (ϑ.pow 0) (liftPoint ϑ a) h := by
  obtain ⟨χ, Q, ψ, hasWeight, ψ_eq_one, star_notMem, coprime⟩ := ϑ'
  obtain rfl : Q = ϑ.Q := hQ
  -- the character is a scalar factor of the Weil action (`pairWeil_apply`); the point datum and
  -- the points `liftPoint` depend on the modulus only
  simp [trivialLift_apply, TameChar.pow, kernelValue, pairWeil_apply, rankTwist, smul_smul,
    smul_mulVec]
  -- the scalar factors of the two sides agree up to their order
  ac_rfl

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ`, `ϑ'` be tame characters with the same modulus. The squared norm of the theta lift
`trivialLift H ϑ'` of `ν ϑ'` to `U(n)` (the class sum, at the level of the lift, of the Gram
pairings of its values with themselves) is the sum of the numbers
`ϑ'(det (g b / g a)) * kernelPairing H ϑ a b`, where `g a` is the adelic point of `U(1)` with
component `1` at the infinite places and finite part `liftPoint ϑ a`. Here `a`, `b` run over
`TrivialLiftIndex ϑ`, and `kernelPairing H ϑ a b` is the same class sum for the kernels of `p`
twisted by the trivial character of that modulus, taken at `g b` and `g a`. -/
lemma norm_sq_trivialLift_eq_sum (H : p.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) :
    (‖trivialLift H ϑ'‖ : ℂ) ^ 2 =
      ∑ a : TrivialLiftIndex ϑ, ∑ b : TrivialLiftIndex ϑ,
        ϑ'.toAutChar.1 (G.det (s := 1) ((1, liftPoint ϑ b) / (1, liftPoint ϑ a))) *
          kernelPairing H ϑ a b := by
  -- the level depends on the modulus only
  have levelGroup_eq : (lValueData H ϑ').descentPair.levelGroup =
      (lValueData H ϑ).descentPair.levelGroup := by
    obtain ⟨⟩ := ϑ'
    cases hQ
    rfl
  let c (a : TrivialLiftIndex ϑ) : Circle := ϑ'.toAutChar.1 (G.det (s := 1) (1, liftPoint ϑ a))
  calc (‖trivialLift H ϑ'‖ : ℂ) ^ 2
      = classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup fun k : Gf D.E n ↦
          gramForm (trivialLift H ϑ' k) (trivialLift H ϑ' k) := by
        simp [← coe_algebraMap, ← inner_self_eq_norm_sq_to_K, inner, levelGroup_eq,
          LevelForm.innerAt_eq_stdClassSum]
    -- expand both arguments of the sesquilinear form; `conj (c b)⁻¹ = c b`
    _ = ∑ a : TrivialLiftIndex ϑ, ∑ b : TrivialLiftIndex ϑ,
          (c a : ℂ)⁻¹ * (c b * kernelPairing H ϑ a b) := by
        simp [c, trivialLift_apply_eq_sum_smul H ϑ hQ, mul_sum, classSum_sum, ← coe_inv_eq_conj,
          ← mul_classSum, kernelPairing]
    _ = _ := by simp_rw [c, map_div, Circle.coe_div, div_eq_inv_mul, mul_assoc]

/-- The number `kernelPairing H ϑ a b` is the class sum over the unitary group `U(n)` of the pairing
of the kernel values at `liftPoint ϑ b` and `liftPoint ϑ a`. Times
`D.chosenGroupOrder * p.denomBound ^ 2` it is integral at every prime `l` that does not divide the
norm of the modulus: its image under an embedding `j` of `ℂ` into `ℂ_[l]` has norm at most `1`. -/
lemma mul_kernelPairing_mem_embValRing (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (a b : TrivialLiftIndex ϑ) {l : ℕ} [Fact l.Prime] (hl : l.Coprime ϑ.normQ) (j : PadicPlace l) :
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * kernelPairing H ϑ a b ∈ embValRing (ι := j) := by
  have scaled_eq : (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * kernelPairing H ϑ a b =
      D.chosenGroupOrder • classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup
        fun k : Gf D.E n ↦
          gramForm ((p.denomBound : ℂ) • pointKernel H (ϑ.pow 0) (liftPoint ϑ b) k)
            ((p.denomBound : ℂ) • pointKernel H (ϑ.pow 0) (liftPoint ϑ a) k) := by
    simp [kernelPairing, ← mul_classSum, sq, mul_assoc]
  rw [scaled_eq]
  -- the orders of the automorphism groups divide `D.chosenGroupOrder`
  refine smul_classSum_mem _ (D.card_classAut_dvd_chosenGroupOrder
    (H.1.trans_le D.nat_le_of_hasLogBound) levelOf_le_stdLevel) fun k ↦ ?_
  -- both kernel values, scaled by `p.denomBound`, have gauge at most one
  apply gramForm_mem_embValRing <;> exact weylGauge_denomBound_smul_pointKernel_le_one H (ϑ.pow 0) _
    k hl

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character of modulus `Q`. For a tame character `ϑ'`, the number
`integralAlgebraicPart H ϑ'` is
`D.chosenGroupOrder * p.denomBound ^ 2 * ‖trivialLift H ϑ'‖ ^ 2 / ϑ'.normQ ^ (2 z - 1)`: the squared
norm of the theta lift of `ν ϑ'` to `U(n)`, divided by a power of the norm of the modulus and
multiplied by a natural number that does not depend on `ϑ'`. This function of `ϑ'` is an integral
measure at `Q`: there are finitely many points `u a` of `U(1)(𝔸)` and numbers `c a`, integral at the
primes that do not divide the norm of `Q`, such that its value at every `ϑ'` of modulus `Q` is
`∑ a, c a * ϑ' (u a)`. -/
lemma isIntegralMeasure_integralAlgebraicPart (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    ϑ.IsIntegralMeasure (integralAlgebraicPart H) := by
  -- By `norm_sq_trivialLift_eq_sum` the squared norm is a sum over pairs of indices; the points are
  -- the determinants of the quotients, the coefficients the scaled pairings.
  let u (x : TrivialLiftIndex ϑ × TrivialLiftIndex ϑ) : unitary (𝔸 D.E) :=
    G.det (s := 1) ((1, liftPoint ϑ x.2) / (1, liftPoint ϑ x.1))
  let c (x : TrivialLiftIndex ϑ × TrivialLiftIndex ϑ) : ℂ :=
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * kernelPairing H ϑ x.1 x.2 *
      (ϑ.normQ ^ (card n - 1) : ℂ)⁻¹
  refine ⟨TrivialLiftIndex ϑ × TrivialLiftIndex ϑ, inferInstance, u, c, ?_, ?_⟩
  · rintro ⟨a, b⟩ l _ hl j
    -- the norm of the modulus is an `l`-adic unit
    have norm_inv_mem : (ϑ.normQ ^ (card n - 1) : ℂ)⁻¹ ∈ embValRing (ι := ⟨j⟩) :=
      show ‖j _‖ ≤ 1 by rw [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow,
        hl.norm_natCast_eq_one, one_pow, inv_one]
    exact mul_mem (mul_kernelPairing_mem_embValRing H ϑ a b hl ⟨j⟩) norm_inv_mem
  · intro ϑ' hQ
    rw [integralAlgebraicPart, algPart, norm_sq_trivialLift_eq_sum H ϑ hQ,
      show ϑ'.normQ = ϑ.normQ by rw [TameChar.normQ, hQ], ← sum_prod_type', sum_div,
      mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring

end CriticalPair

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.HeckeValues.PeriodAtOne
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The period of a determinant theta kernel (used in rank two for the L-value at z = 1)

The period of a theta kernel for the pair `(I_n, I_n)` of standard definite spaces (`New.stdSpace`),
with polynomial `∏ τ, det ^ c τ` and finite datum a character of the determinant modulo `𝔪`.

* `New.Rows.detKernel`, `New.Rows.detPeriod`: the kernel on the finite adelic group and its class
  sum.
* `New.Rows.detPeriod_eq_stdClassSum_sum`: the period is the class sum of the sums, over
  `GL_n(O/𝔪)`, of the kernel values for the indicator of the unit matrix.
* `New.Rows.detPeriod_insert`: if `α` has weight `-c` and tame part `ψ` trivial outside `𝔪`, adding
  a prime `v` to `𝔪` multiplies the period by `∏ l < card n, (1 - q ^ l X)`. Here `q` is the norm of
  `v` and `X` is the inverse of the scalar `α.frobValue n v` (`New.AutChar.frobValue`).

`New.stdClassSum K f` is the sum of `f g / #Aut g` over the classes of level `K`; `New.stdLevel` is
the stabiliser of the standard lattice; `α.HasWeight e ψ` says that `α` has weight `e` and tame part
`ψ`; `𝔪.places` is the set of primes of the modulus `𝔪` and `𝔪.charOfTamePart ψ` the character
modulo `𝔪` made of `ψ`.

Notions from other files:
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate, that is, never divisible by
  both w and w̄.
* `New.WeilData`: the fixed choices on the CM field E that define the Weil representations (a purely
  imaginary element, a self-dual finite idele and a splitting character).
* `α.frobValue n v`: the number χ(ϖ) q ^ (N/2), where N is the cardinality of `n`, χ is the Hecke
  character `α.spaceChar N`, ϖ a uniformiser at `v` and q the norm of `v`.

## Relation to the literature

See `New.Congruences.Selmer.ClassSums`.
-/

namespace New.Rows

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.New.Space _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.Set _root_.Set

attribute [local instance low] Fintype.ofFinite

variable {E : Type} {n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {α : AutChar E} {c : NumberField.InfinitePlace E → ℕ} {𝔪 𝔪' : Modulus E}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

section

omit [WeilData E]

/-- For a square matrix `x` over the residue field at `v`, the product of `1 - q ^ l` over
`l < card n - x.rank`, with `q = v.q` the norm of `v`, is the value of the trivial character at
`det x`. So it is `1` if `x` is invertible and `0` otherwise. -/
lemma prod_range_corank_one_sub_q_pow (v : FinPlace E) (x : Matrix n n (ResField v)) :
    ∏ l ∈ .range (card n - x.rank), (1 - v.q ^ l : ℂ) = (1 : MulChar (ResField v) ℂ) x.det := by
  by_cases hx : IsUnit x
  · simp [rank_of_isUnit, hx, MulChar.one_apply ((isUnit_iff_isUnit_det x).1 hx)]
  · have h_corank : 0 < card n - x.rank := by
      simp [card_sub_rank_eq_finrank_ker, zero_lt_iff, coe_mulVecLin, LinearMap.ker_eq_bot, hx,
        mulVec_injective_iff_isUnit]
    rw [MulChar.map_nonunit _ (mt (isUnit_iff_isUnit_det x).2 hx)]
    -- the factor at `l = 0` vanishes
    exact prod_eq_zero (i := 0) (Finset.mem_range.2 h_corank) (by simp)

/-- Let `ψ` be a family of multiplicative characters `ψ w` of the residue fields of `E`, and let `χ`
be the character modulo a modulus `𝔫` with local components `ψ w`. The lift to finite adelic
matrices of `x ↦ χ (det x)` sends a matrix integral at all primes `w` of `𝔫` to the product of the
`ψ w (det (S w))`, with `S w` its reduction at `w`, and every other matrix to `0`. -/
lemma liftFn_charOfTamePart_det_eq_residueDatum {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (𝔫 : Modulus E) :
    𝔫.liftFn ((fun x : Matrix n n 𝔫.ResidueRing ↦ 𝔫.charOfTamePart ψ x.det) ∘ vecToMatrix) =
      residueDatum Subtype.val fun S : (w : 𝔫.places) → Matrix n n (ResField w.1) ↦
        ∏ᶠ w : 𝔫.places, ψ w (S w).det := by
  simpa [← mapMatrix_apply, ← map_det] using!
    liftFn_eq_residueDatum (𝔪 := 𝔫) Subtype.range_coe.symm
      fun S ↦ ∏ᶠ w, ψ _ (det (n := n) (S w))

/-- Let `ψ` be a family of multiplicative characters `ψ w` of the residue fields of `E`. The residue
datum (`New.residueDatum`) of a function at some places is that function of the reductions of an
adelic matrix integral at these places, and `0` elsewhere. If the primes of `𝔪'` are those of `𝔪`
and one new prime `v`, the datum of `S ↦ ∏ ψ w (det (S w))` over the primes `w` of `𝔪'` is the
product of the datum of `ψ v ∘ det` at `v` and of the same datum over the primes of `𝔪`. -/
lemma residueDatum_singleton_mul {𝔪 𝔪' : Modulus E}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {v : FinPlace E} (hv : v ∉ 𝔪.places)
    (h_places : 𝔪'.places = insert v 𝔪.places) :
    (residueDatum (fun _ : Unit ↦ v) (fun S : Unit → Matrix n n (ResField v) ↦ ψ v (S ()).det) *
        residueDatum Subtype.val fun S : (w : 𝔪.places) → Matrix n n (ResField w.1) ↦
          ∏ᶠ w : 𝔪.places, ψ w (S w).det) =
      residueDatum Subtype.val fun S : (w : 𝔪'.places) → Matrix n n (ResField w.1) ↦
        ∏ᶠ w : 𝔪'.places, ψ w (S w).det := by
  classical
  ext x
  -- integral at the places of `𝔪'` means integral at those of `𝔪` and at `v`
  have h_int : (∀ (w : 𝔪'.places) (p : n × n), x p w ∈ LocInt w.1) ↔
      (Unit → ∀ p : n × n, x p v ∈ LocInt v) ∧
        ∀ (w : 𝔪.places) (p : n × n), x p w ∈ LocInt w.1 := by
    simp only [Subtype.forall, h_places, mem_insert_iff, forall_const]
    grind
  let ψDetAt (w : FinPlace E) : ℂ :=
    ψ w ((vecToMatrix x : Matrix n n (𝔸f E)).map (residueOrZero ∘ evalAt w)).det
  have h_prod : ∏ᶠ w : 𝔪'.places, ψDetAt w = ψDetAt v * ∏ᶠ w : 𝔪.places, ψDetAt w := by
    simp only [finprod_set_coe_eq_finprod_mem, h_places, finprod_mem_insert _ hv (Set.toFinite _)]
  simp only [Pi.mul_apply, residueDatum, ite_zero_mul_ite_zero]
  exact if_congr h_int.symm h_prod.symm rfl

end

/-- Let α have weight −c and tame part ψ. Then `detKernel n α c 𝔪 Ψ`, the theta kernel of the pair
(I_n, I_n) with datum Ψ modulo 𝔪 and polynomial ∏_τ det ^ c_τ, is, as a function on the finite
adelic points of U(I_n), invariant under left multiplication by rational points. -/
lemma detKernel_stdEmbFin_mul [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (Ψ : Matrix n n 𝔪.ResidueRing → ℂ) (γ : U (stdSpace E n).J) (g : Gf E n) :
    detKernel n α c 𝔪 Ψ (stdEmbFin γ * g) = detKernel n α c 𝔪 Ψ g := by
  set Q := ∏ τ : NumberField.InfinitePlace E, variableMinor (n := n) (n' := n) τ id id ^ c τ with hQ
  -- Substituting `γ⁻¹` multiplies `Q = ∏ det ^ c` by `∏ (det γ ^ c)⁻¹`: this is
  -- `twoSidedSubst_stackedDetProd` for determinants without constant rows.
  have h_subst : twoSidedSubst (fun τ ↦ γ⁻¹.1.1.map (Φ τ)) 1 Q =
      (∏ τ, (Φ τ γ.1.1.det ^ c τ)⁻¹) • Q := by
    simpa [hQ, stackedDetProd, stackedDet, ← det_submatrix_equiv_self (.symm (.emptySum _ n)),
      ← map_det, ← mapMatrix_apply] using!
      twoSidedSubst_stackedDetProd (ι := fun τ ↦ Fin (c τ)) (.emptySum Empty n) 0
        (fun τ ↦ γ⁻¹.1.1.map (Φ τ)) 1
  -- Translating the kernel by `γ` gives the factor `∏ det γ ^ c`, which cancels it.
  have h_transl : modKernelStdSpace (stdSpace E n) α α 𝔪 Ψ Q 1 (stdEmbFin γ * g) =
      (∏ τ, Φ τ γ.1.1.det ^ c τ) *
        modKernelStdSpace (stdSpace E n) α α 𝔪 Ψ (twoSidedSubst (fun τ ↦ γ⁻¹.1.1.map (Φ τ)) 1 Q) 1
          g := by
    simpa [Prod.mk_one_one, ← Pi.one_def] using! modKernelStdSpace_embFin_mul hα hα 𝔪 Ψ Q 1 γ 1 g
  simp only [detKernel, ← hQ]
  rw [h_transl, h_subst]
  simp only [modKernelStdSpace, ← modKernelBilin_apply, map_smul, smul_eq_mul, prod_inv_distrib]
  exact mul_inv_cancel_left₀ (by simp [prod_ne_zero_iff, γ.1.det_ne_zero]) _

/-- Let `α` have weight `-c` and tame part `ψ` trivial outside the primes of `𝔪`. Write
`detKernel n α c 𝔪 Ψ` for the theta kernel of the pair `(I_n, I_n)` with characters `α`, datum `Ψ`
modulo `𝔪` and polynomial `∏ τ, det ^ c τ`, a function on the finite adelic points of `U(I_n)`.
The period `detPeriod n α c 𝔪 ψ` is its class sum, at the level of the standard lattice, for the
datum `χ ∘ det`, with `χ` the character modulo `𝔪` made of `ψ`. It equals the class sum of the
function sending `g` to the sum, over `y` in `GL_n(O/𝔪)`, of the values at `g * liftMod y` of the
kernel for the indicator of the unit matrix; `liftMod y` is a lift of `y` to the stabiliser of the
standard lattice. -/
lemma detPeriod_eq_stdClassSum_sum
    [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) :
    detPeriod n α c 𝔪 ψ =
      stdClassSum (stdLevel E n) fun g : Gf E n ↦
        ∑ y : GL n 𝔪.ResidueRing, detKernel n α c 𝔪 (Pi.single 1 1) (g * liftMod y) := by
  -- The character of the determinant is a combination of indicators of invertible matrices.
  have h_expand : (fun x : Matrix n n 𝔪.ResidueRing ↦ 𝔪.charOfTamePart ψ (det x)) =
      ∑ y : GL n 𝔪.ResidueRing, 𝔪.charOfTamePart ψ y.1.det • fun x ↦ if y.1 = x then 1 else 0 := by
    rw [pi_eq_sum_univ fun x : Matrix n n 𝔪.ResidueRing ↦ 𝔪.charOfTamePart ψ (det x),
      ← sum_of_injective _ Units.val_injective _ _ _ (fun _ ↦ rfl)]
    -- outside the image of `GL_n` the determinant is no unit, so the character vanishes there
    simp +contextual [← IsUnit.eq_1, MulChar.map_nonunit, isUnit_iff_isUnit_det]
  -- Translation by `liftMod y` turns the indicator of `1` into that of `y`, times the character.
  have h_move (g : Gf E n) (y : GL n 𝔪.ResidueRing) :
      detKernel n α c 𝔪 (Pi.single 1 1) (g * liftMod y) =
        𝔪.charOfTamePart ψ y.1.det * detKernel n α c 𝔪 (fun x ↦ if y.1 = x then 1 else 0) g := by
    -- `↓`: the translation has to move to the datum before the kernel becomes bilinear in it
    simp +unfoldPartialApp [detKernel, ← modKernelBilin_apply, ↓modKernel_mul_stdLevel_right,
      hα.apply_det_eq_charOfTamePart hψ, -coe_units_inv, Pi.single_apply]
  -- The kernel is linear in the datum.
  simp only [detPeriod, h_expand, h_move]
  simp +unfoldPartialApp [detKernel, ← modKernelBilin_apply]

/-- Let `α` have weight `-c` and tame part `ψ` trivial outside the primes of `𝔪`. Write
`detKernel n α c 𝔪 Ψ` for the theta kernel of the pair `(I_n, I_n)` of standard definite spaces
with characters `α`, datum `Ψ` modulo `𝔪` and polynomial `∏ τ, det ^ c τ`, a function on the finite
adelic points of `U(I_n)`. For the datum `x ↦ χ (det x)`, with `χ` the character modulo `𝔪` made
of `ψ`, it is invariant under right translation by the stabiliser `stdLevel E n` of the standard
lattice. -/
lemma stdLevel_le_rightStabilizer_detKernel
    [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) :
    stdLevel E n ≤ rightStabilizer
      (detKernel n α c 𝔪 fun x : Matrix n n 𝔪.ResidueRing ↦ 𝔪.charOfTamePart ψ x.det) := by
  intro k hk g
  -- Right translation by `k` replaces the datum by `y ↦ α (det k) χ (det (k⁻¹ y))`.
  have h_datum : (α.val (detFin 1 k) : ℂ) • (fun y : Matrix n n 𝔪.ResidueRing ↦
      𝔪.charOfTamePart ψ ((𝔪.reductionGL ⟨k, hk⟩)⁻¹.val * y).det) =
      fun y : Matrix n n 𝔪.ResidueRing ↦ 𝔪.charOfTamePart ψ y.det := by
    ext y
    simp [hα.apply_det_eq_charOfTamePart hψ ⟨k, hk⟩, ← map_mul, ← det_mul]
  simp only [detKernel, modKernelStdSpace]
  rw [modKernel_mul_stdLevel_right (k := ⟨k, hk⟩), h_datum]

/-- Let `α` have weight `-c` and tame part `ψ` trivial outside the primes of `𝔪`, and let the primes
of `𝔪'` be those of `𝔪` and one new split prime `v`. Translate the datum of `χ ∘ det` modulo `𝔪`,
with `χ` the character made of `ψ`, in the Weil representation `pairWeil` by the transposed Hecke
coset representative of a subspace `U` of `(O/v)^n`, placed at `v` in the unitary group by
`ofSplitPlace`. The sum over `U` of these translates, with coefficients
`heckePolyCoeff X U = (-X) ^ i * q ^ (i choose 2)` for `i = dim U`, `q` the norm of `v` and `X` the
inverse of `α.frobValue n v`, is the datum of `χ ∘ det` modulo `𝔪'`. -/
lemma sum_heckePolyCoeff_smul_modDatum_eq_modDatum
    [hα : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) {v : FinPlace E} (hv : v ∉ 𝔪.places)
    (h_places : 𝔪'.places = insert v 𝔪.places) (h_split : v.IsSplit)
    (P : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns 1 1)))) :
    ∑ U : Submodule (ResField v) (n → ResField v),
        heckePolyCoeff (α.frobValue n v)⁻¹ U • pairWeil (stdSpace E n) (stdSpace E n) α α
          ((1, 1), 1, ofSplitPlace h_split (transposeGL (basicCosetRep U)))
          (modDatum (stdSpace E n) (stdSpace E n) 𝔪 (𝔪.charOfTamePart ψ ·.det) P) =
      modDatum (stdSpace E n) (stdSpace E n) 𝔪' (𝔪'.charOfTamePart ψ ·.det) P := by
  have h_conjDisjoint : (insert v 𝔪.places).IsConjDisjoint := by
    simpa [h_places] using 𝔪'.isConjDisjoint_places
  have h_unr : CharUnramifiedAt α.baseChange.finPart v :=
    hα.charUnramifiedAt (hψ v hv) (by simp_all)
  -- The datum for `𝔪` is the vacuum at `v`, which lies outside `𝔪.places` and its conjugate.
  set f := modDatum (stdSpace E n) (stdSpace E n) 𝔪 (𝔪.charOfTamePart ψ ·.det) P with hf
  have h_vac : ((stdSpace E n).hom (stdSpace E n)).projOn {v} f = f := by
    rw [hf, modDatum, projOn_integrated,
      projOn_schrodingerOp_vacElem _ (show Disjoint 𝔪.places.conjClosure {v} by grind)]
  -- Hence the sum puts in, at `v`, the product of `1 - q ^ l` over `l < corank`. This is the
  -- indicator of the invertible matrices, that is `ψ v ∘ det`, as `ψ v` is trivial.
  rw [(sum_heckePolyCoeff_smul_pairWeil h_unr h_unr h_split h_vac (α.frobValue n v)⁻¹).1]
  have hX : α.frobValue n v ≠ 0 := by simp [AutChar.frobValue, HeckeChar.atUniformizer]
  have h_local (x : Matrix n n (ResField v)) :
      ∏ l ∈ .range (card n - x.rank), (1 - v.q ^ l : ℂ) = ψ v x.det := by
    rw [hψ v hv, prod_range_corank_one_sub_q_pow]
  simp only [hf, modDatum, integrated_schrodingerOp, qPochhammer, inv_mul_cancel₀ hX, mul_one,
    h_local, liftFn_charOfTamePart_det_eq_residueDatum]
  -- The functions put in by `schrodingerOp` at `v` and at `𝔪.places` join to one function at
  -- `𝔪'.places = {v} ∪ 𝔪.places`.
  rw [← residueDatum_singleton_mul hv h_places, h_places, ← Set.singleton_union]
  have : IsSchwartzBruhat {v} (residueDatum (fun _ : Unit ↦ v)
      fun x : Unit → Matrix n n (ResField v) ↦ ψ v (x ()).det) := by
    simpa using isSchwartzBruhat_residueDatum (w := fun _ : Unit ↦ v)
      (fun x : Unit → Matrix n n (ResField v) ↦ ψ v (x ()).det) (by simpa)
  have : IsSchwartzBruhat 𝔪.places (residueDatum (Subtype.val : 𝔪.places → FinPlace E)
      fun S ↦ ∏ᶠ w : 𝔪.places, ψ w (S w : Matrix n n (ResField (w : FinPlace E))).det) :=
    by rw [← liftFn_charOfTamePart_det_eq_residueDatum (n := n) (ψ := ψ) 𝔪]; infer_instance
  exact (schrodingerOp_union (S := {v}) _ h_conjDisjoint (disjoint_singleton_left.2 hv) _).symm

/-- Let `α` have weight `-c` and tame part `ψ` trivial outside the primes of `𝔪`, and let the primes
of `𝔪'` be those of `𝔪` and one new prime `v`, of norm `q`. Let `X` be the inverse of
`α.frobValue n v`, which is the value at a uniformiser at `v` of the Hecke character `α.spaceChar N`
times `q ^ (N/2)`, where `N = card n`. Then the period for `𝔪'` is `∏ l < N, (1 - q ^ l X)`, which
is `qPochhammer q N X`, times the period for `𝔪`.

The factor is the sum, over the subspaces `U` of `(O/v)^n`, of the coefficients
`heckePolyCoeff X U`, evaluated by the q-binomial theorem. -/
lemma detPeriod_insert [h : α.HasWeight (fun τ : NumberField.InfinitePlace E ↦ -c τ) ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) (v : FinPlace E) (hv : v ∉ 𝔪.places)
    (h_places : 𝔪'.places = insert v 𝔪.places) :
    detPeriod n α c 𝔪' ψ =
      qPochhammer v.q (Fintype.card n) (α.frobValue n v)⁻¹ * detPeriod n α c 𝔪 ψ := by
  -- The datum for `𝔪'` is a combination of translates of that for `𝔪`, and a translate has the
  -- same period. The new prime `v` splits, as `𝔪'` is prime to its conjugate.
  have h_split : v.IsSplit := fun h_conj_eq ↦
    𝔪'.isConjDisjoint_places.notMem_of_mem_left (a := v) (by simp [h_places]) (by simp [*])
  -- `γ U` is the transpose of the Hecke coset representative at `v` attached to `U`.
  let γ (U : Submodule (ResField v) (n → ResField v)) : Gf E n :=
    ofSplitPlace h_split (transposeGL (basicCosetRep U))
  let X : ℂ := (α.frobValue n v)⁻¹
  -- Applying the theta functional to the identity of the data gives that of the kernels.
  have h_kernel (g : Gf E n) : detKernel n α c 𝔪' (𝔪'.charOfTamePart ψ ·.det) g =
      ∑ U, heckePolyCoeff X U * detKernel n α c 𝔪 (𝔪.charOfTamePart ψ ·.det) (g * γ U) := by
    simp only [detKernel, modKernelStdSpace, modKernel]
    rw [← sum_heckePolyCoeff_smul_modDatum_eq_modDatum (α := α) (c := c) hψ hv h_places h_split]
    simp [pairTheta, rep_apply_apply, Prod.mk_one_one, X, γ]
  -- The kernels have level `stdLevel`, so the class sums are integrals, which do not see
  -- translations.
  have h_level : stdLevel E n ≤ rightStabilizer (detKernel n α c 𝔪 (𝔪.charOfTamePart ψ ·.det)) :=
    stdLevel_le_rightStabilizer_detKernel hψ
  have h_level' : stdLevel E n ≤ rightStabilizer (detKernel n α c 𝔪' (𝔪'.charOfTamePart ψ ·.det)) :=
    stdLevel_le_rightStabilizer_detKernel fun w hw ↦ hψ w (by simp_all)
  have h_smooth :
      detKernel n α c 𝔪 (𝔪.charOfTamePart ψ ·.det) ∈ smoothInvariants (stdSpace E n).Γf :=
    ⟨forall_mem_range.2 (detKernel_stdEmbFin_mul _), Subgroup.isOpen_mono h_level isOpen_stdLevel⟩
  rw [detPeriod, stdClassSum, ← classIntegral_eq_classSum h_level',
    classIntegral_sum univ (fun U ↦ .mulLeft (heckePolyCoeff X U)) γ (fun _ ↦ h_smooth) h_kernel]
  -- The coefficients add up to the product by the `q`-binomial theorem.
  have h_coeff : ∑ U : Submodule (ResField v) (n → ResField v), heckePolyCoeff X U =
      qPochhammer v.q (card n) X := by
    simpa [← card_ResField] using q_binomial_submodule n (ResField v) ⊤ X
  simp [detPeriod, ← sum_mul, classIntegral_eq_classSum h_level, h_coeff, X]

end New.Rows
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.HeckeValues.TwistedRatio
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The algebraic part as a Hecke L-value, and products of L-values of twists

Let `p = (ν, z)` be a critical pair and `ϑ` a tame character of modulus `Q`. For the statements on
`algPart` and `integralAlgebraicPart` assume `z ≥ 2` and fix an index set with `2 z` elements
(`New.Data.CriticalPair.HasLiftRank`). The number `New.Data.CriticalPair.algPart` is the normalised
squared norm of the lift `New.Data.CriticalPair.trivialLift` of `ν ϑ`. It is positive and equals a
constant independent of `ϑ` times an `L`-value of `ν ϑ`, so the ratio of the absolute values of the
twisted and untwisted `L`-values, which is nonzero, is a ratio of values of `algPart`.

## Main definitions and results

* `New.Data.CriticalPair.algPart_pos`, `New.Data.CriticalPair.exists_ne_zero_algPart_eq_mul_L`: the
  number `New.Data.CriticalPair.algPart` is positive, and it is a nonzero constant independent of
  `ϑ` times an `L`-value of `ν ϑ`. `New.Data.CriticalPair.exists_algPart_eq_mul_L` states the value
  with the positivity.
* `New.Data.CriticalPair.ratio_eq_algPart_div`: the ratio `New.Data.CriticalPair.ratio` of the
  absolute values of twisted and untwisted `L`-values is a ratio of values of `algPart`.
* `New.Data.CriticalPair.exists_integralAlgebraicPart_eq_mul_L`,
  `New.Data.CriticalPair.ratio_eq_integralAlgebraicPart_div`: the same value and ratio for the
  multiple `New.Data.CriticalPair.integralAlgebraicPart`, with the `L`-value of `(ν ϑ)⁻¹`.
* `New.Data.CriticalPair.exists_ofAlgForm_trivialLift_eq_smul_lift`,
  `New.Data.CriticalPair.formAction_trivialLift`: the lift is a nonzero multiple of the theta lift
  of the constant function `1`, and the finite group of rank one at the chosen places fixes it.
* `New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`: the product `New.Exchange.lValueProd` of
  squared L-values for the twist is the untwisted one times a power of the norm of `Q` and the
  squared ratios at `1, …, p.z`.

Notions from other files:
* `New.Data.CriticalPair`: a critical pair `p = (ν, z)`, of an integer `1 ≤ z ≤ D.t` and a character
  `ν` of U(1)(𝔸) of weight `-c` with `z ≤ c ≤ 4 D.b`, whose tame part is supported on the chosen
  places (`New.Data.IsChosen`).
* `New.Data.TameChar`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame part supported on a finite
  set `Q` of places; `ϑ.normQ` is the product `N(Q)` of the norms of the places of `Q`.
* `New.AutChar.L`: `ν.L S` is the `L`-function of `x ↦ ν (x / x̄)` without the Euler factors at `S`
  and at the conjugates of the places of `S`, as an Euler product at real points `s > 1` and as
  its limit from the right at `s = 1`.
* `New.Data.CriticalPair.lValueData`: the data (`New.LValueData`) of the theta lift from U(1) to the
  definite `U(2 z)` for the character `ν ϑ`.
* `New.Data.CriticalPair.trivialLift`: the lift of `ν ϑ`, a nonzero multiple of the unscaled lift
  `New.LValueData.trivialLift`, which is the sum of the theta kernels over the classes of U(1).
* `New.Data.CriticalPair.algPart`: the number `‖φ‖ ^ 2 / N(Q) ^ (2 z - 1)`, where `φ` is the lift of
  `ν ϑ`; `integralAlgebraicPart` is a multiple of it by a natural number that does not depend on
  `ϑ`.

## Relation to the literature

Known; see `Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

/-!
## The algebraic part as a multiple of a Hecke L-value

Fix an index set `n` with `2 z` elements, where `z ≥ 2` (`New.Data.CriticalPair.HasLiftRank`).
`TameChar.one` is the trivial character, with `Q = ∅`.
-/

namespace New.Data.CriticalPair

open _root_.Fintype

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]

lemma one_le_cast_z (p : D.CriticalPair) : (1 : ℝ) ≤ p.z := mod_cast p.z_mem.left

/-- The weight `-c` of the character `ν` of a pair `p = (ν, z)`, that is, the function
`v ↦ -(p.negWeight v)` on `D.Φ` with `c = p.negWeight`, is not zero, as `1 ≤ z ≤ c(v)` for every
`v`. -/
lemma neg_negWeight_ne_zero (p : D.CriticalPair) : (fun v : D.Φ ↦ -(p.negWeight v : ℤ)) ≠ 0 := by
  refine Function.ne_iff.2 ⟨1, ?_⟩
  simpa [Nat.one_le_iff_ne_zero] using p.z_mem.left.trans (p.le_negWeight 1)

/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s = ±1`, the ratio `p.ratio ϑ s` of
the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of `ν⁻¹` is nonzero. -/
lemma ratio_ne_zero (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ) : p.ratio ϑ s ≠ 0 := by
  -- The weight `-c` of `ν` is not zero and `ϑ` has weight zero, so neither `L`-value vanishes.
  have h_num : (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z ≠ 0 := by
    refine (p.hasWeight.mul (ϑ.hasWeight.zpow s)).inv.L_ne_zero
      (D.finite_isChosen.union ϑ.Q.finite_toSet) ?_ p.one_le_cast_z
    simpa using p.neg_negWeight_ne_zero
  have h_den : p.character⁻¹.L {w | D.IsChosen w} p.z ≠ 0 :=
    p.hasWeight.inv.L_ne_zero D.finite_isChosen (neg_ne_zero.2 p.neg_negWeight_ne_zero)
      p.one_le_cast_z
  simpa [ratio] using And.intro h_num h_den

end New.Data.CriticalPair

/-!
## Products of squared L-values of a twist

The section opens with `New.Data.IsRegularFamily.heightLe_of_eq_zpow_mul`: for a family of twists
with `IsRegularFamily`, a bound on the height of a family of numbers survives multiplication by
powers of the norms of the moduli, such as the power in
`New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`.
-/

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange

variable {P : Parameters} {D : Data P}

/-- No place of the modulus `Q` of a tame character `ϑ` is a chosen place. -/
lemma TameChar.disjoint_isChosen_Q (ϑ : D.TameChar) :
    Disjoint {w : FinPlace D.E | D.IsChosen w} (ϑ.Q : Set (FinPlace D.E)) := by
  refine Set.disjoint_right.2 fun w hw ↦ ?_
  exact (D.normQ_mem_and_notMem_of_mem_Q ϑ (Or.inl hw)).right.left

/-- For `1 ≤ z ≤ p.z`, the ratio of the pair `p.lowerPoint z = (ν, z)` at a tame character `ϑ` and
a sign `s` is the quotient of the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of
`ν⁻¹`. -/
lemma CriticalPair.ratio_lowerPoint (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar) {z : ℕ}
    (hz : z ∈ Icc 1 p.z) :
    (p.lowerPoint z).ratio ϑ s =
      ‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) z‖ /
        ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} z‖ := by
  simp only [ratio, lowerPoint, inf_of_le_left (mem_Icc.1 hz).right,
    sup_of_le_right (mem_Icc.1 hz).left]

/-- Let `p` be a pair with character `ν`, let `ϑ` be a tame character of modulus `Q` and `s` a sign.
Recall `lValueProd S χ e = ∏_{w ∈ S} q_w ^ e ^ 2 * ∏_{1 ≤ z ≤ e} |L^S(z, χ)| ^ 2`. This product up
to `p.z` for `(ν ϑ ^ s)⁻¹`, away from the chosen places and `Q`, equals a product of three factors.
The first is `ϑ.normQ ^ p.z ^ 2`. The second is the product for `ν⁻¹`, away from the chosen places.
The third is the product of the squares of the ratios `|L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|` of the
pairs `p.lowerPoint z = (ν, z)` for `1 ≤ z ≤ p.z`. -/
lemma CriticalPair.lValueProd_eq_mul_prod_ratio_sq (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar) :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹ p.z
      =
      ϑ.normQ ^ p.z ^ 2 *
        (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z *
          ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) := by
  have h_norm : ∏ᶠ w ∈ {w | D.IsChosen w} ∪ (ϑ.Q : Set (FinPlace D.E)), FinPlace.q w =
      (∏ᶠ w ∈ {w | D.IsChosen w}, FinPlace.q w) * ϑ.normQ := by
    rw [finprod_mem_union ϑ.disjoint_isChosen_Q D.finite_isChosen ϑ.Q.finite_toSet,
      finprod_mem_coe_finset]
  have h_factor (z : ℕ) (hz : z ∈ Icc 1 p.z) :
      (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) z‖ : ℂ) ^ 2 =
        ‖p.character⁻¹.L {w | D.IsChosen w} z‖ ^ 2 * (p.lowerPoint z).ratio ϑ s ^ 2 := by
    -- As the ratio is not zero, neither is its denominator.
    have h_ratio : (p.lowerPoint z).ratio ϑ s ≠ 0 := (p.lowerPoint z).ratio_ne_zero ϑ s
    rw [p.ratio_lowerPoint s ϑ hz] at h_ratio ⊢
    rw [← mul_pow, mul_div_cancel₀ _ (div_ne_zero_iff.1 h_ratio).right]
  rw [lValueProd, lValueProd, h_norm]
  push_cast [prod_congr rfl h_factor, prod_mul_distrib]
  ring

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.ClassSums
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.AutChar.HasWeight end GRHReadable.New.AutChar.HasWeight
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# L-values of a pair as integral measures, and avatars of tame characters

For a pair `p` (`New.Data.CriticalPair`: a character `ν` of U(1) and a point `z`) ramified at the
chosen places, ratios of the values `L(z, (ν ϑ)⁻¹)`, as `ϑ` runs over tame characters
(`New.Data.TameChar`), are interpolated over `ℂ` by integral measures. The `ℓ`-adic form is in
`New.Congruences.Selmer.LValueSystems`.

* `New.Data.CriticalPair.exists_isTwistMeasure`: a function `F` of `ϑ` that is an integral measure
  at every modulus (`New.Data.TameChar.IsIntegralMeasure`) and gives a power of the ratio of
  `L`-values `New.Data.CriticalPair.ratio` on twists (`New.Data.CriticalPair.IsTwistMeasure`); the
  cases `z ≥ 2` and `z = 1` are `New.Data.CriticalPair.isTwistMeasure_integralAlgebraicPart` and
  `New.Data.CriticalPair.exists_isTwistMeasure_of_z_eq_one`.
* `New.Selmer.exists_tameChar_invAvatar_eq`: an anticyclotomic Galois character of auxiliary
  modulus that is trivial above `ℓ` is the `ℓ`-adic avatar of the inverse of a tame character
  (`New.Data.TameChar.invAvatar`).

Notions from other files:
* `New.IsAuxiliary S I`: The places of `I` have prime norm, neither they nor their conjugates lie in
  the set `S` of places, and their conjugates lie outside `I`.
* `New.Data.CriticalPair`: A character `p.character` of U(1) of weight `-p.negWeight` with tame part
  `p.tamePart`, and an integer `p.z` with `1 ≤ z ≤ c` at every infinite place.
* `New.Data.TameChar`: A character of U(1) of weight 0, with modulus a finite set `Q` of places and
  tame part `ψ` supported on `Q`; `New.Data.Twist` is the type of those that are twists of `D`.
* `New.Data.IsChosen`: The places dividing a fixed element `D.piM` of `E`; they carry the
  tame part of a pair.
* `New.Data.CriticalPair.ratio`: The absolute value of `L(z, (ν ϑ)⁻¹) / L(z, ν⁻¹)`, without the
  Euler factors at the chosen places, in the numerator also at the modulus of `ϑ`, and their
  conjugates.
* `New.Data.CriticalPair.IsRamified`: The tame part of the pair is nontrivial exactly at the chosen
  places.

## Relation to the literature
Known result: Integral group-ring elements interpolating twisted Hecke L-values, with norm
relations. The form proved here concerns tame anticyclotomic twists of a fixed modulus, and the
elements are integral at every prime away from it at once. At integers from 2 on, the element is the
squared norm of a theta lift from U(1); at 1 it is a theta period on U(2) times its conjugate and
gives the squared value. Adding a place multiplies the element by Euler factors. Source: N. Katz,
p-adic L-functions for CM fields, Invent. Math. 49 (1978); construction as theta elements:
Bertolini, Darmon, Invent. Math. 126 (1996), adelic form Chida, Hsieh, J. reine angew. Math. 741
(2018); Euler factor: Tamagawa, Ann. of Math. 77 (1963).
-/

open _root_.GRHReadable.New _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Rows _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.HeckeChar _root_.GRHReadable.New.Data _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.AutChar.HasWeight _root_.Unitary

namespace New.Data.CriticalPair

variable {P : Parameters} {D : Data P}

/-- For a critical pair `p` and a tame character `ϑ`, the product of their tame parts is trivial at
every place off the modulus `D.twistModulus ϑ 2`, whose places are the chosen places (the places
dividing `D.piM`) and those of `ϑ.Q`. -/
lemma tamePart_mul_tamePart_apply_eq_one_of_notMem (p : D.CriticalPair) (ϑ : D.TameChar) :
    ∀ w ∉ (D.twistModulus ϑ 2).places, (p.tamePart * ϑ.tamePart) w = 1 := by
  simp_all [places_twistModulus, p.tamePart_eq_one, ϑ.tamePart_eq_one]

/-- For a critical pair `p = (ν, z)`, let `H` say that `n` has `2 z` elements and `z ≥ 2`. Then
`integralAlgebraicPart H`, an integral multiple of the algebraic part of the twisted `L`-value at
`z`, has the properties of `IsTwistMeasure {z} 0`: it is nonzero at the trivial character; at each
modulus it is evaluation on finitely many points with coefficients integral away from that modulus
(an integral measure); it is multiplied by the inverse Euler factors with exponent `z` when a place
is added; and at a twist it is its value at the trivial character times `p.ratio`, the absolute
value of the ratio of the twisted to the untwisted `L`-value. -/
theorem isTwistMeasure_integralAlgebraicPart {p : D.CriticalPair} {n : Type} [Fintype n]
    [DecidableEq n] (H : p.HasLiftRank n) :
    p.IsTwistMeasure {p.z} 0 (integralAlgebraicPart H) := by
  refine ⟨integralAlgebraicPart_ne_zero H TameChar.one, isIntegralMeasure_integralAlgebraicPart H,
    fun ϑ ϑ' v hv hQ hχ _ ↦ by simpa using integralAlgebraicPart_insert H hv hQ hχ, fun ϑ ↦ ?_⟩
  simp [ratio_eq_integralAlgebraicPart_div H ϑ,
    mul_div_cancel₀ _ (integralAlgebraicPart_ne_zero H TameChar.one)]

/-- For `p = (ν, z)` a critical pair with `ν = p.character` of weight `-c`, where `c = p.negWeight`,
and `ϑ` a tame character, `ν ϑ υ` has weight `-(c - 1)` and the product of the tame parts of `ν`
and `ϑ` as tame part. Here `υ = upsilonU1` is the restriction to the norm-one ideles of the fixed
splitting Hecke character of `E`. -/
lemma hasWeight_mul_upsilonU1 (p : D.CriticalPair) (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar * upsilonU1 ^ 1).HasWeight
      (fun τ : D.Φ ↦ -((p.negWeight τ - 1 : ℕ) : ℤ)) (p.tamePart * ϑ.tamePart) := by
  have h_one_le (τ : D.Φ) : 1 ≤ p.negWeight τ := p.z_mem.1.trans (p.le_negWeight τ)
  exact ((p.hasWeight.mul ϑ.hasWeight).mul_upsilonU1_pow 1).of_weight_eq (by grind [add_zero])

/-- Let `p = (ν, z)` be a critical pair with `ν = p.character` of weight `-c`, whose tame part is
nontrivial exactly at the chosen places, those dividing `D.piM` (`IsRamified`). For a twist `ϑ`, a
tame character whose tame part is nontrivial at each place of its modulus `Q`, let `Λ` be the period
(`detPeriod`) on the rank-two unitary group of the character `ν ϑ υ`, in weight `c - 1`, with the
modulus `D.twistModulus ϑ 2` and the product of the tame parts of `ν` and `ϑ`. Here `υ = upsilonU1`
is the restriction to the norm-one ideles of the fixed splitting Hecke character. Then there is a
constant `C`, independent of `ϑ`, such that `Λ ≠ 0`, `C ≠ 0` and `C * ‖Λ‖ ^ 2` is
`Exchange.lValueProd`: the norms of the places in `S = {w | D.IsChosen w} ∪ Q` multiplied together,
times `|L(1, (ν ϑ)⁻¹)| ^ 2` without the Euler factors at `S` and its conjugate. -/
lemma exists_mul_norm_sq_detPeriod_eq {p : D.CriticalPair} (h_ram : p.IsRamified) :
    ∃ C : ℝ, ∀ ϑ : D.Twist,
      detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
        (fun τ : D.Φ ↦ p.negWeight τ - 1)
          (D.twistModulus ϑ.toTameChar 2) (p.tamePart * ϑ.tamePart) ≠ 0 ∧
        C ≠ 0 ∧
        C * ‖detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
          (fun τ : D.Φ ↦ p.negWeight τ - 1)
            (D.twistModulus ϑ.toTameChar 2) (p.tamePart * ϑ.tamePart)‖ ^ 2 =
          Exchange.lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
            (p.character * ϑ.toAutChar)⁻¹ 1 := by
  -- `exists_mul_stdClassSum_modKernelStdSpace_eq_one` gives `γ` with `γ * Λ = 1` and
  -- `‖γ‖ ^ 2 = C / lValueProd`.
  obtain ⟨C, exists_period_inv⟩ := exists_mul_stdClassSum_modKernelStdSpace_eq_one _ even_two
    (fun τ : D.Φ ↦ p.negWeight τ - 1)
  refine ⟨C, fun ϑ ↦ ?_⟩
  set Λ : ℂ := detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
    (fun τ : D.Φ ↦ p.negWeight τ - 1) (D.twistModulus ϑ.1 2) (p.tamePart * ϑ.tamePart)
  obtain ⟨γ, norm_γ, eq_γ⟩ :=
    exists_period_inv (isTameFor_of_hasWeight (c := 2) ϑ (hasWeight_mul_upsilonU1 p ϑ.1) h_ram)
  have h_norm : ‖γ‖ * ‖Λ‖ = 1 := by rw [← norm_mul, show γ * Λ = 1 from eq_γ 1, norm_one]
  have h_sq : ‖γ‖ ^ 2 =
      C / Exchange.lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ 1 := by
    simpa [places_twistModulus, inv_mul_cancel_comm] using norm_γ
  grind [norm_zero]

open scoped _root_.Classical in
/-- Let `p = (ν, z)` be a critical pair with `ν = p.character` of weight `-c`. Let `ϑ'` be the tame
character `ϑ` (same `toAutChar` and `tamePart`) with modulus `Q ∪ {v}` instead of `Q`, where
`v ∉ Q`. Let `υ = upsilonU1` be the restriction to the norm-one ideles of the fixed splitting Hecke
character. Replacing `ϑ` by `ϑ'` multiplies by `(1 - X) * (1 - q * X)` the period `detPeriod` of
`ν ϑ υ` on the rank-two unitary group, in weight `c - 1`, with the tame part of `ν` times that of
`ϑ`, at the modulus `D.twistModulus ϑ 2` (the chosen places to the exponent `2`, times `Q`). Here
`q` is the norm of `v`, and `X⁻¹` is `AutChar.frobValue` in rank two:
`q * (ν ϑ υ)(ϖ / ϖ̄) / υ(ϖ) ^ 2` for a uniformizer `ϖ` at `v`, where `υ(ϖ)` is the value of the
Hecke character itself. -/
lemma detPeriod_mul_upsilonU1_insert {p : D.CriticalPair} {ϑ ϑ' : D.TameChar} {v : FinPlace D.E}
    (hv : v ∉ ϑ.Q) (hQ : ϑ'.Q = insert v ϑ.Q) (hχ : ϑ'.toAutChar = ϑ.toAutChar)
    (hψ : ϑ'.tamePart = ϑ.tamePart) :
    detPeriod (Fin 2) (p.character * ϑ'.toAutChar * upsilonU1 ^ 1) (fun τ : D.Φ ↦ p.negWeight τ - 1)
        (D.twistModulus ϑ' 2) (p.tamePart * ϑ'.tamePart) =
      SiegelWeil.qPochhammer v.q 2
          ((p.character * ϑ.toAutChar * upsilonU1 ^ 1).frobValue (Fin 2) v)⁻¹ *
        detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1)
          (fun τ : D.Φ ↦ p.negWeight τ - 1)
          (D.twistModulus ϑ 2) (p.tamePart * ϑ.tamePart) := by
  have h_off : ∀ w ∉ (D.twistModulus ϑ 2).places, (p.tamePart * ϑ'.tamePart) w = 1 := by
    simpa [hψ] using p.tamePart_mul_tamePart_apply_eq_one_of_notMem ϑ
  have h_notMem : v ∉ (D.twistModulus ϑ 2).places := by
    simp [places_twistModulus, IsChosen, hv, hQ, D.normQ_mem_and_notMem_of_mem_Q ϑ']
  have h_places : (D.twistModulus ϑ' 2).places = insert v (D.twistModulus ϑ 2).places := by
    simp [places_twistModulus, hQ]
  simpa [hχ, hψ] using
    detPeriod_insert (n := Fin 2) (h := hasWeight_mul_upsilonU1 p ϑ') h_off v h_notMem h_places

/-- For a critical pair `p = (ν, z)` with `ν = p.character` of weight `-c` and `υ = upsilonU1`,
there is `N ≠ 0` such that `F ϑ' = ‖D.chosenGroupOrder * N * Λ ϑ'‖ ^ 2` is an integral measure at
the modulus of every tame character `ϑ`: on the characters `ϑ'` with `ϑ'.Q = ϑ.Q` it is a sum
`∑ a, c_a * ϑ'(u_a)`, with fixed norm-one ideles `u_a` and coefficients `c_a` integral at every
prime not dividing the norm of `ϑ.Q`. Here `Λ ϑ'` is the period `detPeriod` of `ν ϑ' υ` on the
rank-two unitary group, a sum over classes at the standard level, in weight `c - 1`, with tame part
that of `ν ϑ'` and modulus `D.twistModulus ϑ' 2`, the chosen places to the exponent `2` times
`ϑ'.Q`. -/
lemma exists_isIntegralMeasure_norm_sq_detPeriod (p : D.CriticalPair) :
    ∃ N ≠ (0 : ℂ), ∀ ϑ : D.TameChar, ϑ.IsIntegralMeasure fun ϑ' : D.TameChar ↦
      ‖D.chosenGroupOrder * N *
        detPeriod (Fin 2) (p.character * ϑ'.toAutChar * upsilonU1 ^ 1)
          (fun τ : D.Φ ↦ p.negWeight τ - 1)
          (D.twistModulus ϑ' 2) (p.tamePart * ϑ'.tamePart)‖ ^ 2 := by
  classical
  -- The period is a weighted sum of kernel values at points `g x` that depend only on the modulus,
  -- and `N` times such a value is integral once `g x` is moved to an integral point.
  let c (τ : D.Φ) : ℕ := p.negWeight τ - 1
  have weight (ϑ : D.TameChar) :
      (p.character * ϑ.toAutChar * upsilonU1 ^ 1).HasWeight (-c ·) (p.tamePart * ϑ.tamePart) :=
    hasWeight_mul_upsilonU1 p ϑ
  -- The polynomial `∏ τ, det ^ c τ` of the kernel is homogeneous of degree `2 * ∑ c`.
  have h_homog : (∏ τ, (variableMinor τ id id : MvPolynomial (D.Φ × Fin 2 × Fin 2) ℂ) ^ c τ)
      |>.IsHomogeneous (univ.sum c * 2) := by
    rw [isHomogeneous_iff_aeval_smul_X]
    simp [variableMinor, det_apply', prod_pow_eq_pow_sum, prod_smul, ← smul_sum, smul_pow, pow_mul,
      sq, mul_smul]
  obtain ⟨N, hN, ker_int⟩ := exists_ne_zero_isModKernelScale (Fin 2) (Fin 2) D (univ.sum c * 2)
  refine ⟨N, hN, fun ϑ ↦ ?_⟩
  let g (x : StdClasses (stdLevel D.E (Fin 2)) × GL (Fin 2) (D.twistModulus ϑ 2).ResidueRing) :
    Gf D.E (Fin 2) :=
    x.1.out * (Rows.liftMod x.2).1
  let θ : Gf D.E (Fin 2) → ℂ :=
    detKernel (Fin 2) (p.character * TameChar.one.toAutChar * upsilonU1 ^ 1) c (D.twistModulus ϑ 2)
      (Pi.single 1 1)
  -- The point of the measure at `x` is `det (g x)`; its coefficient is `chosenGroupOrder` over
  -- the order of the automorphism group of the class, times `N * θ`.
  let coeff (x : StdClasses (stdLevel D.E (Fin 2)) × GL (Fin 2) (D.twistModulus ϑ 2).ResidueRing) :
    ℂ :=
    D.chosenGroupOrder / Nat.card (classAut stdRatPoints (stdLevel _ (Fin 2)) x.1.out) *
      (N * θ (g x))
  have h_coeff : ∀ x, coeff x ∈ Seesaw.integralAway ϑ.normQ := by
    refine fun x ↦ mul_mem ?_ fun l _ hl j ↦ ?_
    · -- Minkowski's lemma: `chosenGroupOrder` over the order of the group is an integer.
      exact Seesaw.div_mem_integralAway
        ((D.card_classAut_dvd_chosenGroupOrder (by simpa using D.nat_le_of_hasLogBound) le_rfl
          x.1.out).mul_right (_ ^ 0))
    -- Move `g x` by a rational point until it is integral at `l`.
    obtain ⟨r, hr, -⟩ := exists_mul_mem_integralAbove l (g x) 1
    simp_rw [θ, ← detKernel_stdEmbFin_mul _ r (g x)]
    let _ : PadicPlace l := ⟨j⟩
    refine ker_int.norm_le_one (weight .one) (weight .one) D.normQ_mul_M_pow_mem_modulus
      (by simp [ite_mem, Pi.single_apply]) h_homog hl (by simp) hr
      ⟨∏ τ, det (of (.X ⟨τ, ·, ·⟩)) ^ c τ, ?_⟩
    simp [variableMinor, det_apply]
  have h_twist (μ : AutChar D.E) (x : Gf D.E (Fin 2)) :
      detKernel (Fin 2) (p.character * μ * upsilonU1 ^ 1) c (D.twistModulus ϑ 2) (Pi.single 1 1) x =
        μ.1 (detFin 1 x) * θ x := by
    simp [θ, detKernel, modKernel_twist]
    ac_rfl
  -- So the period at a character of modulus `ϑ.Q` is a sum of multiples of its values.
  have h_period (ϑ' : D.TameChar) (hQ : ϑ'.Q = ϑ.Q) :
      detPeriod (Fin 2) (p.character * ϑ'.toAutChar * upsilonU1 ^ 1) c (D.twistModulus ϑ' 2)
        (p.tamePart * ϑ'.tamePart) =
        stdClassSum (stdLevel D.E (Fin 2)) fun x ↦ ∑ y :
          GL (Fin 2) (D.twistModulus ϑ 2).ResidueRing,
          ϑ'.toAutChar.1 (detFin 1 (x * (liftMod y).1)) * θ (x * (liftMod y).1) := by
    have h_weight : (p.character * ϑ'.toAutChar * upsilonU1 ^ 1).HasWeight (-c ·)
      (p.tamePart * ϑ'.tamePart) := weight ϑ'
    obtain ⟨μ, Q, ψ⟩ := ϑ'
    subst hQ
    simp_rw [← h_twist]
    exact detPeriod_eq_stdClassSum_sum (p.tamePart_mul_tamePart_apply_eq_one_of_notMem _)
  refine .norm_sq _ ⟨_, inferInstance, fun x ↦ detFin 1 (g x), coeff, h_coeff, fun ϑ' hQ ↦ ?_⟩
  simp [↓h_period ϑ' hQ, coeff, g, c, classSum, mul_sum, Fintype.sum_prod_type, Rat.smul_def,
    division_def, ↓finsum_eq_sum_of_fintype]
  ac_rfl

open scoped _root_.Classical in
/-- Let `p = (ν, 1)` be a critical pair, that is, a character `ν` of U(1) with the point `1`, whose
tame part is nontrivial exactly at the chosen places, those dividing `D.piM` (`IsRamified`). There
is a function `F` of tame characters with the properties of `IsTwistMeasure {0, 1} 1`: it is nonzero
at the trivial character; at each modulus it is evaluation on finitely many points with coefficients
integral away from that modulus (an integral measure); adding a place of norm `q` multiplies it by
the inverse Euler factors with denominators `q ^ 0` and `q ^ 1`; and at a twist `ϑ` it is
`F 1 * normQ ϑ * r ^ 2`, where `r = p.ratio ϑ` is the ratio of the absolute values of the twisted
and untwisted `L`-values at `1`. -/
theorem exists_isTwistMeasure_of_z_eq_one {p : D.CriticalPair} (h_ram : p.IsRamified)
    (hz : p.z = 1) :
    ∃ F : D.TameChar → ℂ, p.IsTwistMeasure {0, 1} 1 F := by
  -- Take the squared absolute value of a fixed multiple of the period `detPeriod` in rank two of
  -- `ν ϑ υ`.
  let Λ (ϑ : D.TameChar) : ℂ :=
    detPeriod (Fin 2) (p.character * ϑ.toAutChar * upsilonU1 ^ 1) (fun τ : D.Φ ↦ p.negWeight τ - 1)
      (D.twistModulus ϑ 2) (p.tamePart * ϑ.tamePart)
  -- `D.chosenGroupOrder * N` clears the denominators of the period; `C` relates its size at a
  -- twist to `L`-values.
  obtain ⟨N, hN, h_measure⟩ := exists_isIntegralMeasure_norm_sq_detPeriod p
  obtain ⟨C, Λ_twist⟩ : ∃ C : ℝ, ∀ ϑ : D.Twist, Λ ϑ.1 ≠ 0 ∧ C ≠ 0 ∧
      C * ‖Λ ϑ.1‖ ^ 2 =
        Exchange.lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ 1 :=
    exists_mul_norm_sq_detPeriod_eq h_ram
  refine ⟨fun ϑ ↦ ‖D.chosenGroupOrder * N * Λ ϑ‖ ^ 2,
    ⟨?_, h_measure, fun ϑ ϑ' v hv hQ hχ hψ ↦ ?_,
      fun ϑ ↦ ?_⟩⟩
  · obtain ⟨h_ne_zero, -, -⟩ := Λ_twist 1
    simp [NeZero.ne, hN, h_ne_zero]
  · -- The squared norm of `(1 - X) * (1 - v.q * X)` is the stated product of inverse Euler factors.
    have h_period : Λ ϑ' = SiegelWeil.qPochhammer v.q 2
        ((p.character * ϑ.toAutChar * upsilonU1 ^ 1).frobValue (Fin 2) v)⁻¹ * Λ ϑ :=
      detPeriod_mul_upsilonU1_insert hv hQ hχ hψ
    simp [h_period, ↓← mul_conj', AutChar.frobValue, AutChar.spaceChar, ← ofReal_pow,
      prod_range, inv_eq_conj, prod_mul_distrib]
    ring
  · -- Compare `Λ_twist` at `ϑ` and at `1`: the two values of `lValueProd` differ by the factor
    -- in `lValueProd_eq_mul_prod_ratio_sq`, and `C ≠ 0` cancels.
    have h_sq : (‖Λ ϑ.1‖ : ℂ) ^ 2 =
        ‖Λ TameChar.one‖ ^ 2 * (ϑ.normQ * p.ratio ϑ ^ 2) := by
      have h_ratio : Exchange.lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
          (p.character * ϑ.toAutChar ^ (1 : ℤˣ).val)⁻¹ p.z = ϑ.normQ ^ p.z ^ 2 *
            (Exchange.lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z *
              ∏ k ∈ Icc 1 p.z, (p.lowerPoint k).ratio ϑ.1 1 ^ 2) :=
        p.lValueProd_eq_mul_prod_ratio_sq 1 ϑ.1
      obtain ⟨-, hC, h_one⟩ := Λ_twist 1
      obtain ⟨-, -, h_ϑ⟩ := Λ_twist ϑ
      -- With `z = 1` the product has one factor, the square of the ratio; divide by `C` after
      -- casting the identities for `ϑ` and `1` to `ℝ`.
      simp [ratio, lowerPoint, hz,
        toAutChar_one_and_toTwist_one_and_Q_one] at h_ratio h_one h_ϑ ⊢
      norm_cast at *
      grind
    simp only [norm_mul, mul_pow, ofReal_mul, pow_one, h_sq]
    ring

/-- Let `p = (ν, z)` be a critical pair, that is, a character `ν` of U(1) with an integer
`1 ≤ z ≤ c`, `-c` its weight, whose tame part is nontrivial exactly at the chosen places, those
dividing `D.piM` (`IsRamified`). Some function `F` of tame characters has the properties of
`IsTwistMeasure I m`: it is nonzero at the trivial character; at each modulus it is evaluation on
finitely many points with coefficients integral away from that modulus (an integral measure); adding
a place of norm `q` multiplies it by the inverse Euler factors with denominators `q ^ l`, `l ∈ I`;
and at a twist `ϑ` it is `F 1 * normQ ϑ ^ m * r ^ (m + 1)`, where `r = p.ratio ϑ` is the ratio of
twisted and untwisted `L`-values at `z` in absolute value. For `z ≥ 2`, which is what
`HasLiftRank` asks besides `2 z` indices, `I = {z}`, `m = 0` and `F` is `integralAlgebraicPart`, an
integral multiple of the algebraic part of the `L`-value. For `z = 1`, `I = {0, 1}` and `m = 1`, so
that the square of the ratio occurs. -/
theorem exists_isTwistMeasure {p : D.CriticalPair} (h_ram : p.IsRamified) :
    ∃ F : D.TameChar → ℂ,
      (∀ H : p.HasLiftRank (Fin (2 * p.z)), F = integralAlgebraicPart H) ∧
      p.IsTwistMeasure (if p.z = 1 then {0, 1} else {p.z}) (if p.z = 1 then 1 else 0) F := by
  obtain ⟨hz_pos, -⟩ := p.z_mem
  obtain hz | hz := hz_pos.lt_or_eq'
  · have H : p.HasLiftRank (Fin (2 * p.z)) := ⟨card_fin _, hz⟩
    exact ⟨integralAlgebraicPart H, fun _ ↦ rfl, by
      simpa [hz.ne'] using isTwistMeasure_integralAlgebraicPart H⟩
  · obtain ⟨F, hF⟩ := exists_isTwistMeasure_of_z_eq_one h_ram hz
    exact ⟨F, fun H ↦ absurd H.2 (by omega), by simpa [hz] using hF⟩

end New.Data.CriticalPair

namespace New.Selmer

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]

variable [PadicIso ℓ]

/-- If a finite idele `x` of `E` has the Artin symbol `g` in the absolute Galois group `AbsGal D`,
then `τ.invAvatar`, the `ℓ`-adic avatar of the inverse of a tame character `τ`, takes at `g` the
value `ιℓ (b⁻¹)`, with `b` the value at `x` of the base change of `τ` and `ιℓ` the fixed
isomorphism of `ℂ` with the algebraic closure of the `ℓ`-adic numbers. -/
lemma invAvatar_eq_of_artinMap_eq {τ : D.TameChar} {x : (𝔸f D.E)ˣ} {g : AbsGal D}
    (hx : artinMap (AbsGal D) x = g) :
    τ.invAvatar g = ιℓ (τ.toAutChar.baseChange.finPart x)⁻¹ := by
  -- The formula for the avatar; the type is `0`, so the product over the embeddings is `1`.
  refine (AlgHeckeChar.avatar_apply_of_artinMap_eq _ hx).trans ?_
  simp [toAlgebraic, IsHeckeOfType.toAlgebraic, AlgHeckeChar.character, AlgHeckeChar.infinityType]

/-- Let `ℓ` be the fixed prime, `E = D.E` the CM field of the data `D`, `Ω` the algebraic closure of
`ℚ`, and `I` a finite set of places of `E` that is auxiliary for `badPlaces D ℓ`, the places
dividing `ℓ * D.M * D.N`: the places of `I` have prime norm, their conjugates are outside `I`, and
neither they nor their conjugates are bad. Let `ψ : Gal(Ω/E) → ℚ̄_ℓ` be a locally constant character
with `ψ(Art x) = η(x / x̄)` for an idele class character `η` of modulus `I` that is trivial on the
local components at the places over `ℓ` (`IsFromU1`). Then `ψ = τ.invAvatar` for some `τ` with
modulus `I` in `D.TameChar`, the weight-zero tamely ramified characters of U(1)(𝔸) of `E`. -/
lemma exists_tameChar_invAvatar_eq {I : Finset (FinPlace D.E)} (hI : IsAuxiliary (badPlaces D ℓ) I)
    {ψ : Gal(Ω/D.E) →* PadicAlgCl ℓ} (hψ : IsFromU1 (placesDividing D.E ℓ) I ψ) :
    ∃ τ : D.TameChar, τ.Q = I ∧ ψ = τ.invAvatar := by
  -- `ψ (Art x) = η (x / star x)` for a character `η` of the finite ideles that kills the
  -- principal ones. Restricted to U(1), `η` factors through the class group of tame level `I`, so
  -- it comes from a tame character `μ`; then `ψ` is `TameChar.invAvatar` of `μ⁻¹`.
  obtain ⟨η, η_rat, η_int, η_art⟩ : ∃ η : (𝔸f D.E)ˣ →* PadicAlgCl ℓ,
      (∀ y : D.Eˣ, η (principalIdele y) = 1) ∧
      (∀ a ∈ idelesUnitOff (placesDividing D.E ℓ).conjClosure,
        (∀ w ∈ ↑I \ (placesDividing D.E ℓ).conjClosure,
          Valued.v ((ideleAt w a : LocField w) - 1) < 1) → η a = 1) ∧
      ∀ (x : (𝔸f D.E)ˣ) (g : Gal(Ω/D.E)), artinMap Gal(Ω/D.E) x = g → ψ g = η (x / star x) :=
    hψ.exists_ideleChar
  let toFinIdele : unitary (𝔸 D.E) →* (𝔸f D.E)ˣ :=
    (Units.map (MonoidHom.snd (NumberField.InfinitePlace D.E → ℂ) (𝔸f D.E))).comp Unitary.toUnits
  let η' : unitary (𝔸 D.E) →* PadicAlgCl ℓ := η.comp toFinIdele
  -- `η'` is trivial on rational points and on integral points that are `1` modulo `I`.
  have rat_le : rationalU1 ≤ η'.ker := by
    intro u hu
    obtain ⟨y, hy⟩ := exists_unitary_of_mem_rationalU1 hu
    have h_principal : toFinIdele u = principalIdele (Unitary.toUnits y) :=
      Units.ext (by simp [toFinIdele, ← hy])
    simp [η', h_principal, η_rat]
  have int_le : integralU1 I ≤ η'.ker := fun u ⟨hu, hu_red⟩ ↦
    η_int _ (idelesUnitOff_mono bot_le (idelesUnitOff_empty.ge ⟨hu, star_mem_Ô hu⟩))
      fun w hw ↦ residue_eq_iff_valuation_sub_lt_one.1 (hu_red w hw.1)
  let χ : unitary (𝔸 D.E) ⧸ (rationalU1 ⊔ integralU1 I) →* ℂ :=
    MonoidHom.comp ιℓ.symm (QuotientGroup.lift _ η' (sup_le rat_le int_le))
  -- The character `χ` is that of a member `μ` of `tameChars I`.
  obtain ⟨μ, hμ⟩ := AutChar.exists_mem_tameChars χ
  refine ⟨tameCharOfAuxiliary I hI μ⁻¹, rfl, MonoidHom.ext fun g ↦ ?_⟩
  obtain ⟨x, hx⟩ := artinMap_surjective (AbsGal D) g
  let u : unitary (𝔸 D.E) := divStar (finIdeleIncl x)
  have h_baseChange : (μ.val.1.baseChange.finPart x : ℂ) = μ.val.1.val u := rfl
  calc ψ g = η (x / star x) := η_art x g hx
    _ = η' u := congrArg η (Units.ext rfl)
    _ = ιℓ (μ.val.1.val u) := ιℓ.symm_apply_eq.1 (hμ u).symm
    _ = (tameCharOfAuxiliary I hI μ⁻¹).invAvatar g := by
      simp [invAvatar_eq_of_artinMap_eq hx, h_baseChange, -map_inv₀]

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.StickelbergerSystems
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Stickelberger systems

A Stickelberger system consists of elements `Θ_Q` of the group rings over `ℤ̄_ℓ` of the class groups
`Cl_Q` of norm-one finite ideles, one for each finite set `Q` of places. Their values under
characters for `Q` change by Euler factors when `Q` grows to an auxiliary set. A character for
`Q` is a Galois character with `IsFromU1 (placesDividing E ℓ) Q`; it is read on `Cl_Q` through
`y / ȳ ↦ Art y`. Its order is not assumed to be a power of `ℓ`.

* `New.Selmer.U1ClassGroup`, `New.Selmer.groupRingEval`: the group `Cl_Q`, and the value of a
  function on the Galois group at an element of its group ring.
* `New.Selmer.StickelbergerSystem`, `New.Selmer.StickelbergerSystem.β`: the systems and their
  constant.

Notions from other files:
* `New.Ω`: the algebraic closure of `ℚ` into which every number field in this file is embedded;
  `Gal(Ω/E)` is the absolute Galois group of `E`, and `New.ClosurePlace` is the type of places
  (valuation subrings) of `Ω`.
* `New.IsFromU1 S I χ`, for sets `S` and `I` of finite places of a CM field `E`: the Galois
  character `χ` is locally constant and satisfies `χ(Art y) = η(y / ȳ)` for an idele class
  character `η` that is trivial on the local components at `S` and its conjugates and has
  modulus `I` away from these places.
* `New.IsAuxiliary S Q`: the places of `Q` have prime norm, neither they nor their conjugates lie in
  `S`, and their conjugates lie outside `Q`.
* `New.ellVal`: the valuation `v` on `ℚ̄_ℓ` with `v ℓ = 1`, cut off below at `0`; `New.intQpBar ℓ`
  is the ring `ℤ̄_ℓ` of integral elements.
* `New.artinMap`: the Artin map from the finite ideles to the abelianised Galois group.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Finset _root_.Finset

open scoped _root_.ENNReal

section Characters

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {C C' : Type*}
  [CommMonoid C] [CommMonoid C'] {S I I' : Set (FinPlace E)} {χ χ' : Gal(Ω/E) →* C}

/-- Enlarging the modulus: let the character `χ` of the absolute Galois group `Gal(Ω/E)` satisfy
`χ(Art y) = η(y / ȳ)` for an idele class character `η` of modulus `I` that is trivial at the places
of `S` and their conjugates (`IsFromU1 S I χ`). Then the same holds for any modulus `I'` that
contains `I`. -/
lemma IsFromU1.mono (hχ : IsFromU1 S I χ) (h_subset : I ⊆ I') : IsFromU1 S I' χ := by
  obtain ⟨η, η_principal, η_unit, η_artin⟩ := hχ.exists_ideleChar
  exact ⟨hχ.isLocallyConstant, η, η_principal,
    fun a ha h_one ↦ η_unit a ha fun w ⟨hw_mem, hw⟩ ↦ h_one w ⟨h_subset hw_mem, hw⟩, η_artin⟩

end Characters

/-- Let `I'` be a finite set of places of a CM field that is auxiliary for `S`: its places have
prime norm, neither they nor their conjugates lie in `S`, and their conjugates lie outside `I'`.
Then every subset `I` of `I'` is auxiliary for `S`. -/
lemma IsAuxiliary.mono {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    {S I I' : Finset (FinPlace E)} (h_aux : IsAuxiliary S I') (h_subset : I ⊆ I') :
    IsAuxiliary S I := by
  intro v hv
  obtain ⟨hvS, h_prime, h_star_notMem, h_starS⟩ := h_aux v (h_subset hv)
  exact ⟨hvS, h_prime, fun h_mem ↦ h_star_notMem (h_subset h_mem), h_starS⟩

namespace Selmer

section ClassGroup

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  (Q : Finset (FinPlace E))

variable {Q}

/-- Let `E` be a CM field, `Gal(Ω/E)` its absolute Galois group, and `Q` a finite set of places of
`E`. Let the character `χ` of `Gal(Ω/E)` satisfy `χ(Art y) = η(y / ȳ)` for an idele class character
`η` of modulus `Q` that is trivial at the places of `S` and their conjugates (`IsFromU1 S Q χ`). If
the image of `g` in the abelianised Galois group is the Artin symbol of the idele `y`, then `χ` has
the same value at `g` and at `galoisLift (divStarClass Q y)`, the chosen Galois element for the
class of `y / ȳ` in `Cl_Q`. -/
lemma _root_.GRHReadable.New.IsFromU1.apply_galoisLift {C : Type*} [CommMonoid C] {S : Set (FinPlace E)}
    {χ : Gal(Ω/E) →* C} (hχ : IsFromU1 S Q χ) {y : (𝔸f E)ˣ} {g : Gal(Ω/E)}
    (hy : artinMap Gal(Ω/E) y = g) : χ (galoisLift (divStarClass Q y)) = χ g := by
  -- On norm-one ideles the idele character of `χ` factors through a homomorphism `η'` on `Cl_Q`;
  -- both sides are the value of `η'` at the class of `y / ȳ`.
  obtain ⟨η, η_principal, η_unit, η_artin⟩ : ∃ η : (𝔸f E)ˣ →* C,
      (∀ x : Eˣ, η (principalIdele x) = 1) ∧ (∀ a ∈ idelesUnitOff (Set.conjClosure S),
        (∀ w ∈ (Q : Set _) \ S.conjClosure, Valued.v ((ideleAt w a).val - 1) < 1) → η a = 1) ∧
      ∀ (x : (𝔸f E)ˣ) (h : Gal(Ω/E)), artinMap Gal(Ω/E) x = h → χ h = η (x / star x) :=
    hχ.exists_ideleChar
  let η' : U1ClassGroup Q →* C := QuotientGroup.lift _ (η.comp Unitary.toUnits) <| by
    refine (Subgroup.closure_le (MonoidHom.ker _)).2 ?_
    rintro u (⟨x, hx⟩ | ⟨h_unit, h_one⟩)
    · simpa [← hx] using η_principal x
    · exact η_unit _ (idelesUnitOff_mono bot_le h_unit) fun w ⟨hw, _⟩ ↦ h_one w hw
  have hη' (x : (𝔸f E)ˣ) : η' (divStarClass Q x) = η (x / star x) :=
    congrArg η (Units.ext rfl : Unitary.toUnits (divStar x) = x / star x)
  -- By definition, `galoisLift` lifts the Artin symbol of a chosen preimage `z` of the class.
  let z : (𝔸f E)ˣ := Function.surjInv (divStarClass_surjective Q) (divStarClass Q y)
  have h_lift : artinMap Gal(Ω/E) z = galoisLift (divStarClass Q y) := (Quotient.out_eq _).symm
  calc χ (galoisLift (divStarClass Q y)) = η (z / star z) := η_artin z _ h_lift
    _ = η' (divStarClass Q y) := by rw [← hη', Function.surjInv_eq (divStarClass_surjective Q)]
    _ = χ g := by rw [hη', η_artin y g hy]

variable {O R R' : Type*} [CommSemiring O] [AddCommMonoid R] [Module O R] [AddCommMonoid R']
  [Module O R']

/-- A linear map `L` commutes with the evaluation of group-ring elements: applying it to the value
of `f` gives the value of `L ∘ f`. -/
lemma map_groupRingEval (L : R →ₗ[O] R') (f : Gal(Ω/E) → R)
    (a : MonoidAlgebra O (U1ClassGroup Q)) :
    L (groupRingEval f a) = groupRingEval (fun g : Gal(Ω/E) ↦ L (f g)) a :=
  Finsupp.apply_linearCombination O L _ a.coeff

/-- The value of `f` at an element `∑ i ∈ s, c i • [u i]` of the group ring of `Cl_Q` is the sum
of the `c i • f (galoisLift (u i))`. -/
lemma groupRingEval_sum_single {α : Type*} (s : Finset α) (f : Gal(Ω/E) → R)
    (u : α → U1ClassGroup Q) (c : α → O) :
    groupRingEval f (∑ i ∈ s, MonoidAlgebra.single (u i) (c i)) =
      ∑ i ∈ s, c i • f (galoisLift (u i)) := by simp [groupRingEval, map_sum]

end ClassGroup

section EulerFactor

variable {K : Type*} [Field K] (exps : List ℤ) (a : K) (q : ℕ)

/-- The product of Euler factors at `a` is symmetric in `a` and `a⁻¹`. -/
lemma eulerFactor_zpow_units (δ : ℤˣ) :
    eulerFactor exps (a ^ (δ : ℤ)) q = eulerFactor exps a q := by
  rcases Int.units_eq_one_or δ with rfl | rfl <;> simp [eulerFactor, mul_comm]

end EulerFactor

variable (ℓ : ℕ) [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

namespace StickelbergerSystem

variable {ℓ} {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (Y : StickelbergerSystem ℓ S₀ g₀)

/-- Let `Y` be a Stickelberger system, so `Θ_Q = Y.element Q` is an element of the group ring over
`ℤ̄_ℓ` of the group `Cl_Q` of norm-one idele classes. The value of the trivial character at `Θ_Q`
has norm at most one, as it is the image of an element of `ℤ̄_ℓ`. -/
lemma norm_groupRingEval_one_element_le_one (Q : Finset (FinPlace E)) :
    ‖groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element Q)‖ ≤ 1 := by
  have h_coe : ((groupRingEval (fun _ ↦ 1) (Y.element Q) : intQpBar ℓ) : PadicAlgCl ℓ) =
      groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element Q) :=
    map_groupRingEval (Algebra.linearMap (intQpBar ℓ) (PadicAlgCl ℓ)) (fun _ ↦ 1) (Y.element Q)
  rw [← h_coe]
  exact norm_coe_le_one _

end StickelbergerSystem

end Selmer

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.LValueSystems
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.AutChar.HasWeight end GRHReadable.New.AutChar.HasWeight
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Stickelberger systems of the L-values

The integral measure of a ramified pair is mapped to the group rings of the class groups `Cl_Q`. Its
Euler factors give the norm relation, and its values at twists give the ratios of `L`-values. In
this file `ϑ` is the character of the system, `τ` a tame character and `ξ` a twist.

* `New.Data.CriticalPair.stickelbergerChar`: the character `ϑ` of the system.
* `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq`: the system of a ramified pair and a
  sign.

Notions from other files:
* `New.Selmer.StickelbergerSystem`: elements `Θ_Q` of the group rings of the class groups `Cl_Q`
  with a norm relation. Its number `β` is `v(1(Θ_∅)) + ∑_e 2 v(ϑ(g) - 1)`, over the exponents `e`,
  where `g` is the Galois element of the system and `v` is `ellVal`, the `ℓ`-adic valuation
  truncated below at `0`.
* `badPlaces D ℓ`: for the data `D` (a number field `E` and primes `p₀`, `p₁`, `N`), the finite
  set of places of `E` dividing `ℓ p₀ p₁ N`. A modulus is auxiliary if its places have prime norm
  and it is disjoint from this set, from the conjugate of this set and from its own conjugate.
* `New.Data.CriticalPair.ratio`: the ratio |L(z, (ντ^δ)⁻¹)| / |L(z, ν⁻¹)| for a tame character τ and
  a sign δ. Both L-functions omit the Euler factors at the chosen places and their conjugates; the
  numerator also omits those at the places of the modulus of τ and their conjugates.
* `New.IsFromU1`: a Galois character `ψ` is a character for `Q` if `ψ(Art x) = η(x / x̄)` for an
  idele class character `η` of modulus `Q` that is trivial at the places over `ℓ`.
* `New.Data.CriticalPair.IsTwistMeasure`: values, one for each tame character, that are an integral
  measure, take Euler factors when a place is added and give powers of the ratio at twists.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

open _root_.GRHReadable.New _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.HeckeChar _root_.GRHReadable.New.Data _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.AutChar.HasWeight _root_.Unitary
open scoped _root_.NumberField

namespace New.Selmer

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

omit [PadicIso ℓ] in
/-- Let `p₀`, `p₁` and `N` be the three primes of the data `D` and `E` its number field. A place `v`
of `E` outside `badPlaces D ℓ`, the finite set of places dividing `ℓ p₀ p₁ N`, does not lie over
`ℓ`, and neither `v` nor its conjugate is chosen (the chosen places divide a fixed integer of norm
`p₀ p₁`). -/
lemma not_isChosen_of_notMem_badPlaces {v : FinPlace D.E} (hv : v ∉ badPlaces D ℓ) :
    (ℓ : 𝓞 D.E) ∉ v.asIdeal ∧ ¬D.IsChosen v ∧ ¬D.IsChosen (star v) := by
  have h_bad : v ∉ placesDividing D.E ℓ ∪ placesAboveM D :=
    fun h ↦ hv (placesDividing_union_subset_badPlaces D ℓ h)
  exact ⟨fun h ↦ h_bad (.inl h), fun h ↦ h_bad (.inr h.mem_placesAboveM),
    fun h ↦ h_bad (.inr (star_mem_placesAboveM.1 h.mem_placesAboveM))⟩

omit [PadicIso ℓ] in
/-- Let `p = (ν, z)` be a pair, so that the residue characters of `ν` are trivial outside the chosen
places, and `δ` a sign. The algebraic Hecke character of the base change of `ν ^ (-δ)` to the field
`E` of the data `D` is unramified at every place outside `badPlaces D ℓ`, the places dividing
`ℓ p₀ p₁ N`, where `p₀`, `p₁` and `N` are the three primes of `D`. -/
lemma charUnramifiedAt_zpow_neg_of_notMem_badPlaces (p : D.CriticalPair) (δ : ℤˣ) {v : FinPlace D.E}
    (hv : v ∉ badPlaces D ℓ) :
    CharUnramifiedAt ((p.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character v := by
  obtain ⟨-, hv_not_chosen, hv_star_not_chosen⟩ := not_isChosen_of_notMem_badPlaces hv
  exact (p.hasWeight.zpow _).charUnramifiedAt_toAlgebraic
    (by simp [p.tamePart_eq_one, hv_not_chosen])
    (by simp [p.tamePart_eq_one, hv_star_not_chosen]) 0 0

/-- Let `ℓ` be a prime, `p = (ν, z)` a pair and `δ` a sign, and let `ϑ = p.stickelbergerChar δ` be
the `ℓ`-adic Galois character attached to the base change of `ν ^ (-δ)` to the field `E` of the data
`D`. Then `ϑ` is trivial on the inertia groups at all places outside `badPlaces D ℓ`, the places
dividing `ℓ p₀ p₁ N`, where `p₀`, `p₁` and `N` are the three primes of `D`. -/
lemma stickelbergerChar_eq_one_of_mem_inertiaAbove (p : D.CriticalPair) (δ : ℤˣ) {g : AbsGal D}
    (hg : g ∈ inertiaAbove (badPlaces D ℓ : Set (FinPlace D.E))ᶜ) :
    p.stickelbergerChar (ℓ := ℓ) δ g = 1 := by
  obtain ⟨v, hv, A, hA, hg⟩ := hg
  -- The class of `g` is the local Artin symbol of a unit `x` at `v`.
  obtain ⟨x, hx_unit, hx⟩ := hA.exists_localArtin_eq (inv_mem hg) 0
  have hx_one : ((p.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character (locIdele v x) = 1 :=
    charUnramifiedAt_zpow_neg_of_notMem_badPlaces p δ hv x (by simpa using hx_unit)
  ext
  rw [CriticalPair.stickelbergerChar, avatar_localArtin _ hA
    (.inl (not_isChosen_of_notMem_badPlaces hv).1) hx,
    hx_one]
  simp

/-- Let `p = (ν, z)` be a ramified pair: the residue characters of `ν` are nontrivial exactly at the
chosen places, which divide a fixed integer of norm `p₀ p₁`. Let `w` be a chosen place not above
`ℓ`, let `δ` be a sign and let `ϑ = p.stickelbergerChar δ` be the `ℓ`-adic Galois character attached
to the base change of `ν ^ (-δ)`. At the tame generator of `w` (an inertia element) the value of
`ϑ` is not `1` and is a root of unity of order dividing `N w - 1`, with `N w` the norm of `w`. -/
lemma stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    p.stickelbergerChar (ℓ := ℓ) δ w.isPlaceOver_placeOver.tameGenerator ≠ 1 ∧
      p.stickelbergerChar (ℓ := ℓ) δ w.isPlaceOver_placeOver.tameGenerator ^ (w.q - 1) = 1 := by
  -- `x` is a local unit with Artin symbol the tame generator; its residue `γ` generates the units
  -- of the residue field.
  obtain ⟨x, hx_mem, hx_art, hx_gen, hx_unit⟩ :=
    w.isPlaceOver_placeOver.exists_isTameUnit
  set γ : (ResField w)ˣ := (LocInt w).unitGroupToResidueFieldUnits ⟨x, hx_mem⟩
  have h_base : p.character.baseChange.finPart (locIdele w x) = p.tamePart w γ :=
    p.hasWeight.baseChange_finPart_locIdele (fun h ↦ hw.not_star (h.substr hw))
      (p.tamePart_eq_one _ hw.not_star) hx_unit
  have h_value : (p.stickelbergerChar (ℓ := ℓ) δ w.isPlaceOver_placeOver.tameGenerator).1 =
      ιℓ (p.tamePart w γ) ^ (-δ).1 := by
    simp [CriticalPair.stickelbergerChar,
      avatar_localArtin _ w.isPlaceOver_placeOver (.inl hℓ) hx_art,
      toAlgebraic, h_base]
  have hγ_ne : p.tamePart w γ ≠ 1 := by simpa [MulChar.eq_iff hx_gen] using (hp w).2 hw
  have hγ_pow : p.tamePart w γ ^ (w.q - 1) = 1 := by
    simp [← map_pow, ← Units.val_pow_eq_pow_val, ← card_ResField, ← Nat.card_units]
  simp only [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, h_value, Units.val_one]
  -- As `δ` is a sign, both claims follow from those for `p.tamePart w γ`.
  fin_cases δ <;> simp [← map_pow, ιℓ.map_eq_one_iff, hγ_ne, hγ_pow]

/-- Let `p = (ν, z)` be a pair, `δ` a sign and `τ` a tame character: a character of `U(1)(𝔸)` of
weight `0` with residue characters trivial outside a finite set `τ.Q` of places, its modulus. Let
`ϑ = p.stickelbergerChar δ` and `ψ = τ.invAvatar` be the `ℓ`-adic Galois characters (avatars)
attached to the base changes of `ν ^ (-δ)` and `τ⁻¹` to `E`. Let `v` be a place not dividing
`ℓ p₀ p₁ N`, with `v` and its conjugate outside `τ.Q`, and let `φ` be an arithmetic Frobenius
element at a place `A` over `v`. Then `ϑ(φ) ψ(φ) = ι(y) ^ δ`, where `ι` is the fixed isomorphism of
`ℂ` with `ℚ̄_ℓ` and `y` is the value of the base change to `E` of `ν τ ^ δ` at the chosen
uniformiser at `v`. -/
lemma stickelbergerChar_mul_invAvatar_frob (p : D.CriticalPair) (δ : ℤˣ) (τ : D.TameChar)
    {v : FinPlace D.E}
    (hv : v ∉ badPlaces D ℓ) (hvQ : v ∉ τ.Q) (hv'Q : star v ∉ τ.Q) {A : ClosurePlace}
    (hA : IsPlaceOver A v) {φ : AbsGal D} (hφ : IsFrob A v.q φ) :
    (p.stickelbergerChar δ φ : PadicAlgCl ℓ) * τ.invAvatar φ =
      ιℓ ((p.character * τ.toAutChar ^ δ.1).baseChange.atUniformizer v) ^ δ.1 := by
  have hvℓ : (ℓ : 𝓞 D.E) ∉ v.asIdeal := (not_isChosen_of_notMem_badPlaces hv).1
  -- After this substitution `φ` is a geometric Frobenius element, where the avatar is known.
  obtain ⟨φ, rfl⟩ := inv_surjective φ
  have h_unr_τ : CharUnramifiedAt (τ.hasWeight.inv.toAlgebraic 0 0).character v :=
    τ.hasWeight.inv.charUnramifiedAt_toAlgebraic
      (by simp [τ.tamePart_eq_one, hvQ]) (by simp [τ.tamePart_eq_one, hv'Q]) 0 0
  have h_ν : (p.stickelbergerChar (ℓ := ℓ) δ φ⁻¹ : PadicAlgCl ℓ) =
      (ιℓ (heckeCoeff ((p.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character ∅ v))⁻¹ := by
    rw [CriticalPair.stickelbergerChar,
      ← avatar_frob _ hA hvℓ (charUnramifiedAt_zpow_neg_of_notMem_badPlaces p δ hv) hφ]
    simp
  have h_τ : τ.invAvatar (ℓ := ℓ) φ⁻¹ =
      (ιℓ (heckeCoeff (τ.hasWeight.inv.toAlgebraic 0 0).character ∅ v))⁻¹ := by
    simp [TameChar.invAvatar, avatar_frob _ hA hvℓ h_unr_τ hφ]
  rw [h_ν, h_τ]
  simp [HeckeChar.atUniformizer, heckeCoeff, toAlgebraic, mul_zpow, ← _root_.zpow_mul]

/-- For every point `x` of `U(1)(𝔸)` there is a finite idele `y` such that every tame character
takes at `x` the value of its base change at `y`. -/
lemma exists_finPart_baseChange_eq (x : unitary (𝔸 D.E)) :
    ∃ y : (𝔸f D.E)ˣ,
      ∀ τ : D.TameChar, τ.toAutChar.1 x = (τ.toAutChar.baseChange.finPart y).1 := by
  refine (exists_snd_div_divStar_finIdeleIncl_eq_one x).imp fun y hy τ ↦ ?_
  -- `τ` is trivial on `x / divStar y`, whose finite part is `1`, as its weight is `0`.
  have h_one : (τ.toAutChar.1 (x / divStar (finIdeleIncl y))).1 = 1 := by
    simpa using
      eq_of_mem_integralU1 τ.tamePart_eq_one τ.hasWeight.2 _ (mem_integralU1_of_snd_eq_one _ hy)
  change (τ.toAutChar.1 x).1 = (τ.toAutChar.1 (divStar (finIdeleIncl y))).1
  simpa [field] using h_one

/-- Let `F` be a function on tame characters `τ` that is an integral measure: on each modulus `I` it
is `τ ↦ ∑ j, α j τ(u j)` for finitely many points `u j` and coefficients `α j` that are integral
away from the norm of `I`. Write `Cl_I` for `U1ClassGroup I`, the finite ideles `x` of `E` with
`x x̄ = 1` modulo those in `Eˣ` and the units `≡ 1` at `I`, and `ι` for the isomorphism of `ℂ` with
`ℚ̄_ℓ`. There are elements `Θ_I` of the group rings of the `Cl_I` such that `Θ_∅` has the value
`ι F(1)` at the trivial character and the following holds. Let `I` be auxiliary: its places have
prime norm, and it is disjoint from the places dividing `ℓ p₀ p₁ N`, their conjugates and its own
conjugate. Let the residue characters of `τ` be trivial outside `I`, and let `ψ`, the `ℓ`-adic
Galois character of `τ⁻¹`, be a character for `I` (`IsFromU1`): `ψ(Art x) = η(x / x̄)` for an idele
class character `η` of modulus `I` trivial at the places over `ℓ`. Then `ψ(Θ_I) = ι F(τ ^ δ)`, where
`τ ^ δ` is regarded as a tame character of modulus `I` (`zpowOfAuxiliary`). -/
lemma exists_groupRingEval_eq_of_isIntegralMeasure {F : D.TameChar → ℂ}
    (hF : ∀ τ : D.TameChar, τ.IsIntegralMeasure F) (δ : ℤˣ) :
    ∃ Θ : ∀ I : Finset (FinPlace D.E), MonoidAlgebra (intQpBar ℓ) (U1ClassGroup I),
      groupRingEval (1 : AbsGal D →* PadicAlgCl ℓ) (Θ ∅) = ιℓ (F .one) ∧
      ∀ (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (badPlaces D ℓ) I) (τ : D.TameChar)
        (hτ : ∀ v : FinPlace D.E, v ∉ I → τ.tamePart v = 1),
        IsFromU1 (placesDividing D.E ℓ) I τ.invAvatar →
          groupRingEval τ.invAvatar (Θ I) = ιℓ (F (τ.zpowOfAuxiliary δ hI hτ)) := by
  classical
  -- At an auxiliary modulus `I`, the measure is given by points `u j` and coefficients `α j`.
  have h_meas (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (badPlaces D ℓ) I) :
      ∃ (J : Type) (_ : Fintype J) (u : J → unitary (𝔸 D.E)) (α : J → ℂ),
        (∀ j, α j ∈ Seesaw.integralAway (∏ v ∈ I, v.q)) ∧
        ∀ τ : D.TameChar, τ.Q = I → F τ = ∑ j, α j * τ.toAutChar.1 (u j) :=
    hF (tameCharOfAuxiliary I hI 1)
  choose J _ u α hα h_sum using h_meas
  -- The coefficients are integral at `ιℓ`, since the places of `I` have norm prime to `ℓ`.
  have hα_int (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (badPlaces D ℓ) I) (j : J I hI) :
      ‖ιℓ (α I hI j)‖ ≤ 1 := by
    simpa using hα I hI j ℓ (coprime_prod_q_of_isAuxiliary hI).1 (complexToCp ιℓ)
  choose y hy using exists_finPart_baseChange_eq (D := D)
  -- `Θ I` is the image of the combination of points under `u ↦ u ^ (-δ)`.
  let Θ (I : Finset (FinPlace D.E)) : MonoidAlgebra (intQpBar ℓ) (U1ClassGroup I) :=
    if hI : IsAuxiliary (badPlaces D ℓ) I then
      ∑ j, .single (divStarClass I (y (u I hI j) ^ (-δ.1))) ⟨ιℓ (α I hI j), hα_int I hI j⟩
    else 0
  have hΘ (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (badPlaces D ℓ) I)
      (ψ : AbsGal D →* PadicAlgCl ℓ) : groupRingEval ψ (Θ I) =
        ∑ j, ιℓ (α I hI j) * ψ (galoisLift (divStarClass I (y (u I hI j) ^ (-δ.1)))) := by
    simp only [Θ, dite_eq_left hI, groupRingEval_sum_single]
    rfl
  refine ⟨Θ, ?_, fun I hI τ hτ hψ ↦ ?_⟩
  · simp [hΘ ∅ (nofun : IsAuxiliary (badPlaces D ℓ) ∅), h_sum ∅ nofun,
      toAutChar_one_and_toTwist_one_and_Q_one]
  · have h_lift (z : (𝔸f D.E)ˣ) : τ.invAvatar (galoisLift (divStarClass I z)) =
        ιℓ (τ.toAutChar.baseChange.finPart z)⁻¹ :=
      (hψ.apply_galoisLift (Quotient.out_eq _).symm).trans
        (invAvatar_eq_of_artinMap_eq (Quotient.out_eq _).symm)
    have h_char (j : J I hI) :
        τ.invAvatar (galoisLift (divStarClass I (y (u I hI j) ^ (-δ.1)))) =
          ιℓ ((τ.zpowOfAuxiliary δ hI hτ).toAutChar.1 (u I hI j)).1 := by
      rw [h_lift, hy]
      simp
    rw [hΘ I hI, h_sum I hI _ rfl]
    simp only [map_sum, map_mul, h_char]

/-- Let `p = (ν, z)` be a ramified pair (the residue characters of `ν` are nontrivial exactly at the
chosen places), `δ` a sign, `w` a chosen place not above `ℓ` and `ϑ = p.stickelbergerChar δ`, the
`ℓ`-adic Galois character attached to the base change of `ν ^ (-δ)`. At the tame generator `g₀` of
`w` the valuation `ellVal` of `ϑ(g₀) - 1` is at most that of `N w - 1`, with `N w` the norm of
`w`. -/
lemma ellVal_stickelbergerChar_tameGenerator_sub_one_le {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    ellVal (p.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 : PadicAlgCl ℓ) ≤
      ellVal (w.q - 1 : PadicAlgCl ℓ) := by
  obtain ⟨hϑ_ne, hϑ_pow⟩ := stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one hw hℓ hp δ
  -- Distinct roots of unity of order dividing `n` are at distance at least `‖n‖`.
  rw [← Nat.cast_pred w.one_lt_q.pos]
  exact ellVal_le_ellVal (norm_natCast_le_norm_sub_of_pow_eq_one (congrArg Units.val hϑ_pow)
    (one_pow _) (Units.val_eq_one.not.2 hϑ_ne))

open scoped _root_.Classical in
/-- Let `p = (ν, z)` be a pair, and let `F` be a twist measure of `p` with Euler exponents `K`: a
function on tame characters which, when a place `v` is added to the modulus of `τ`, is multiplied by
the factors `1 - y ^ (±1) (N v) ^ (-e)`, `e ∈ K`, with `y` the value of `ν τ` at `v`. Let `δ` be a
sign, `v` a place outside the modulus `Q` of `τ` such that `Q` and `insert v Q` are auxiliary, and
`φ` an arithmetic Frobenius element at a place over `v`. Then, in passing from modulus `Q` to
`insert v Q`, the value `ι F(τ ^ δ)` is multiplied by the product of `1 - a ^ (±1) (N v) ^ (-e)`
over `e ∈ K` and both signs. Here `a = ϑ(φ) ψ(φ)`, where `ϑ = p.stickelbergerChar δ` and
`ψ = τ.invAvatar` are the `ℓ`-adic Galois characters attached to `ν ^ (-δ)` and `τ⁻¹`. -/
lemma apply_insert_eq_mul_eulerFactor {p : D.CriticalPair} {K : Finset ℕ} {m : ℕ}
    {F : D.TameChar → ℂ} (hF : p.IsTwistMeasure K m F) (δ : ℤˣ) (τ : D.TameChar) {v : FinPlace D.E}
    (hv : v ∉ τ.Q) (hQ : IsAuxiliary (badPlaces D ℓ) τ.Q)
    (hQ_insert : IsAuxiliary (badPlaces D ℓ) (insert v τ.Q))
    (hτ : ∀ u : FinPlace D.E, u ∉ insert v τ.Q → τ.tamePart u = 1)
    {A : ClosurePlace} (hA : IsPlaceOver A v) {φ : AbsGal D} (hφ : IsFrob A v.q φ) :
    ιℓ (F (τ.zpowOfAuxiliary δ hQ_insert hτ)) =
      ιℓ (F (τ.zpowOfAuxiliary δ hQ τ.tamePart_eq_one)) *
        eulerFactor (K.toList.map Nat.cast)
          ((p.stickelbergerChar δ φ : PadicAlgCl ℓ) * τ.invAvatar φ) v.q := by
  obtain ⟨hv_bad, -, hv_star, -⟩ := hQ_insert v (mem_insert_self v τ.Q)
  have h_insert : F (τ.zpowOfAuxiliary δ hQ_insert hτ) =
      F (τ.zpowOfAuxiliary δ hQ τ.tamePart_eq_one) * ∏ l ∈ K, ∏ ε : ℤˣ,
        (1 - (p.character * τ.toAutChar ^ δ.1).baseChange.atUniformizer v ^ ε.val / v.q ^ l) :=
    hF.apply_insert _ _ v hv rfl rfl rfl
  rw [h_insert, map_mul, stickelbergerChar_mul_invAvatar_frob p δ τ hv_bad hv
    (notMem_mono (subset_insert v τ.Q) hv_star) hA hφ, eulerFactor_zpow_units]
  simp [eulerFactor, div_eq_mul_inv]

/-- Let `p = (ν, z)` be a pair and `F` a twist measure of `p` with parameter `m`: at a twist `ξ` of
modulus `Q` it has the value `F(1) (N Q) ^ m r(ξ) ^ (m + 1)`, where
`r(ξ) = |L(z, (ν ξ)⁻¹)| / |L(z, ν⁻¹)|` is the ratio of `L`-values without Euler factors at the
chosen places and, above, at `Q`. A twist is a tame character whose residue characters are
nontrivial at every place of the modulus. If `Q` is auxiliary, then `N Q` is an `ℓ`-adic unit, and
the norm of `ι F(ξ ^ δ)` is that of `ι F(1)` times the `(m + 1)`-th power of that of `p.ratio ξ δ`,
the ratio `r(ξ ^ δ)`. -/
lemma norm_apply_twist {p : D.CriticalPair} {K : Finset ℕ} {m : ℕ} {F : D.TameChar → ℂ}
    (hF : p.IsTwistMeasure K m F) (δ : ℤˣ) (ξ : D.Twist)
    (hξ : IsAuxiliary (badPlaces D ℓ) ξ.Q) :
    ‖ιℓ (F (ξ.toTameChar.zpowOfAuxiliary δ hξ ξ.tamePart_eq_one))‖ =
      ‖ιℓ (F .one)‖ * ‖ιℓ (p.ratio ξ δ)‖ ^ (m + 1) := by
  -- `ξ ^ δ` is again a twist.
  have h_ne : ∀ u ∈ ξ.Q, (ξ.toTameChar.zpowOfAuxiliary δ hξ ξ.tamePart_eq_one).tamePart u ≠ 1 := by
    fin_cases δ <;> simpa using ξ.tamePart_ne_one
  rw [hF.apply_twist ⟨_, h_ne⟩]
  -- The norm of the modulus is an `ℓ`-adic unit. `-Nat.cast_prod` and `-map_div₀` keep it and the
  -- ratio in one piece.
  simp [(coprime_prod_q_of_isAuxiliary hξ).1.norm_natCast_eq_one, CriticalPair.ratio,
    -Nat.cast_prod,
    -map_div₀]

/-- Let `D` be the data, `ℓ` a prime with an isomorphism `ιℓ` of `ℂ` with `ℚ̄_ℓ` (`PadicIso ℓ`), `δ`
a sign, and `p = (ν, z)` a ramified pair: the residue characters of the character `ν` of `U(1)(𝔸)`
are nontrivial exactly at the chosen places, which divide a fixed integer of norm `p₀ p₁`. Let `w`
be a chosen place not above `ℓ` and `g₀` its tame generator, an inertia element.

Then there is a Stickelberger system for `badPlaces D ℓ` and `g₀`: a Galois character `ϑ`, exponents
`e`, and for every finite set `Q` of places an element `Θ_Q` of the group ring of the class group
`Cl_Q` of `U(1)` of modulus `Q`, such that adding a place to `Q` multiplies the values by Euler
factors in `ϑ` and the `e`. Its number `β = v(1(Θ_∅)) + ∑_e 2 v(ϑ(g₀) - 1)`, with `v = ellVal` the
`ℓ`-adic valuation truncated below at `0`, is at most `v(1(Θ_∅)) + 4 v(N w - 1)`.

Let `ξ` be a twist (a weight `0` character of `U(1)(𝔸)` with residue characters nontrivial exactly
at a finite set `Q`, its modulus). Suppose that `Q` is auxiliary and that `ψ`, the `ℓ`-adic Galois
character of `ξ⁻¹`, is a character for `Q`. Let `r = p.ratio ξ δ`, the ratio
`|L(z, (ν ξ^δ)⁻¹)| / |L(z, ν⁻¹)|` without Euler factors at chosen places and, above, at `Q`. Then
`‖ψ(Θ_Q)‖ = ‖1(Θ_∅)‖ ‖ιℓ(r)‖ ^ i`, where `i = 2` if `z = 1` and `i = 1` otherwise. -/
theorem exists_stickelbergerSystem_β_le_and_norm_eq {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    ∃ Y : StickelbergerSystem ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator,
      Y.β ≤ ellVal (groupRingEval (1 : AbsGal D →* PadicAlgCl ℓ) (Y.element ∅)) +
        4 * ellVal (w.q - 1 : PadicAlgCl ℓ) ∧
      ∀ ξ : D.Twist, IsAuxiliary (badPlaces D ℓ) ξ.Q →
        IsFromU1 (placesDividing D.E ℓ) ξ.Q ξ.invAvatar →
        ‖groupRingEval ξ.invAvatar (Y.element ξ.Q)‖ =
          ‖groupRingEval (1 : AbsGal D →* PadicAlgCl ℓ) (Y.element ∅)‖ *
            ‖ιℓ (p.ratio ξ δ)‖ ^ (if p.z = 1 then 2 else 1) := by
  classical
  -- The elements come from an integral measure `F`, the norm relation from its Euler factors and
  -- the norms at twists from its values there.
  set K : Finset ℕ := if p.z = 1 then {0, 1} else {p.z} with hK
  obtain ⟨F, -, hF : p.IsTwistMeasure K (if p.z = 1 then 1 else 0) F⟩ :=
    CriticalPair.exists_isTwistMeasure hp
  obtain ⟨Θ, hΘ_one, hΘ⟩ := exists_groupRingEval_eq_of_isIntegralMeasure (ℓ := ℓ)
    hF.isIntegralMeasure δ
  refine ⟨{
    twistChar := p.stickelbergerChar δ
    continuous_twistChar := continuous_avatar _
    unramified := fun _ ↦ stickelbergerChar_eq_one_of_mem_inertiaAbove p δ
    twistChar_apply_ne_one := (stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one hw hℓ hp δ).1
    exponents := K.toList.map Nat.cast
    element := Θ
    one_element_empty_ne_zero := by simpa [hΘ_one] using hF.apply_one_ne_zero
    element_insert := fun Q v hv hQ_insert ψ hψ A hA φ hφ ↦ ?_ }, ?_, fun ξ hξ hψ ↦ ?_⟩
  · -- The norm relation.
    have hQ : IsAuxiliary (badPlaces D ℓ) Q := hQ_insert.mono (subset_insert v Q)
    obtain ⟨τ, rfl, rfl⟩ := exists_tameChar_invAvatar_eq hQ hψ
    have hτ : ∀ u ∉ insert v τ.Q, τ.tamePart u = 1 := by simp +contextual [τ.tamePart_eq_one]
    rw [hΘ _ hQ_insert τ hτ (hψ.mono (coe_subset.2 (subset_insert v τ.Q))),
      hΘ _ hQ τ τ.tamePart_eq_one hψ]
    exact apply_insert_eq_mul_eulerFactor hF δ τ hv hQ hQ_insert hτ hA hφ
  · -- The bound for `β`: there are at most two exponents.
    have h_card : #K ≤ 2 := by
      rw [hK]
      split_ifs
      · exact card_le_two
      · simp
    refine add_le_add le_rfl ?_
    calc ((K.toList.map (Nat.cast : ℕ → ℤ)).length : ENNReal) *
          (2 * ellVal (p.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 :
            PadicAlgCl ℓ))
        ≤ 2 * (2 * ellVal (w.q - 1 : PadicAlgCl ℓ)) := by
          gcongr
          · simpa using h_card
          · exact ellVal_stickelbergerChar_tameGenerator_sub_one_le hw hℓ hp δ
      _ = 4 * ellVal (w.q - 1 : PadicAlgCl ℓ) := by ring
  · -- The norms at twists.
    have h_exp : (if p.z = 1 then 1 else 0) + 1 = if p.z = 1 then 2 else 1 := by
      split_ifs <;> rfl
    simp only [hΘ_one, hΘ ξ.Q hξ ξ ξ.tamePart_eq_one hψ, norm_apply_twist hF δ ξ hξ, h_exp]

omit [PadicIso ℓ] in
/-- Let `‖x‖ = ‖x₀‖ ‖r‖ ^ i` with `x₀ ≠ 0` integral and `i ≥ 1`. If `v(x) ≤ v(x₀) + c`, then
`v(r) ≤ c`, where `v` is the valuation `ellVal`. -/
lemma ellVal_le_of_norm_eq_mul_pow {x x₀ r : PadicAlgCl ℓ} {i : ℕ} {c : ENNReal} (hi : i ≠ 0)
    (hx₀ : x₀ ≠ 0) (hx₀_int : ‖x₀‖ ≤ 1) (hx : ‖x‖ = ‖x₀‖ * ‖r‖ ^ i)
    (h_le : ellVal x ≤ ellVal x₀ + c) : ellVal r ≤ c := by
  obtain hr | hr := le_total ‖r‖ 1
  · have h_eq : ellVal x = ellVal x₀ + i * ellVal r := by
      rw [ellVal_congr_norm (y := x₀ * r ^ i) (by simp [hx]), ← ellVal_pow]
      simpa using ellVal_val_mul (⟨x₀, hx₀_int⟩ : intQpBar ℓ) ((⟨r, hr⟩ : intQpBar ℓ) ^ i)
    rw [h_eq, ENNReal.add_le_add_iff_left (ellVal_eq_top_iff.not.2 hx₀)] at h_le
    calc ellVal r ≤ i * ellVal r :=
          le_mul_of_one_le_left zero_le (mod_cast Nat.one_le_iff_ne_zero.2 hi)
      _ ≤ c := h_le
  · -- `ellVal` is truncated at `0`, so it vanishes on elements of norm at least `1`.
    calc ellVal r ≤ ellVal (1 : PadicAlgCl ℓ) := ellVal_le_ellVal (norm_one.trans_le hr)
      _ ≤ c := by simp [ellVal]

/-- Let `D` be the data, `ℓ` a prime with an isomorphism `ιℓ` of `ℂ` with `ℚ̄_ℓ` (`PadicIso ℓ`), and
`v = ellVal` the `ℓ`-adic valuation truncated below at `0`. Let `δ` be a sign, `p = (ν, z)` a
ramified pair (residue characters of `ν` nontrivial exactly at the chosen places) and `w` a chosen
place not above `ℓ`.

There is a Stickelberger system, with number `β = v(1(Θ_∅)) + ∑_e 2 v(ϑ(g₀) - 1)` (`e` over the
Euler exponents, `g₀` the tame generator of `w`), with the following property. Let `ξ` be a twist
(residue characters nontrivial exactly at its modulus `Q`) such that `Q` is auxiliary and the Galois
character `ψ` of `ξ⁻¹` is a character for `Q`. If `v(ψ(Θ_Q)) ≤ β + c`, then
`v(ιℓ(r)) ≤ 4 v(w.q - 1) + c`, where `w.q` is the norm of `w`, for the ratio
`r = |L(z, (ν ξ^δ)⁻¹)| / |L(z, ν⁻¹)|` of `L`-values without Euler factors at chosen places and,
above, at `Q` (`p.ratio ξ δ`). -/
lemma exists_stickelbergerSystem_ellVal_ratio_le_oai {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    ∃ Y : StickelbergerSystem ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator,
      ∀ ξ : D.Twist, IsAuxiliary (badPlaces D ℓ) ξ.Q →
        IsFromU1 (placesDividing D.E ℓ) ξ.Q ξ.invAvatar → ∀ c : ENNReal,
        ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + c →
        ellVal (ιℓ (p.ratio ξ δ)) ≤ 4 * ellVal (w.q - 1 : PadicAlgCl ℓ) + c := by
  obtain ⟨Y, hβ, hY⟩ := exists_stickelbergerSystem_β_le_and_norm_eq hw hℓ hp δ
  refine ⟨Y, fun ξ hξ hψ c h_le ↦ ellVal_le_of_norm_eq_mul_pow (by split_ifs <;> simp)
    Y.one_element_empty_ne_zero (Y.norm_groupRingEval_one_element_le_one ∅) (hY ξ hξ hψ) ?_⟩
  exact h_le.trans (by grw [hβ, add_assoc])

end New.Selmer
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le_oai := @GRHReadable.New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le_oai
