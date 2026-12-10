-- Prove2me | solution 1 for GRHReadable.New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:36.397903+00:00
-- url     : https://prove2.me/submissions/f27319c3-5628-4c66-b2db-1fa3034a09b1

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158
import Definitions.hex_4a.hex_f4.Def_GRHReadableT159
import Definitions.hex_df.hex_80.Def_GRHReadableT167
import Theorems.hex_69.hex_f7.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_SidePairing_isScaledCupCoboundary_of_killsCokernel
import Theorems.hex_79.hex_b0.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_exists_z_pow_mem_liftIdeal
import Theorems.hex_ce.hex_47.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_mem_liftIdeal_of_mul_eq_mul_smul_sub
import Theorems.hex_ef.hex_00.Thm_GRHReadable_New_Lift_TameChart_aeval_tameMultiplier_pow_mul_mem_liftIdeal

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUOfNatMatrix _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsInt _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeGfMemSubgroupOfIsLevel _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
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

include hπ

variable [TopologicalSpace Γ] [G : IsLocalGalois Γ k A]

/-! ### Transitivity of inertia on roots of a uniformiser -/

/-- Let `f` be a homomorphism on inertia with open kernel of index dividing `n ^ M`, with
`f g ^ n = 1` for all `g`; let `n` be a unit of `A` and `y₁ ^ (n ^ M * n) = π` for the
uniformiser `π` (the section hypothesis `hπ`). Then every element of inertia that fixes `y₁` lies
in the kernel of `f`. -/
private lemma IsLocalGalois.stabilizer_le_ker_of_pow_eq {P : Type*} [Monoid P] {n : ℕ}
    (hn : A.valuation n = 1) (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen)
    (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) {M : ℕ} (card_dvd : f.ker.index ∣ n ^ M) {y₁ : Ω}
    (hy : y₁ ^ (n ^ M * n) = algebraMap k Ω π) :
    stabilizer (inertiaGroup Γ A) y₁ ≤ f.ker := by
  have h_fact : Fact f.ker.IsOpen := ⟨hf⟩
  obtain ⟨y₁_ne, ⟨N_ne⟩⟩ :=
    ne_zero_of_tame_root (A := A) (n := n ^ M * n) (by aesop) hy
  have hn_ne : NeZero n := ⟨right_ne_zero_of_mul N_ne⟩
  -- By Galois theory it is enough that an `r` fixing `y₁` fixes the fixed field of `f.ker`.
  intro r hr
  refine (fixingSubgroup_fixedFieldOf f.ker).le fun ⟨x, hx⟩ ↦ ?_
  apply eq_of_sub_eq_zero
  by_contra h_ne
  -- Otherwise `r x - x`, which `f.ker` fixes, has an orbit of size dividing `n ^ M * n`. As
  -- `y₁ ^ (n ^ M * n) = π`, it has the valuation of a power of `y₁`.
  have ker_le : f.ker ≤ stabilizer (inertiaGroup Γ A) (r • x - x) :=
    fun g hg ↦ mem_stabilizer_iff.2 (sub_mem (smul_mem_fixedPoints_of_normal r hx) hx ⟨g, hg⟩)
  obtain ⟨m, hm⟩ : (stabilizer (inertiaGroup Γ A) (r • x - x)).index ∣ n ^ M * n :=
    (index_dvd_of_le ker_le).trans (card_dvd.mul_right n)
  obtain ⟨d, hd⟩ := G.exists_valuation_pow_inertia_index hπ h_ne
  let w : Ω := (r • x - x) / y₁ ^ (m * d)
  have w_unit : A.valuation w = 1 := by
    simp_all [w, valuationVia, ← hy, zpow_mul, ← zpow_natCast, zpow_comm, zpow_left_inj₀,
      zpow_ne_zero]
  -- Each `r ^ i • w / w` is `1` modulo the maximal ideal, but their sum over `i < n`
  -- telescopes to a multiple of `r ^ n • x - x = 0`. So `n` would not be a unit.
  have pow_fix : r ^ n • x = x := hx ⟨r ^ n, by simp [hP]⟩
  have sum_eq : ∑ i ∈ range n, ((r ^ i).1 • w / w - 1) = -n := by
    -- `↓` rewrites the subgroup action before simp splits the sum
    simp [w, smul_div₀', ← sum_div, smul_sub, smul_smul, smul_eq_self_of_mem_zpowers _ hr,
      ← pow_succ, ↓← Subgroup.smul_def, sum_range_sub (r ^ · • x), pow_fix]
  have h_sum_lt : A.valuation (∑ i ∈ range n, ((r ^ i).1 • w / w - 1)) < 1 :=
    A.valuation.map_sum_lt' one_pos fun i _ ↦ valuation_smul_div_sub_one_lt_one (r ^ i).2 w_unit
  simp only [sum_eq, Valuation.map_neg, hn, lt_self_iff_false] at h_sum_lt

/-! ### The tame theorem -/

omit hπ in
/-- If `f` is trivial on the stabiliser of `y` in inertia (where `y ^ n = π`), then `f g = f s ^ i`
whenever `g` moves `y` by the `i`-th power of the ratio by which `s` moves it. -/
private lemma map_eq_pow_of_smul_div_eq (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π)
    {P : Type*} [Monoid P] {f : inertiaGroup Γ A →* P}
    (h_stab : stabilizer (inertiaGroup Γ A) y ≤ f.ker) (s g : inertiaGroup Γ A) (i : ℕ)
    (h_eq : (g : Γ) • y / y = ((s : Γ) • y / y) ^ i) : f g = f s ^ i := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  refine (f.eq_iff.mpr (h_stab ?_)).trans (map_pow f s i)
  simp_all [mul_smul, ← inertia_pow_smul_div s.property hn hy, Subgroup.smul_def]

omit hπ in
/-- First part of the tame theorem. Let `k` be a local field (`New.IsLocalGalois Γ k A`), `π` a
uniformiser of `k`, `n` a unit of `A` and `y ^ n = π`. A homomorphism `f` on inertia with open
kernel and `f g ^ n = 1` for all `g` is trivial on the stabiliser of `y` in inertia, so `f g`
depends only on `g y / y`. -/
lemma IsLocalGalois.stabilizer_le_ker_of_pow_eq_one (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) :
    stabilizer (inertiaGroup Γ A) y ≤ f.ker := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  -- The image of `f` has order dividing some `n ^ M`; pass to a root `y₁` with `y₁ ^ n ^ M = y`.
  obtain ⟨M, card_dvd⟩ : ∃ M : ℕ, f.ker.index ∣ n ^ M := by
    have h_finite := quotient_finite_of_isOpen _ hf
    -- Every element of the finite quotient by `f.ker` has order dividing `n`.
    exact IsPGroup.exists_card_dvd_pow fun g ↦ ⟨1, g.ind' (by simp [← mk_pow, hP])⟩
  obtain ⟨y₁, rfl⟩ := exists_pow_nat_eq y (n ^ M)
  rw [← pow_mul] at hy
  have hN : A.valuation ↑(n ^ M * n) = 1 := by aesop
  obtain ⟨y₁_ne, ⟨N_ne⟩⟩ := ne_zero_of_tame_root hN hy
  -- An `r` that fixes `y₁` fixes every `x` in the fixed field of `f.ker`, so by Galois theory it
  -- lies in `f.ker`.
  have deep : stabilizer (inertiaGroup Γ A) y₁ ≤ f.ker :=
    IsLocalGalois.stabilizer_le_ker_of_pow_eq hπ hn f hf hP card_dvd hy
  -- Now let `r` fix `y`; write `r y₁ / y₁ = ξ ^ n` and take `t` in inertia with `t y₁ = ξ y₁`.
  intro r hr
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Ω, ξ ^ n = r • y₁ / y₁ := exists_pow_nat_eq _ n
  have h_pow_eq : (ξ * y₁) ^ (n ^ M * n) = y₁ ^ (n ^ M * n) := by
    simp_all [mul_pow, pow_mul' ξ, div_pow]
  obtain ⟨t, t_ine, ht⟩ := G.exists_inertia_smul_eq_of_pow_eq hπ N_ne.pos hy h_pow_eq
  -- Then `r` and `t ^ n` move `y₁` alike, so `f r = f t ^ n = 1`.
  have same : f r = f (⟨t, t_ine⟩ ^ n) := by
    refine f.eq_iff.mpr (deep ?_)
    -- `t ^ n` multiplies `y₁` by `(t y₁ / y₁) ^ n = ξ ^ n = r y₁ / y₁`, as `r` does.
    have h_ratio : (t ^ n) • y₁ / y₁ = r • y₁ / y₁ := by
      rw [inertia_pow_smul_div t_ine hN hy n, ht, mul_div_cancel_right₀ ξ y₁_ne, hξ]
    simpa [mul_smul, inv_smul_eq_iff] using ((div_left_inj' y₁_ne).mp h_ratio).symm
  rw [MonoidHom.mem_ker, same, map_pow, hP]

omit hπ in
/-- Second part of the tame theorem. Assume `IsLocalGalois Γ k A`: `Γ` is the Galois group of an
algebraically closed field `Ω` of characteristic 0 over `k`, it stabilises the valuation subring
`A`, and `A ∩ k` is a discrete valuation ring with finite residue field. Let `π` be a uniformiser of
`k` for `A`, `n` a natural number that is a unit of `A`, `y ^ n = π`, and `f` a monoid homomorphism
on the inertia group of `A` with open kernel and `f g ^ n = 1` for all `g`. If `s` is in inertia and
`s • y / y` is a primitive `n`-th root of unity, then every value `f g` is a power `f s ^ i`. -/
lemma IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1)
    (s : inertiaGroup Γ A) (hs_prim : IsPrimitiveRoot (s • y / y) n) (g : inertiaGroup Γ A) :
    ∃ i : ℕ, f g = f s ^ i := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  -- `g y / y` is an `n`-th root of unity, hence a power of the primitive one `s y / y`.
  have h_root : ((g : Γ) • y / y) ^ n = 1 := by simp [div_pow, ← smul_pow', hy]
  obtain ⟨i, -, h_pow⟩ := hs_prim.eq_pow_of_pow_eq_one h_root
  exact ⟨i, map_eq_pow_of_smul_div_eq hn hy (stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP) s g i
    h_pow.symm⟩

omit hπ in
/-- Third part of the tame theorem. Assume `IsLocalGalois Γ k A`: `Γ` is the Galois group of an
algebraically closed field `Ω` of characteristic 0 over `k`, it stabilises the valuation subring
`A`, and `A ∩ k` is a discrete valuation ring with finite residue field. Let `π` be a uniformiser of
`k` for `A`, `n` a natural number that is a unit of `A`, `y ^ n = π`, and `f` a monoid homomorphism
on the inertia group of `A` with open kernel and `f g ^ n = 1` for all `g`. If `s` is in inertia and
`φ` is a `q`-Frobenius (it stabilises `A` and `φ • x ≡ x ^ q` modulo the maximal ideal for all
`x ∈ A`), then `φ s φ⁻¹` is in inertia and `f (φ s φ⁻¹) = f s ^ q`. -/
lemma IsLocalGalois.map_conj_eq_pow_of_isFrob (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1)
    (s : inertiaGroup Γ A) {q : ℕ} {φ : Γ} (hφ : IsFrob A q φ) :
    f ⟨φ * s * φ⁻¹, hφ.conj_mem_inertiaGroup s⟩ = f s ^ q := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  refine map_eq_pow_of_smul_div_eq hn hy (stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP) s _ q ?_
  have h_root : ((s : Γ) • y / y) ^ n = 1 := by simp [div_pow, ← smul_pow', hy]
  -- `φ s φ⁻¹ y / y = φ (s y / y)`, and `φ` raises `n`-th roots of unity to the power `q`.
  simp [smul_root_eq_ratio_mul (b := _ • y) s.property hn hy, ← smul_pow', *, mul_smul,
    ← cyclotomicCharMod_eq_iff.mp (hφ.cyclotomicCharMod_eq hn)]

include hn hy in
/-- The tame theorem. Let `k` be a local field (the section instance `IsLocalGalois Γ k A`), `n` be
a unit of `A`, `y ^ n = π` a uniformiser of `k`, and `f` a homomorphism on inertia with open kernel
and `f g ^ n = 1` for all `g`. Then (a) `f` is trivial on the stabiliser of `y`, so `f g` depends
only on `g y / y`; and for `s` in inertia, (b) if `s y / y` is a primitive `n`-th root of unity,
every `f g` is a power of `f s`; (c) if `φ` is a `q`-Frobenius, `φ s φ⁻¹` is in inertia and
`f (φ s φ⁻¹) = f s ^ q`. The three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
`New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
`New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.

Here `hπ`, `hn` and `hy` are the section hypotheses. The theorem treats one `n` at a time and does
not construct the map onto the inverse limit of roots of unity.

This is a finite-level form of the structure of tame inertia (Serre, Local Fields, IV §2), stated
for homomorphisms with open kernel that are killed by `n`. -/
lemma IsLocalGalois.tame_inertia {P : Type*} [Monoid P] (f : inertiaGroup Γ A →* P)
    (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) :
    -- (a)
    stabilizer (inertiaGroup Γ A) y ≤ f.ker ∧
    ∀ s : inertiaGroup Γ A,
      -- (b)
      (IsPrimitiveRoot (s • y / y) n → ∀ g : inertiaGroup Γ A, ∃ i : ℕ, f g = f s ^ i) ∧
      -- (c)
      ∀ (q : ℕ) (φ : Γ), IsFrob A q φ → ∃ h_mem :
      φ * s * φ⁻¹ ∈ inertiaGroup Γ A, f ⟨φ * s * φ⁻¹, h_mem⟩ = f s ^ q :=
  ⟨stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP, fun s ↦
    ⟨exists_map_eq_pow_of_isPrimitiveRoot hπ hn hy f hf hP s, fun _ _ hφ ↦
      ⟨hφ.conj_mem_inertiaGroup s, map_conj_eq_pow_of_isFrob hπ hn hy f hf hP s hφ⟩⟩⟩

end New

namespace New.Selmer

/-!
## Roots of unity of order prime to ℓ over ℚ_ℓ

`G_ℓ` (`New.Gp ℓ`) is the absolute Galois group of `ℚ_ℓ`, and `New.intQpBar ℓ` is the valuation ring
of the algebraic closure of `ℚ_ℓ`; `intQpBar ℓ x` is the valuation of `x` for this ring.
-/

section FrobeniusOnRoots

variable {ℓ : ℕ} [Fact ℓ.Prime] {φ : Gp ℓ} {q M : ℕ} {z : PadicAlgCl ℓ}

/-- Every element `g` of `G_ℓ` raises an `M`-th root of unity `z`, with `M` prime to `ℓ`, to some
power `ℓ ^ n`. -/
lemma exists_apply_eq_pow (hM : ¬ℓ ∣ M) (hz : z ^ M = 1) (g : Gp ℓ) :
    ∃ n : ℕ, g z = z ^ ℓ ^ n := by
  -- The condition on `g` is closed, so it is enough to check it on the products `φ ^ n * i` with
  -- `φ` a Frobenius and `i` in inertia, which are dense; these are Frobenii for `ℓ ^ n`.
  obtain ⟨⟨φ, hφ⟩, h_dense, -⟩ := (isLocalGalois_padic (p := ℓ)).frobenius_spec
  refine (h_dense hφ).induction_on g
    (isClosed_setOf_smul z fun w : PadicAlgCl ℓ ↦ ∃ n : ℕ, w = z ^ ℓ ^ n) ?_
  rintro ⟨n, i, hi⟩
  have h_frob : IsFrob (intQpBar ℓ) (ℓ ^ n) (φ ^ n * i) := by
    simpa [residueCard_padic] using (hφ.pow n).mul_iff.mpr hi
  exact ⟨n, apply_eq_pow_of_isFrob h_frob hM hz⟩

end FrobeniusOnRoots

/-!
## The p-adic cyclotomic character on inertia

`[ThePrime p]` fixes `p` as a prime; `New.cyclotomicGp` is the `p`-adic cyclotomic character of
`Gal(ℚ̄_p/ℚ_p)` and `New.inertiaGroup _ (New.intQpBar p)` its inertia group.
-/

end New.Selmer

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

namespace New.Selmer

open _root_.NeZero _root_.ZMod

variable {p : ℕ} [ThePrime p] {f : ℕ} [NeZero f] {g : Gp p}

omit [NeZero f] in
/-- Every element of the inertia group of `ℚ̄_p` over `ℚ_p` fixes the `f`-th roots of unity in
`ℚ̄_p`, for `f` prime to `p`. -/
lemma apply_eq_self_of_mem_inertiaGroup (hf_coprime : ¬p ∣ f)
    (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) (ζ : PadicAlgCl p) (hζ : ζ ^ f = 1) : g ζ = ζ := by
  -- An element of inertia is a Frobenius for `1`.
  simpa using apply_eq_pow_of_isFrob (q := 1) hg hf_coprime hζ

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Regularity
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.Bmax end GRHReadable.New.Period.Bmax
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Regularity of B_max, closure of admissibility, and crystalline descent from inertia

This file proves the regularity of the period ring `B = New.Period.Bmax` and shows that
representations admissible along a filter have bases of fixed elements. It proves closure
properties of crystalline and potentially crystalline representations under subobjects, quotients
of tensor products and twisted duals. It also shows that a potentially crystalline representation
is crystalline when the linear Frobenius operators are trivial on inertia.

## Main definitions and results

* `New.Period.fontaine_regularity`, `New.Period.IsAdmissible.exists_basis`: regularity of `B`; bases
  of fixed elements.
* `New.Period.IsAdmissible.of_jointly_injective`, `New.Period.IsKilledBy.of_jointly_injective`:
  subobjects of finite sums.
* `New.Period.linearFrob_apply`, `New.Period.linearFrob_mul`,
  `New.Period.linearFrob_twist_cyclotomicGp`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`: the operators are
  multiplicative and change by a power of `p` under Tate twists. They are trivial on inertia near
  `1` if `T` is finite free.
* `New.Period.IsAdmissible.of_bilinear`, `New.Period.linearFrob_baseChangePairing`: quotients of
  tensor products.
* `New.Period.IsAdmissible.of_pairing`: twisted duals.
* `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: descent from inertia.

Notions from other files:
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along j: Γ → G_p of the filter of
  neighbourhoods of the identity.
* `New.Period.IsWeilPair`: (s, m) is a Weil pair if s acts on the residue field of the integers of
  Q̄_p as x ↦ x^(1/p^m); m = 0 means that s is in inertia.

## Relation to the literature

Known result: Potentially crystalline representations, Hodge–Tate weights and Weil–Deligne
Frobenius. Here the representations are abstract modules over any p-adic coefficient ring, with
Colmez's B_max as period ring and "crystalline" defined by the invariants spanning. Polynomials
killing one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

See also `Lib.PadicHodge.PeriodRings.DeRhamPeriods` and `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

/-!
## Closure properties of admissible representations

Closure properties of admissible representations for the period ring `B = New.Period.Bmax`. The
group `Γ` comes with a map `toGp` to `G_p` with open image (`New.Period.OverGp`).
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by `g` along the filter `F`.
`New.Period.IsAdmissible` says that these elements span: this is crystalline for `F = ⊤` and
potentially crystalline (`New.Period.IsPotentiallyCrystalline`) for `F = nearOne Γ`. For a Weil pair
`(s, m)` (`New.Period.IsWeilPair`), `New.Period.linearFrob` is the operator `β` that extends
`φ ^ m s` linearly. `New.Period.IsKilledBy` says that `T` is potentially crystalline and `P(β) = 0`.
-/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Finsupp _root_.Module _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift _root_.Module.Free _root_.GRHReadable.New.Period.Bmax _root_.Multiplicative _root_.Submodule.IsPrincipal _root_.Module.IsPrincipal _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {p : ℕ} [ThePrime p]
  {Γ R' : Type*} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p]
  {F : Filter Γ} (hF : nearOne Γ ≤ F) {s t : Γ} {m k : ℕ} {R T T' : Type _}
  {T'' : Type} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T']
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {ι κ : Type*}
  (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (𝒥.toGp s) m) [Finite κ]
  {S : κ → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)]
  {τ : ∀ i : κ, Representation R Γ (S i)} {P : R[X]} (hA : ∀ i : κ, IsAdmissible (τ i) F)
  (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
  (hf : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : T', f i (ρ' g x) = τ i g (f i x))
  (hi : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0)

variable [AddCommGroup T''] [Module R T''] [Module ℤ_[p] T''] [IsScalarTower ℤ_[p] R T''] (c : ℤ)
  {σ : Representation R Γ T''}
  (v : IsPotentiallyCrystalline σ) (B : (T'' →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T' : Type))
  (hB_equiv : ∀ (g : Γ) (x : T'') (y : T), B (σ g x) (ρ g y) = ρ' g (B x y))

/-- Let `T` be finite and free over `R` and `ρ` potentially crystalline. Then for all `g` with
`toGp g` close enough to `1` (along `nearOne Γ`) and in inertia (`IsWeilPair (toGp g) 0`),
`β_{g,0} = linearFrob ρ g 0` is the identity of `Bmax ⊗ T`. This operator is the `Bmax`-linear
endomorphism of `Bmax ⊗ T` that agrees on `Dpcris ρ` with `toGp g ⊗ ρ g`.

This is a form of the finiteness of the inertia action on Fontaine's Weil–Deligne representation. -/
lemma IsPotentiallyCrystalline.eventually_linearFrob_eq_one [Module.Finite R T] [Free.{0} R T]
    (h : IsPotentiallyCrystalline ρ) :
    ∀ᶠ g : Γ in nearOne Γ, IsWeilPair (toGp g) 0 → linearFrob ρ g 0 = 1 := by
  -- Write the `1 ⊗ v l`, for a basis `v` of `T`, through finitely many fixed elements `d l i`,
  -- and take `g` that fixes all of them.
  let v : Basis (ChooseBasisIndex R T) R T := chooseBasis R T
  have h_span (l : ChooseBasisIndex R T) : ∃ (n : ℕ) (a : Fin n → Bmax) (d : Fin n → Dpcris ρ),
      ∑ i, a i • (d i : Bmax ⊗[ℤ_[p]] T) = 1 ⊗ₜ v l :=
    mem_span_set'.mp (h.ge (x := 1 ⊗ₜ v l) trivial)
  choose n a d hd using h_span
  filter_upwards [eventually_all.mpr fun l ↦ eventually_all.mpr fun i ↦ (d l i).prop]
    with g h_fix hg
  have beta_fixed (l : ChooseBasisIndex R T) (i : Fin (n l)) : linearFrob ρ g 0 (d l i) = d l i :=
    (linearFrob_zero_apply h hg (d l i).prop).trans (h_fix l i)
  have beta_basis (l : ChooseBasisIndex R T) : linearFrob ρ g 0 (1 ⊗ₜ v l) = 1 ⊗ₜ v l := by
    simp [← hd, beta_fixed]
  -- `linearFrob` is linear over `Bmax` and commutes with the action of `R` (`coeffEnd`), and the
  -- `1 ⊗ v l` generate `Bmax ⊗ T` over `Bmax` and `R`.
  have h_term (l : ChooseBasisIndex R T) (r : R) :
      linearFrob ρ g 0 (coeffEnd R T r (1 ⊗ₜ v l)) = coeffEnd R T r (1 ⊗ₜ v l) := by
    rw [← End.mul_apply, ← (commute_coeffEnd_linearFrob h hg r).eq, End.mul_apply, beta_basis]
  ext x
  have h_expand : (1 : Bmax) ⊗ₜ[ℤ_[p]] x = ∑ l, coeffEnd R T (v.repr x l) (1 ⊗ₜ v l) := by
    simp [← tmul_sum, v.sum_repr]
  show linearFrob ρ g 0 ((1 : Bmax) ⊗ₜ[ℤ_[p]] x) = (1 : Bmax) ⊗ₜ[ℤ_[p]] x
  simp only [h_expand, map_sum, h_term]

end New.Period

/-!
## Crystalline descent from inertia

`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: if `ρ` is potentially
crystalline (`New.Period.IsPotentiallyCrystalline`) and `New.Period.linearFrob ρ s 0 = 1` for every
`s` with `toGp s` in inertia, then `ρ` is crystalline (`New.Period.IsCrystalline`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.CrystallineDuality
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Lift.GalLattice end GRHReadable.New.Lift.GalLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsWeilPair end GRHReadable.New.Period.IsWeilPair
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Classes of Galois lattices, pairings and local duality for crystalline cocycles

The file studies classes of Galois lattices given by admissibility, allowed Hodge–Tate jumps and
polynomials that kill inertia. It shows how a class changes under twisted duals, tensor products and
jointly injective maps. It also defines pairings `Y × L → ℤ/p^m(1)` and the extensions of `O` by
`(Y ⊗ L)^∨(1)` that they give. At `ℓ`, it proves local duality statements for potentially
crystalline lattices: a perfect `ℤ_[ℓ]`-pairing of a lattice with its dual, the sizes of the
crystalline cocycles modulo `ℓ ^ m` and a divisibility of indices. Here Z_f denotes the crystalline
cocycles `New.Period.crysCocycles`.

## Main definitions and results

* `New.Lift.InClass`: the class of lattices given by admissibility, allowed jumps and polynomials
  that kill inertia.
* `New.Lift.Pairing`: an `O(1)`-valued form on `Y ⊗ L` whose coboundary is `p ^ m` times a
  crystalline cocycle.
* `New.Lift.cupOrthogonal`: the functions `Γ → L` whose cup products with crystalline cocycles of
  the lattices of a class are coboundaries.
* `New.Lift.dualDefect`: the length of the crystalline cocycles of `L` modulo those in
  `New.Lift.cupOrthogonal`.
* `New.Period.IsPotentiallyCrystalline.index_mul_index_dual`: the sizes of Z_f(L) and Z_f(L') modulo
  `ℓ ^ m`.
* `New.Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal`: a divisibility of indices from
  local Tate duality, which bounds the cocycles of `L / ℓ ^ m` orthogonal to a subgroup of Z_f(L').

Notions from other files, for a representation `ρ` of `Γ` on an `O`-module `T`:
* `New.Period.IsAdmissible ρ F`: the elements of `Bmax ⊗ T` fixed by `F`-almost all `g` span
  `Bmax ⊗ T` over `Bmax`; `New.Period.nearOne Γ` is the pull-back to `Γ` of the neighbourhoods of
  `1` in `G_p`.
* `New.Period.IsPotentiallyCrystalline ρ`: `ρ` is admissible along `New.Period.nearOne Γ`.
* `New.Period.IsKilledBy ρ s m Q`: `ρ` is potentially crystalline and `Q` evaluated at the linear
  Frobenius `New.Period.linearFrob ρ s m` is zero.
* `New.Period.IsWeilPair s 0`: `s` lies in the inertia group of `G_p`.
* `New.Period.jump ρ γ u`: the multiplicity of the Hodge–Tate jump `u : ℤ` of `ρ` at the
  `ℤ_[p]`-algebra map `γ : O → ℂ_[p]`. It is the dimension over Q̄_p (zero if infinite) of the space
  of `γ`-semilinear maps f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.
* `New.Period.HasJumps ρ γ J`: for every integer `u`, the multiplicity `jump ρ γ u` equals the
  number of times `u` occurs in the multiset `J`.

## Relation to the literature

Known result: Local Tate duality in degree 1 as an upper bound for orthogonal cocycle groups. Only
an inequality is proved. The bound is proved by Kummer theory and dévissage when `Γ` acts by
elements of `ℓ`-power order. For a general finite module `M`,
`New.DiscreteModule.local_duality_card_dvd` gives only a divisibility, by descent from an open
subgroup `U` of index prime to `#M`. It takes as a hypothesis a largest orthogonal pair of cocycle
groups over `U`, and this file supplies that pair for the reductions of crystalline cocycles
(`h_orth`, `h_max` in `card_pairingAnnihilator_mul_card_dvd`). Perfectness of the duality and the
Euler characteristic formula are outside the scope of this file, and no result in it uses them.
Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne, Arithmetic
Duality Theorems (2nd ed. 2006), I 2.3, 2.8.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.ArtinSchreierSequence`.
-/

noncomputable section

/-!
## Classes of Galois lattices under duals and tensor products; pairings

The group `Γ` acts on periods through the map `toGp : Γ → G_p` given by `[OverGp Γ p]`. The results
on twisted duals, tensor products and jointly injective maps assume that `O` is a domain, finite
over `ℤ_[p]`.
-/

namespace New.Lift

section

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

end

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

variable {p : ℕ} [ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O] [Group Γ] [OverGp Γ p]
  {F : Filter Γ} {K : Γ → O[X] → Prop} {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {Y L : GalLattice O Γ}
  [Module.Finite ℤ_[p] O] {K' : Γ → O[X] → Prop}
  {U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}

variable [IsDomain O]

/-- Let `O` be a domain, finite over `ℤ_[p]`. Let `Y` lie in the class `InClass F K U` and `L` in
`InClass F K' U'`, with the same filter `F`. Such a class says that the periods fixed by almost all
of `Γ` (for `F` and 'near 1') span, that the Hodge–Tate jumps at `g` lie in `U g`, and that a
relation `K s Q` with `toGp s` in inertia forces `Q` to kill `s`. If `toGp s` is in inertia and `K`,
`K'` relate `s` to the images in `O[X]` of monic `q`, `r` over `ℤ_[p]`, then some monic `e` over
`ℤ_[p]` with degree at most `deg q * deg r` kills `(s⁻¹, 0)` on the twisted dual `(Y ⊗ L)^∨(1)`:
evaluated at the linear Frobenius of `s⁻¹`, it vanishes on `Bmax ⊗ (Y ⊗ L)^∨(1)`. -/
lemma exists_isKilledBy_tateDual_tensor (h : InClass F K U Y) (h' : InClass F K' U' L) {s : Γ}
    {q r : ℤ_[p][X]} (hs : IsWeilPair (toGp s) 0) (hq : Monic q) (hr : Monic r)
    (hKq : K s (q.map (algebraMap ℤ_[p] O))) (hKr : K' s (r.map (algebraMap ℤ_[p] O))) :
    ∃ e : ℤ_[p][X], Monic e ∧ e.natDegree ≤ q.natDegree * r.natDegree ∧
      IsKilledBy (tateDual (Y.tensor L)).ρ s⁻¹ 0 (e.map (algebraMap ℤ_[p] O)) := by
  -- Take the characteristic polynomial of multiplication by `x ⊗ x'` on
  -- `ℤ_p[x] / q ⊗ ℤ_p[x'] / r`. By Cayley–Hamilton it kills `s` on the tensor product, hence
  -- `s⁻¹` on the dual.
  obtain ⟨hY, killY⟩ := h.isKilledBy_of_isWeilPair hKq hs
  obtain ⟨hL, killL⟩ := h'.isKilledBy_of_isWeilPair hKr hs
  have hYL : IsPotentiallyCrystalline (Y.tensor L).ρ := (h.tensor h').isPotentiallyCrystalline
  let f := algEquivMatrix ((powerBasisAux' hq).tensorProduct (powerBasisAux' hr))
  let A := f (.mulLeft _ (root q ⊗ₜ root r))
  -- `Y ⊗ L` lies in the class whose killing condition is `IsKilledBy` itself; pass to the dual.
  have h_in : InClass F (fun s Q ↦ IsKilledBy (Y.tensor L).ρ s 0 Q)
      (fun g ↦ Finset.image₂ (· + ·) (U g) (U' g)) (Y.tensor L) :=
    ⟨(h.tensor h').isAdmissible, (h.tensor h').mem_of_jump_ne_zero, fun _ _ hQ _ ↦ hQ⟩
  refine ⟨A.charpoly, A.charpoly_monic, by
    simp, h_in.dual.isKilledBy_of_isWeilPair ⟨hYL, ?_⟩ hs.inv⟩
  -- Write `β` for `linearFrob _ s 0`. The maps attached to `s ^ n` respect the tensor product:
  -- `β_n a ⊗ β_n b = β_n (a ⊗ b)`, and `β_n = β ^ n` (`linearFrob_pow`).
  let B := (mk O Y L).restrictScalars₁₂ ℤ_[p] ℤ_[p]
  have frob_tensor n := linearFrob_baseChangePairing hL (hs.pow n) hY B (by tauto) hYL
  ext z
  refine z.inductionOn (fun a b ↦ ?_) (by simp_all [tmul_add])
  -- `Φ` sends `u(x) ⊗ v(x')` to `u(β) a ⊗ v(β) b`, read on remainders modulo `q`, `r` (these kill
  -- `β`); by `frob_tensor` it sends `(x ⊗ x') ^ n` to `β ^ n (a ⊗ b)`.
  let Φ : AdjoinRoot q ⊗[ℤ_[p]] AdjoinRoot r →ₗ[ℤ_[p]] Bmax ⊗[ℤ_[p]] (Y ⊗[O] L) :=
    TensorProduct.lift (((baseChangePairing B).restrictScalars₁₂ ..).compl₁₂
      ((aeval (linearFrob Y.ρ s 0)).toLinearMap.flip (1 ⊗ₜ a) ∘ₗ modByMonicHom hq)
      ((aeval (linearFrob L.ρ s 0)).toLinearMap.flip (1 ⊗ₜ b) ∘ₗ modByMonicHom hr))
  have cayley : Φ (f.symm (aeval A A.charpoly) 1) = 0 := by simp [A.aeval_self_charpoly]
  -- expanding the characteristic polynomial in powers of `A` turns `cayley` into the goal
  simp_all [Φ, coeffEnd, A, B, baseChangePairing, (Matrix.charpoly _).aeval_eq_sum_range,
    aeval_modByMonic_eq_self_of_root, eval₂_map, ← mk_X, -map_eq_zero, ← aeval_def, ← map_pow,
    aeval_X_pow, LinearMap.ext_iff, ← linearFrob_pow]

end New.Lift

/-!
## Perfect pairings and local duality for crystalline cocycles

`R` is the integer ring of a finite extension of `ℚ_ℓ`, and `Γ` maps by `𝒥.toGp` with open image to
the absolute Galois group of `ℚ_ℓ`. `L` and `L'` are potentially crystalline lattices. `b`
identifies `L'` equivariantly with the `ℤ_[ℓ]`-dual of `L`, twisted by the cyclotomic character `χ`.
-/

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

namespace CoeffRing

/-! ### Coefficient rings: units, lengths, roots of unity and finite quotients -/

lemma isUnit_iff_norm_eq_one (x : ↑O) : IsUnit x ↔ ‖x.val‖ = 1 := by
  simp [isUnit_iff_dvd_one, dvd_iff_norm_le, le_antisymm_iff]

variable (O) in
lemma irreducible_uniformizer : Irreducible O.uniformizer := (exists_irreducible O).choose_spec

lemma normLength_top : O.normLength ⊤ = ∞ := rfl

/-- The normalised length of `n` is `-n log_ℓ ‖ϖ‖`, with `ϖ` the chosen uniformiser of `O`. -/
lemma normLength_natCast (n : ℕ) :
    O.normLength n = n * ENNReal.ofReal (-logb ℓ ‖O.uniformizer.val‖) := rfl

/-- Let `O` be a coefficient ring, the ring of integers of a finite Galois extension of ℚ_ℓ inside
ℚ̄_ℓ, with chosen uniformiser ϖ. For x ∈ O, let `addVal O x` be the number of factors of ϖ in x, and
let the normalised length `normLength` send n to n·v(ϖ) (and ∞ to ∞). Then the normalised length of
`addVal O x` equals v(x), where v = `ellVal` equals −log_ℓ|·| on elements of ℚ̄_ℓ of norm ≤ 1,
normalised by v(ℓ) = 1. -/
@[simp]
lemma normLength_addVal (x : ↑O) : O.normLength (addVal O x) = ellVal x.val := by
  have hϖ : Irreducible O.uniformizer := O.irreducible_uniformizer
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal, normLength_top]
  -- `x = u * ϖ ^ n` with `‖u‖ = 1`, and both sides are `n` times the valuation of `ϖ`
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  have hu_norm : ‖(u : ↑O).val‖ = 1 := (isUnit_iff_norm_eq_one _).1 u.isUnit
  have h_ellVal : ellVal (u * O.uniformizer ^ n : ↑O).val =
      n * ENNReal.ofReal (-logb ℓ ‖O.uniformizer.val‖) := by
    simp [← mul_neg, hϖ.ne_zero, hu_norm, ellVal, logb_pow]
  rw [addVal_def' u hϖ n, h_ellVal, normLength_natCast]

end CoeffRing

end Valuation

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartDeRham
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_addVal _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR

Fix a Kummer chart `k` (`New.Lift.KummerChart`) with ring `S ⊆ A_inf` and distinguished element `E`.
The file studies the elements p_a = φ^a E and δ = zτ of A_inf and bounds the different of the chart.

## Main definitions and results

* `New.Lift.KummerChart.exists_derivative_dvd_p_pow`: a bound for the different.
* `New.Lift.phiInvToBdR`: the map `r ↦ φ^{-a} r` from `A_inf` to `B_dR`.
* `New.Lift.KummerChart.phiInvToBdR_mem_hodgeFil_one_iff`,
  `New.Lift.KummerChart.phiInvToBdR_frobE_zpow_mem_hodgeFil`: it sends `r` to an element of positive
  order exactly when `φ^a E` divides `r`, and the `m`-th power of the image of `φ^a E` has order at
  least `m`.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` in which values are taken.
* `New.Lift.KummerChart.sum_phiInvToBdR_map_mul_mem_of_mem_valueField`: `S`-linear maps `A_inf → S`
  preserve linear relations over `𝒦_a`.
* `New.Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField`: if `φ^a E` divides `gs − s` for all
  `s` in `S`, then `g` fixes the elements of `𝒦_a` of order at least `0` modulo `t`; more generally,
  the same holds for the sums `∑ l, t l s` and `∑ l, t l x`, with the `t l` in the Galois monoid.

Notions from other files:
* `New.Period.Ainf`: the ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring O_C of
  integers of C_p.
* `New.Period.tau`, `New.Period.xi`: τ = [ε^(1/p)] − 1, with φ τ = μ = [ε] − 1, and ξ = μ/τ.
* `New.Lift.FrobGroup`: the group ℤ × Γ, acting on A_inf by (n, g) ↦ φ^n j(g).
* `New.Lift.Chart.S`, `New.Lift.Chart.bicommutant`: for a chart, the Λ-subalgebra S of A_inf that is
  the image of the chart's map Λ[[X]] → A_inf, with `k.coord₀ : A_inf → S` an S-linear retraction of
  A_inf onto S, and the subalgebra S_B of B^+, the closure of S[E/p] with p inverted.
* `New.Period.hodgeFil`: the step Fil^n = t^n B_dR^+ of the filtration of B_dR, for n in ℤ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift.FrobGroup _root_.ValuationRing _root_.NeZero

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

/-! ### The primes p_a = φ^a E and the element δ = zτ -/

variable {a : ℕ} {b : ℕ} (g : k.galMonoid)

/-- For any action of ℤ × Γ on a type X, an element g of the Galois monoid of the chart commutes
with φ^a. -/
lemma smul_phi_pow_comm {X : Type*} [MulAction (FrobGroup Γ) X] (x : X) :
    g • φ ^ a • x = φ ^ a • g • x := by
  -- the second component of `φ` is `1`, and the first factor `ℤ` is commutative
  have h_comm : Commute (g : FrobGroup Γ) (φ ^ a) :=
    (Commute.prod (.all _ _) (.one_right _)).pow_right a
  simp only [Submonoid.smul_def, smul_smul, h_comm.eq]

lemma zTau_dvd_phi_pow_smul (a : ℕ) : k.zTau ∣ φ ^ a • k.zTau := by
  simp [k.z_eq_teichmuller, phi_pow_smul, mul_dvd_mul, tau, sub_one_dvd_pow_sub_one, zTau,
    NeZero.ne]

lemma not_frobE_dvd_zTau (a : ℕ) : ¬(k.frobE a : Ainf) ∣ k.zTau := by
  -- `zTau` divides `φ ^ a • zTau`, and `φ ^ a • E` does not divide the latter.
  intro h
  simpa [zTau, frobE_dvd_iff, Chart.theta_z_ne_zero] using h.trans (zTau_dvd_phi_pow_smul a)

/-! ### The action of Γ' on the chart -/

end New.Lift.KummerChart

/-! ## The fields 𝒦_a in B_dR and linearity of coordinate maps over them -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.Algebra _root_.IntermediateField _root_.IntermediateField.algebraAdjoinAdjoin _root_.GRHReadable.New.Period.BdRPlus _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Finset _root_.Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  (a : ℕ) {n : ℤ} {x y : BdR} {r : Ainf}

variable {a}

namespace KummerChart

variable (g : k.galMonoid)

/-- An element g of the Galois monoid commutes with the map `r ↦ φ^{-a} r` from A_inf to
BdR. -/
@[simp] lemma smul_phiInvToBdR : g • phiInvToBdR a r = phiInvToBdR a (g • r) := by
  simp [phiInvToBdR, eq_inv_smul_iff, ← smul_phi_pow_comm]

lemma galMonoid_smul_mem_hodgeFil (hx : x ∈ hodgeFil n) : g • x ∈ hodgeFil n :=
  smul_mem_hodgeFil _ hx

end KummerChart

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Modules
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_addVal _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kisin modules of Kummer charts: lattices with jump sets, letter projectors, invariant forms

For a Kummer chart `k : New.Lift.KummerChart Γ` there is a ring S ⊂ A_inf, the image of Λ⟦X⟧ with
Λ = W(𝔽_{p^f}), and a subgroup Γ' of Γ. Kisin modules are defined inside `L.Ambient = W(C^♭) ⊗ L`
for a lattice L with prescribed jump sets. The objects are functorial in L and compatible with
Frobenius and with Γ'. They split according to the letters `i ∈ 𝔽_{p^f}ˣ`, on which the root of
unity ζ of the coefficients acts as the Teichmüller lift `ω i = letterTeich i`.

## Main definitions and results

* `New.Lift.KummerChart.Letter`: the letters, the units i of 𝔽_{p^f}. For coefficients O with
  ζ^(p^f − 1) = 1 (`New.Lift.KummerChart.Coeffs`), the letter i cuts out the part
  `New.Lift.KummerChart.JumpLattice.letterPart` where ζ = [i].
* `New.Lift.KummerChart.JumpLattice`: a lattice L, crystalline over Γ', with a finite set
  `jumpSet i` of integers for each letter that holds its jumps at the embeddings above i.
* `New.Lift.KummerChart.JumpLattice.forms`: forms, A_inf-linear maps to B_dR that are Γ'-equivariant
  on 1 ⊗ L.
* `New.Lift.KummerChart.JumpLattice.kisinAinf`, `New.Lift.KummerChart.JumpLattice.kisinModule`,
  `New.Lift.KummerChart.JumpLattice.kisinLoc`: an A_inf-module cut out by forms, the Kisin module N,
  and N with all φ^a E inverted.
* `New.Lift.KummerChart.JumpLattice.mem_letterPart_iff_letterProj`,
  `New.Lift.KummerChart.JumpLattice.sum_letterProj`: `e i = letterProj i` projects onto the letter
  `i`, and the `e i` sum to the identity.
* `New.Lift.KummerChart.JumpLattice.exists_span_formsOfType_mod_pred`: the functionals of type `u`
  at `i`, modulo those of type `u - 1`, are spanned over Q̄_p by at most `L.jumpMultiplicity i u` of
  them.
* `New.Lift.KummerChart.JumpLattice.formsOfType_subset_pred_of_notMem`: if `n ∉ L.jumpSet i`, the
  functionals of type `n` at `i` are of type `n - 1`.

Notions from other files:
* `New.Lift.KummerChart`: a chart Λ⟦X⟧ → A_inf (ring `S`, element `E` generating ker θ,
  `frobE a` = φ^a(E)) together with a subgroup Γ' of Γ whose fixed field it belongs to.
* `New.Lift.GalLattice`: a finite free O-module with an O-linear representation of Γ.
* `New.Period.WittCFlat`: the ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of
  the tilt O^♭ of the ring of integers of C_p.
* `New.Period.overZp`: a representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.jump`: the multiplicity of a Hodge–Tate jump u of a representation at an embedding γ
  of the coefficients into ℂ_p.

## Relation to the literature

Known result: Hodge–Tate weights of Kisin modules. This is the analogue, for the Kisin module of one
Kummer chart inside A_inf, of the statements on Wach modules in the literature. This file proves
only the bounds on the weights, not that the Galois action is trivial modulo the variable. It holds
per unramified embedding of the coefficients, and it gives only upper bounds by the multiplicity of
each jump.
Source: L. Berger, Limites de représentations cristallines, Compositio Math. 140 (2004), 1473–1498,
§III; N. Wach, Représentations p-adiques potentiellement cristallines, Bull. SMF 124 (1996),
375–400.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

/-!
## Letters, lattices with jump sets, forms and Kisin modules

* `New.Lift.saturateBy`: the saturation of a submodule P by a submonoid M, the x with mx in P for
  some m in M.
* `New.Lift.KummerChart.Letter`, `New.Lift.KummerChart.Coeffs`,
  `New.Lift.KummerChart.JumpLattice`: the letters, rings of coefficients with a root ζ, and
  lattices with jump sets.
* `New.Lift.KummerChart.JumpLattice.letterOp`, `letterPart`, `letterProj`: the operator ω(i)⁻¹ζ,
  the part at the letter i, and the projector onto it.

Conventions: `New.Lift.FrobGroup Γ` = ℤ × Γ acts on W(C^♭) ⊗ L, with φ the Frobenius;
`DiagTensor.mk 1 t` is 1 ⊗ t; `hodgeFil n` is tⁿB_dR^+; E is an element of S, a generator of ker θ,
and `k.frobE a` is φ^a E.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.Fintype _root_.Algebra

/-! ### Saturation of a submodule -/

namespace KummerChart

/-! ### Letters, coefficients and lattices with jump sets -/

end KummerChart

end New.Lift

/-!
## Letter projectors, functoriality, and forms of a given type

A functional is an `A_inf`-linear map `L.Ambient → B_dR`. It is invariant (`forms`) if it is
`Γ'`-equivariant on `1 ⊗ L`. It is of type `u` at `i` (`formsOfType`) if moreover it maps
`letterProj i (1 ⊗ L)` into `t ^ (-u) B_dR⁺`.
-/

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L L' : JumpLattice O} {l a b : ℕ} {i i' : Letter} {n : ℤ}
  {x : L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : FrobGroup Γ) {μ : L.Functional}

/-! ### The projectors to the letters -/

/-- If `m` in ℤ × Γ sends ω(i)⁻¹ to ω(i')⁻¹, it carries the projector to the letter i into the
projector to the letter i'. -/
lemma smul_letterProj {m : FrobGroup Γ}
    (h_teich : m • (k.letterTeich i⁻¹).val = k.letterTeich i'⁻¹) (x : L.Ambient) :
    m • L.letterProj i x = L.letterProj i' (m • x) := by
  induction x using DiagTensor.induction with
  | h_mk a t => simp [letterProj, smul_comm m, smul_sum, smul_eq_val_smul, h_teich,
    frobGroup_smul_smul]
  | h_add x y hx hy => simp [hx, hy]

/-- An element `g` of the Galois monoid of the chart commutes with the projector to each letter. -/
lemma gal_smul_letterProj (x : L.Ambient) :
    g.val • L.letterProj i x = L.letterProj i (g.val • x) := by
  -- `g` comes from `Γ'`, which fixes the Teichmüller lift `letterTeich i⁻¹`
  obtain ⟨γ, hγ⟩ := g.property
  refine smul_letterProj ?_ x
  rw [← hγ]
  exact (fixes γ).1 _

/-- The projector to the letter i takes values in the part at the letter i. -/
lemma letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i := by
  -- Let `q` be the order of `k.Letter`. The geometric sum gives
  -- `(letterOp i - 1) * ∑ n < q, letterOp i ^ n = letterOp i ^ q - 1`, and `letterOp i ^ q = 1`
  -- because `ζ ^ q = 1` and `i⁻¹ ^ q = 1`.
  have hζ : O.ζ.val ^ Fintype.card k.Letter = 1 := by simpa using O.ζ.property
  have h_order (y : L.Ambient) : (L.letterOp i ^ Fintype.card k.Letter) y = y := by
    induction y using DiagTensor.induction with
    | h_mk a t => simp [← map_pow, hζ, map_one]
    | h_add y z hy hz => rw [map_add, hy, hz]
  change ((L.letterOp i - 1) * L.letterProj i) x = 0
  simp [letterProj, mul_geom_sum, h_order]

/-- x lies in the part at the letter i exactly when the projector to i fixes it. -/
lemma mem_letterPart_iff_letterProj : x ∈ letterPart i ↔ L.letterProj i x = x := by
  constructor
  · -- if `letterOp i` fixes `x`, so do its powers, and `letterProj i` is their average
    intro hx
    simp_all [letterProj, End.pow_apply, letterPart, Function.iterate_fixed, sub_eq_zero,
      invOf_smul_eq_iff, Nat.cast_smul_eq_nsmul]
  · intro h_fixed
    simpa [h_fixed] using (letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i)

/-- The part at each letter is stable under the Galois monoid of the chart, in both directions. -/
lemma gal_smul_mem_letterPart : g • x ∈ letterPart i ↔ x ∈ letterPart i := by
  simp [mem_letterPart_iff_letterProj, k.galMonoid.smul_def, ← gal_smul_letterProj,
    smul_left_cancel_iff]

/-! ### Small facts on the Kisin module and the constants -/

/-! ### Invariant functionals and their conjugates -/

/-! ### The letters decompose the module -/

/-! ### Functionals of given type and Hodge–Tate jumps -/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.ExponentLattices
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_addVal _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattices with prescribed orders, depth steps and the depth lemma

This file studies lattices with prescribed orders in W(C^♭) ⊗ L, for a lattice datum L over a
Kummer chart k with ring S = Λ⟦z⟧ ⊆ A_inf, coordinate z, p_a = φ^a(E), δ = zτ and Galois group Γ'.
Here τ = `tau` is the element [ε^{1/p}] − 1 of A_inf, `valueAt a μ` is μ ∘ φ^{−a} with values in
B_dR, and `hodgeFil n` is tⁿB_dR^+. `L.withOrders i c` consists of the x in the A_inf-span
`L.kisinLocAinf` at the letter i with `valueAt a μ x ∈ hodgeFil (c a u)` for all a, all u in
`L.jumpSet (i.stepBack a)` and all forms μ of type u at the letter `i.stepBack a`; such x are said
to have orders c at i. An element x of the Kisin module `L.kisinLoc` (all φ^a E inverted) has
depth n at p_a for a form μ if `valueAt a μ x` is a constant modulo `hodgeFil n`. Such an x at the
letter i has depth o a u at p_a for all a, all u in `L.jumpSet (i.stepBack a)` and all forms of
type u at `i.stepBack a` if and only if gx − x has orders o at i for every g in Γ'
(`New.Lift.KummerChart.JumpLattice.mem_invariantsMod_withOrders_iff`). The depth lemma gives an
operator p^c + υ ∑ (t_l − 1)/δ, with t_l in Γ', that sends elements of depth n to elements whose
value is a constant modulo `hodgeFil (n + 1)`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.withOrders`: the elements with orders at least c(a, u) at p_a
  on the jumps u.
* `New.Lift.KummerChart.JumpLattice.valueAt_mem_of_hodgeFil_le`: the gap rule, bounds for forms
  whose type need not be a jump.
* `New.Lift.KummerChart.JumpLattice.invariantsMod`: the x with gx − x in Q for all g in Γ'.
* `New.Lift.KummerChart.JumpLattice.mem_withOrders_improvedOrders`: an element with orders lo
  that is invariant modulo the elements with orders hi has the orders
  `New.Lift.KummerChart.JumpLattice.improvedOrders lo hi`.
* `New.Lift.KummerChart.JumpLattice.exists_valueAt_sub_mem_hodgeFil_succ`: the depth lemma, with c =
  `k.cost a n`.

Notions from other files:
* `New.Lift.KummerChart.galMonoid`: the group Γ' as a submonoid of `FrobGroup Γ` = ℤ × Γ, whose
  first factor is generated by the Frobenius `φ`.
* `New.Lift.thetaPhiInv`: the ring map θ ∘ φ^{−a} from A_inf to O_C, with kernel generated by p_a.
* `New.Lift.KummerChart.JumpLattice.kisinLocAinf`, `New.Lift.KummerChart.JumpLattice.kisinLoc`: the
  A_inf-module A_inf·𝒩 and the S-module 𝒩 in `L.Ambient` = W(C^♭) ⊗ L, where 𝒩 is the Kisin module
  with all p_a inverted (`New.Lift.KummerChart.JumpLattice.span_kisinLoc` shows that the first,
  defined as a saturation, is the span of the second).
* `New.Lift.KummerChart.JumpLattice.formsOfType`: the A_inf-linear maps `L.Ambient → B_dR` that are
  Γ'-equivariant on 1 ⊗ L and send its projection to the letter i into t^{−u}B_dR^+.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` generated over
  `localFieldOf k.subgroup` by the images of `S_B = k.bicommutant ⊆ B⁺` and of `φ^{-a} S`.
* `New.Lift.KummerChart.Letter`: the units of the field with p^f elements. The letter `i.stepBack a`
  is the one whose p^a-th power is i, `L.letterPart i` is the part of `L.Ambient` on which the root
  of unity ζ of the coefficient ring acts as the Teichmüller lift of i, and `L.jumpSet i` is a
  finite set of integers, called the jumps at i, that contains the Hodge–Tate jumps of L above i.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work. See
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

section ExponentLattices

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.MulAction _root_.Pointwise _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.NeZero _root_.MulSemiringAction _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra _root_.LinearMap

variable {p : ℕ} [P : ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {O : Coeffs} {L : JumpLattice O} (a : ℕ) (i : Letter) (c : ℕ → ℤ → ℤ) {l : ℕ} {n u : ℤ}

/-! ### Steps in the Galois group of the chart and their costs -/

namespace JumpLattice

/-! ### Lattices with given orders -/

variable {a i c} {L' : JumpLattice O} {c' : ℕ → ℤ → ℤ} {μ : L.Functional} {x : L.Ambient}
  {g : k.galMonoid}

lemma valueAt_def : L.valueAt a μ x = μ ((φ ^ a)⁻¹ • x) := rfl

/-- `x` has orders `c` at the letter `i` if and only if it lies in `L.kisinLocAinf` and in the
part at `i`, and `L.valueAt a μ x` lies in `hodgeFil (c a u)` for all `a`, all jumps `u` at the
letter `i.stepBack a` and all forms `μ` of type `u` at that letter. -/
lemma mem_withOrders_iff :
    x ∈ L.withOrders i c ↔
      x ∈ L.kisinLocAinf ∧ x ∈ L.letterPart i ∧ ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a),
        ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c a u) :=
  and_assoc

/-- Saturation: let r in A_inf be divisible by no φ^a E, and let x lie in `L.kisinLocAinf`, the
A_inf-span of the Kisin module with all φ^a E inverted. If rx has orders c at the letter i, then
so does x. -/
lemma mem_withOrders_of_smul {r : Ainf} (hr : ∀ a : ℕ, ¬(k.frobE a).val ∣ r)
    (hx : x ∈ L.kisinLocAinf) (hrx : r • x ∈ L.withOrders i c) :
    x ∈ L.withOrders i c := by
  obtain ⟨-, h_letter, h_exp⟩ := mem_withOrders_iff.1 hrx
  refine mem_withOrders_iff.2 ⟨hx, ?_, fun a u hu μ hμ ↦ ?_⟩
  · simpa [mem_letterPart_iff_letterProj, show r ≠ 0 from fun h ↦ hr 0 (by simp [h])]
      using h_letter
  · have h_mul : phiInvToBdR a r * L.valueAt a μ x ∈ hodgeFil (c a u) := by
      simpa using h_exp a u hu μ hμ
    rwa [← mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr a) 1, zpow_one]

/-- For x in `L.kisinLocAinf`, a form μ (Γ'-equivariant on 1 ⊗ L) and g in Γ', the map
`L.valueAt a μ` = μ ∘ φ^{−a} sends gx − x to gv − v, where v is its value on x. -/
lemma valueAt_smul_sub {a : ℕ} {μ : L.Functional} {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLocAinf) (hμ : μ ∈ L.forms) :
    L.valueAt a μ (g • x - x) = g • L.valueAt a μ x - L.valueAt a μ x := by
  have h_comm : (φ ^ a)⁻¹ • g • x = g • (φ ^ a)⁻¹ • x := by
    simp [inv_smul_eq_iff, ← smul_phi_pow_comm]
  rw [map_sub, valueAt_def, valueAt_def, h_comm,
    form_gal_smul g hμ (smul_mem_fracSpan _ (kisinLocAinf_le_fracSpan hx))]

/-- If x has orders c at the letter i and g lies in the Galois group Γ' of the chart, then gx − x
has orders c at i. -/
lemma smul_sub_mem_withOrders (hx : x ∈ L.withOrders i c) (g : k.galMonoid) :
    g • x - x ∈ L.withOrders i c := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨sub_mem (galMonoid_smul_mem_kisinLocAinf h_span) h_span,
    sub_mem ((gal_smul_mem_letterPart g).2 h_letter) h_letter, fun a u hu μ hμ ↦ ?_⟩
  rw [valueAt_smul_sub h_span hμ.1]
  exact sub_mem (galMonoid_smul_mem_hodgeFil g (h_exp a u hu μ hμ)) (h_exp a u hu μ hμ)

/-! ### Divisibility of `g x - x` by `zTau` -/


/-! ### Frobenius, values and retractions -/

/-! ### The gap rule and depth -/

/-- Let x lie in the Kisin module `L.kisinLoc` (all φ^a E inverted) and g in the Galois group Γ' of
the chart. If gx − x has orders c at the letter i (`L.withOrders i c`), then so does
(gx − x)/(zτ). -/
lemma zTauUnit_inv_smul_sub_mem_withOrders {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLoc) (h_orders : g • x - x ∈ L.withOrders i c) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ L.withOrders i c := by
  refine mem_withOrders_of_smul not_frobE_dvd_zTau (zTauUnit_inv_smul_sub_mem_kisinLocAinf g hx)
    ?_
  rwa [← zTauUnit_smul, smul_inv_smul]

end JumpLattice

end New.Lift.KummerChart

end ExponentLattices

/-! ## Invariants modulo a submodule and the depth lemma -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CupProductBound
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_addVal _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sides of a pairing, cokernel killers and the pairing lemma for cup products

A side `New.Lift.KummerChart.PairingSide` consists of a lattice Y, a lattice C (`paramLattice`) and
an O-linear map α (`cocycleMap`) from C to the crystalline cocycles Z_f(Y)
(`New.Period.crysCocycles`). These cocycles define an extension of the trivial lattice on
`S.paramLattice` by Y. All lattices are tensored with W(C^♭), on which ℤ × Γ acts with φ the
Frobenius, and `P` is a pairing of the lattices of two sides modulo p^m. The pairing lemma shows
that, for cocycles that pair safely, safe moves from (φx, φx') to (x, x') make a multiple `p ^ e` of
their cup product, read in ℚ̄_p^×, a coboundary.

On a Kummer chart let z be the coordinate, E a generator of ker θ and N the Kisin module. The ideal
J_l(i) is generated by a modulus r and by the multipliers s ∈ A_inf for which s times each constant
(the letter-i part of 1 ⊗ c, c ∈ C) lifts to the extension inside A_inf·φ^{l*}N. Elements of the
form p^κ E^s and z^a are shown to lie in it.

## Main definitions and results

* `New.Lift.Pairing.IsSafe`: a pair is safe if `p ^ e` times its pairing is small, that is, lies in
  the image `New.Lift.smallPart` of W(𝔪^♭).
* `New.Lift.Pairing.IsScaledCupCoboundary`: the cup product of the cocycles `S.cocycleMap c` and
  `p ^ e • S'.cocycleMap c'` is a coboundary.
* `New.Lift.Pairing.IsScaledCupCoboundary.of_isSafePath`: the pairing lemma, which derives this from
  a path of safe moves.
* `New.Lift.KummerChart.PairingSide.liftIdeal`, `New.Lift.KummerChart.PairingSide.KillsCokernel`:
  the ideal J_l(i); p^κ E^s lies in J_0(i) with r = 0.
* `New.Lift.KummerChart.PairingSide.exists_z_pow_mem_liftIdeal`: z^a ∈ J_0(i) with r = p^{κ+1} and
  (p − 1)a ≤ e(ω + κ), where the jumps are ≤ ω and e is the ramification index.
* `New.Lift.KummerChart.PairingSide.killsCokernel_of_isUnramified`: on an unramified chart with p ≥
  5, p^s E^t ∈ J_0(i), r = 0, when the jumps are ≤ (p − 3)(s + t).

Notions from other files:
* `New.Lift.KummerChart.Coeffs`: a ring of coefficients O, a finite free Z_p-algebra with an element
  ζ such that ζ^{p^f−1} = 1; ζ cuts out the letters.
* `New.Lift.KummerChart.JumpLattice`: a finite free O-module with an action of Γ, crystalline over
  the subgroup Γ' of the chart, with a finite set `jumpSet i` of integers holding its jumps at each
  letter i. Its `Ambient` is its tensor product with W(C^♭).
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart: the multiplicative group of the
  field with p^f elements inside C^♭, where f is the number `k.f` of the chart.
* `New.Lift.KummerChart.stdOrders`: the exponents (a, u) ↦ 0 for a < l and −u for a ≥ l, prescribed
  at φ^a E for the jump u.
* `New.Lift.KummerChart.JumpLattice.stdOrdersPart`: the elements of 𝒩, the Kisin module with all φ^a
  E inverted, that lie at the letter i and have the standard exponents of level l.
-/

noncomputable section

/-! ## The pairing lemma for scaled cup products -/

/-!
## Elements p^κ E^s killing the cokernel on Kisin modules

The tool is that the operators α (g − 1)/zτ, with g ∈ Γ' and τ the element `tau` of A_inf, preserve
the ideals J_l(i) (`New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_eq_zTau_mul_smul_sub`), and
that at level one they may also be divided by E
(`New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_eq_mul_smul_sub`). One works modulo p^{κ+1} and
drops the modulus by Nakayama's lemma
(`New.Lift.KummerChart.PairingSide.liftIdeal_le_of_p_pow_mem`). Here `k.letterFrob` is i ↦ i^p, and
`L.withOrders i (stdOrders l)` is the letter-i part of A_inf·φ^{l*}N
(`New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`).
-/

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Lift.KummerChart.JumpLattice

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}

namespace PairingSide

/-- Nakayama step: if p^c lies in the ideal J_l(i) with modulus p^{c+1}
(`New.Lift.KummerChart.PairingSide.liftIdeal`), then this ideal is contained in J_l(i) with modulus
0, the ideal of multipliers that lift constants exactly. -/
lemma liftIdeal_le_of_p_pow_mem {S : PairingSide O} {l : ℕ} {i : Letter} {c : ℕ}
    (h_mem : (p : Ainf) ^ c ∈ S.liftIdeal (p ^ (c + 1)) l i) :
    S.liftIdeal (p ^ (c + 1)) l i ≤ S.liftIdeal 0 l i := by
  -- `h_mem` puts the ideal `(p ^ c)` in `S.liftIdeal 0 l i ⊔ (p) * (p ^ c)`. As `p` lies in the
  -- Jacobson radical, Nakayama's lemma puts `(p) * (p ^ c) = (p ^ (c + 1))` in `S.liftIdeal 0 l i`.
  have h_split : S.liftIdeal (p ^ (c + 1)) l i =
      S.liftIdeal 0 l i ⊔ span {(p : Ainf)} • span {(p : Ainf) ^ c} := by
    simp [liftIdeal, sup_comm, span_singleton_mul_span_singleton, pow_succ']
  rw [h_split] at h_mem ⊢
  exact sup_le le_rfl (smul_le_of_le_smul_of_le_jacobson_bot (fg_span_singleton _)
    (IsAdicComplete.le_jacobson_bot _) (by simpa using h_mem))

/-- Nakayama at one letter: if `p ^ κ` lies in `S.liftIdeal (p ^ (κ + 1)) 0 i`, then `p ^ κ` kills
the cokernel at `i`. -/
lemma killsCokernel_of_p_pow_mem_liftIdeal {S : PairingSide O} {κ : ℕ} {i : Letter}
    (h_mem : (p : Ainf) ^ κ ∈ S.liftIdeal (p ^ (κ + 1)) 0 i) : S.KillsCokernel i κ 0 := by
  simpa [KillsCokernel] using liftIdeal_le_of_p_pow_mem h_mem h_mem

/-! ### Frobenius and the ideals -/

/-- Operators preserve the ideals at every level. Let `f` in `k.S` lie in `S.liftIdeal r l i`, the
ideal generated by `r` and by the elements that multiply the constants at the letter `i` into the
image of the extension of C by Y at level `l`. If `zτ (s + β f) = α (g f - f)` with `g` in `Γ'` and
`s`, `α`, `β` in `Ainf`, then `s` lies in the same ideal. Here `zτ = k.zTau` is the product of the
coordinate `z = k.z` and `τ = [ε^{1/p}] − 1`, ε a system of p-power roots of 1. -/
lemma mem_liftIdeal_of_eq_zTau_mul_smul_sub {S : PairingSide O} {r l : ℕ} {i : Letter} {f : k.S}
    {s : Ainf} (α β : Ainf) (g : k.galMonoid) (hf : (f : Ainf) ∈ S.liftIdeal r l i)
    (h_eq : k.zTau * (s + β * f) = α * (g • f - f)) :
    s ∈ S.liftIdeal r l i := by
  have h_regular : IsSMulRegular S.trivialLattice.Ambient k.zTau := fun y y' h ↦
    smul_left_cancel k.zTauUnit (by simpa [zTauUnit_smul] using h)
  -- Division of `g x - x` by `zTau` keeps the exponents.
  have h_div (x : S.extensionLattice.Ambient) (hx : x ∈ S.extensionLattice.stdOrdersPart l i) :
      ∃ y ∈ S.extensionLattice.withOrders i (stdOrders l), k.zTau • y = g • x - x :=
    ⟨k.zTauUnit⁻¹ • (g • x - x),
      zTauUnit_inv_smul_sub_mem_withOrders hx.1 (smul_sub_mem_withOrders hx.2 g),
      by rw [← zTauUnit_smul, smul_inv_smul]⟩
  have h_sum : s + β * f ∈ S.liftIdeal r l i :=
    mem_liftIdeal_of_mul_eq_mul_smul_sub α g h_regular
      (fun t ↦ dvd_of_mul_right_dvd (zTau_mul_E_dvd_smul_sub g t)) h_div hf h_eq
  exact (add_mem_cancel_right (mul_mem_left _ β hf)).1 h_sum

/-! ### Monomials in p, z and E that lie in the ideals -/

/-- Lowering by one the power of the coordinate `z = k.z` of the Kummer chart `k`: for a side `S`
and a letter `i`, if `p ^ c * z ^ n` lies in `S.liftIdeal r 0 i` and `1 ≤ n`, then so does
`p ^ (c + v_p(n) + 1) * z ^ (n - 1)`. -/
lemma p_pow_mul_z_pow_pred_mem_liftIdeal {S : PairingSide O} {r c n : ℕ} {i : Letter}
    (hn_pos : 1 ≤ n) (h_mem : (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal r 0 i) :
    (p : Ainf) ^ (c + padicValNat p n + 1) * k.z.val ^ (n - 1) ∈ S.liftIdeal r 0 i := by
  -- Take `t` in `Γ'` with `t z = [ε] z` and put `v = v_p(n)`. As `E ≡ p` modulo `z`, there is an
  -- identity `τ (p ^ (v + 1) + z β') = α ([ε] ^ n - 1)`; multiplied by `p ^ c z ^ n` it reads
  -- `zτ (p ^ (c + v + 1) z ^ (n - 1) + β' p ^ c z ^ n) = α (t - 1) (p ^ c z ^ n)`.
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_add_of_le' hn_pos
  obtain ⟨t, ht : toGp t.1 • k.z.1 = WittVector.teichmuller p epsTilt ^ 1 * k.z.1⟩ :=
    k.exists_smul_z 1
  obtain ⟨α, β, h_lift : tau * k.E * (p ^ padicValNat p (m + 1) + β * k.z) =
      α * (WittVector.teichmuller p epsTilt ^ (m + 1) - 1)⟩ :=
    k.exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one m.add_one_ne_zero
  obtain ⟨e, he⟩ : k.z ∣ k.E - p := k.z_dvd_E_sub_p
  have hE : (k.E : Ainf) - p = k.z * e := by exact_mod_cast congrArg Subtype.val he
  have h_lower : tau * ((p : Ainf) ^ (padicValNat p (m + 1) + 1) +
        k.z * (p ^ padicValNat p (m + 1) * e + β * k.E)) =
      α * (WittVector.teichmuller p epsTilt ^ (m + 1) - 1) := by
    linear_combination h_lift - tau * (p : Ainf) ^ padicValNat p (m + 1) * hE
  let f : k.S := p ^ c * k.z ^ (m + 1)
  have h_smul : toGp t.1 • f.1 =
      p ^ c * (WittVector.teichmuller p epsTilt ^ (m + 1) * k.z.1 ^ (m + 1)) := by
    simp [f, ht, mul_pow]
  have h_der : k.zTau * ((p : Ainf) ^ (c + padicValNat p (m + 1) + 1) * k.z.val ^ m +
      (p ^ padicValNat p (m + 1) * e + β * k.E) * f) = α * (toGp t.1 • f.1 - f) := by
    simp only [h_smul, f, zTau]
    push_cast
    linear_combination ↑p ^ c * k.z.1 ^ (m + 1) * h_lower
  rw [Nat.add_sub_cancel]
  exact mem_liftIdeal_of_eq_zTau_mul_smul_sub α _ ⟨_, t, rfl⟩ (by simpa [f] using h_mem) h_der

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.TameCharts
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeZeroNatHSubPrimeNormOfNat _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_addVal _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart end GRHReadable.New.Lift.KummerChart
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Lift.KummerChart.PairingSide end GRHReadable.New.Lift.KummerChart.PairingSide
namespace GRHReadable.New.PairingSide end GRHReadable.New.PairingSide
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame Kummer charts and the power of p that kills cokernels of Kisin modules

A tame chart `New.Lift.TameChart` is a Kummer chart `New.Lift.KummerChart`, with coordinate `z` and
exponent `e`, together with an element `s` of inertia. The power `s ^ k` multiplies `z` by `ξ ^ k`,
for some `ξ` in Λ = W(𝔽_{p^f}) that is a primitive e-th root of unity modulo `p`. The degree of a
polynomial that kills the operator induced by `s` bounds the power of `p` that kills the cokernel of
the map of Kisin modules attached to an extension of a trivial lattice `C` by a lattice `Y`. The
file also shows that, if Γ maps onto G_p, tame charts exist for each ramification index e dividing
p^f − 1, when p does not divide f.

## Main definitions and results

* `New.Lift.TameChart.exists_z_smul_eq_sum_tameGen`: if a polynomial `q` over `ℤ_p` kills the
  operator β induced by `s`, then `q(s)` maps the Kisin module into `z` times
  `New.Lift.KummerChart.JumpLattice.kisinAinf`.
* `New.Lift.TameChart.killsCokernel_of_isKilledBy`: if `Y` is potentially crystalline and a monic
  `q` kills β on `Y`, then `p ^ κ` kills the cokernel, that is, multiplies the constants of `C` into
  the image, as soon as `m (deg q + 1) ≤ κ`, `e ≤ p ^ m` and `p` is large against `κ` and the jumps.
* `New.Lift.exists_tameChart`: tame charts exist.

Notions from other files:
* `New.Lift.WittFq`: The ring Λ = W(𝔽_{p^f}) of constants, 𝔽_{p^f} taken inside the tilt O^♭.
* `New.Period.linearFrob`: For s in inertia, `linearFrob ρ s 0` is the B-linear operator β on B ⊗ T
  (B = `Bmax`) that acts as s on the vectors fixed by the elements of Γ near 1.
* `New.Lift.KummerChart.Letter`: A letter is a unit i of 𝔽_{p^f}. The coefficient ring O carries an
  element ζ with ζ^{p^f−1} = 1, and the letter-i part of W(C^♭) ⊗ L is where ζ acts as [i].

## Relation to the literature

See `New.Congruences.Lifting.CupOrthogonalityBounds` for related work.
-/

namespace New.Lift

/-!
## Tame charts and the power of p killing the cokernel of Kisin modules

Idea of the proof of `New.Lift.TameChart.killsCokernel_of_isKilledBy`: start from a power `z ^ ν`,
`ν < e`, in the ideal of multipliers and lower the exponent one step at a time.
-/

section TameKiller

open _root_.GRHReadable.New.Lift.KummerChart _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Polynomial _root_.Polynomial _root_.LinearMap _root_.GRHReadable.New.PairingSide _root_.GRHReadable.New.Lift.KummerChart.PairingSide _root_.algebraMap

namespace TameChart

open scoped _root_.GRHReadable.TensorProduct _root_.TensorProduct

/-- Let `Γ` be a group over `G_p = Gal(ℚ̄_p/ℚ_p)`, `d` a tame chart for it, with tame generator `s`,
and `O` a finite free `ℤ_p`-algebra. A pairing side `S` consists of two lattices `Y` and `C` over
`O` with actions of `Γ` and an `O`-linear map from `C` to the crystalline cocycles of `Y`. It gives
the extension `Ỹ = S.extensionLattice` of `C`, with trivial action, by `Y`.

The hypothesis `IsKilledBy` says that `Y` is potentially crystalline and that `q`, a polynomial over
`ℤ_p` read over `O`, kills the operator `β` induced by `s` on `Bmax ⊗ Y`. Then `q * (X - 1)` kills
the operator `β` on `Bmax ⊗ Ỹ`. -/
lemma aeval_linearFrob_extensionLattice_eq_zero {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {q : ℤ_[p][X]} {S : d.PairingSide O}
    (hY_killed : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap ℤ_[p] O))) :
    aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) (q * (X - 1)) = 0 := by
  -- `β - 1` maps into `Bmax ⊗ Y`, as `β = 1` on the trivial quotient; and there `q(β) = 0`.
  obtain ⟨hY_crys, hq_zero⟩ := hY_killed
  have h_crys : IsPotentiallyCrystalline S.extensionLattice.ρ :=
    S.extensionLattice.inClass.isPotentiallyCrystalline
  set β : End Bmax (Bmax ⊗[ℤ_[p]] S.extensionLattice.Carrier) :=
    linearFrob S.extensionLattice.ρ d.tameGen 0
  let ι : S.Carrier →ₗ[ℤ_[p]] S.extensionLattice.Carrier :=
    LinearMap.inl ℤ_[p] S.Carrier S.paramLattice
  let π : S.extensionLattice.Carrier →ₗ[ℤ_[p]] S.trivialLattice.Carrier :=
    LinearMap.snd ℤ_[p] S.Carrier S.paramLattice
  refine LinearMap.ext fun y ↦ ?_
  have h_triv : linearFrob S.trivialLattice.ρ d.tameGen 0 = 1 := by
    simp [IsCrystalline.linearFrob_eq_one, isAdmissible_of_cyclotomicGp_zpow 0, isWeilPair_tameGen]
  have h_quot : π.baseChange Bmax (β y - y) = 0 := by
    simp [baseChange_linearFrob h_crys d.isWeilPair_tameGen
      S.trivialLattice.inClass.isPotentiallyCrystalline π (by simp [π, extensionRep]), h_triv, β]
  obtain ⟨x, hx⟩ : ∃ x : Bmax ⊗[ℤ_[p]] S.Carrier, ι.baseChange Bmax x = β y - y :=
    (lTensor_exact Bmax .inl_snd snd_surjective _).1 h_quot
  -- The inclusion of `Y` commutes with `β`, hence with its powers.
  have h_comm : Function.Semiconj (ι.baseChange Bmax) (linearFrob S.ρ d.tameGen 0) β :=
    baseChange_linearFrob hY_crys d.isWeilPair_tameGen h_crys ι (by simp [ι, extensionRep])
  have hqY : aeval (linearFrob S.ρ d.tameGen 0) q = 0 := by
    simpa [eval₂_map, coeffEnd, aeval_def] using hq_zero
  calc aeval β (q * (X - 1)) y
      = aeval β q (ι.baseChange Bmax x) := by simp [hx]
    _ = ι.baseChange Bmax (aeval (linearFrob S.ρ d.tameGen 0) q x) := by
      simp [aeval_eq_sum_range, End.pow_apply, h_comm.iterate_right _ x]
    _ = 0 := by simp [hqY]

/-- A tame chart `d` has an exponent `e`, prime to `p`, and an element `ξ = d.tameMultiplier` of
`Λ = W(𝔽_{p^f})` whose residue in `𝔽_{p^f}`, its `constantCoeff`, is a primitive `e`-th root of
unity. So, for a monic polynomial `Q` over `ℤ_p` and `ν ≤ e`, at most `deg Q` of the `k < ν` make
the residue of `Q(ξ ^ k) ∈ Λ` zero. -/
lemma count_constantCoeff_aeval_tameMultiplier_pow_le {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {Q : ℤ_[p][X]}
    (hQ : Q.Monic) {ν : ℕ} (hν : ν ≤ d.e)
    [DecidablePred fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0] :
    ν.count (fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0) ≤ Q.natDegree := by
  classical
  let red : ℤ_[p] →+* flatFq d.f := constantCoeff.comp (algebraMap ℤ_[p] (WittFq d.f))
  let bad : Finset ℕ := {k ∈ range ν | constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0}
  have h_roots : ∀ k ∈ bad, d.tameMultiplier.coeff 0 ^ k ∈ (Q.map red).roots := by
    simp +contextual [bad, red, aeval_def, hom_eval₂, eval_map, map_monic_ne_zero hQ,
      ← WittVector.constantCoeff_apply]
  have h_inj : Set.InjOn (fun k : ℕ ↦ d.tameMultiplier.coeff 0 ^ k) bad :=
    d.isPrimitiveRoot_tameMultiplier.injOn_pow.mono
      (coe_subset.2 ((filter_subset _ _).trans (range_mono hν)))
  calc ν.count (fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0)
      = #(bad.image fun k : ℕ ↦ d.tameMultiplier.coeff 0 ^ k) := by
        rw [Nat.count_eq_card_filter_range, card_image_of_injOn h_inj]
    _ ≤ (Q.map red).natDegree := card_le_degree_of_subset_roots (forall_mem_image.2 h_roots)
    _ ≤ Q.natDegree := natDegree_map_le

/-- Let `Γ` be a group over `G_p = Gal(ℚ̄_p/ℚ_p)`. Let `d` be a tame chart for it: a coordinate
`z ∈ A_inf` of exponent `e` prime to `p`, with an element `s` of inertia that multiplies `z` by a
constant `ξ`, a primitive `e`-th root of unity modulo `p`. Let `O` be a finite free `ℤ_p`-algebra
with its element `O.ζ`, `ζ ^ (p ^ f - 1) = 1`. Let `S` be a pairing side over `O`: lattices `Y`, `C`
with a map from `C` to the crystalline cocycles of `Y`, hence an extension `Ỹ` of the trivial
lattice `C` by `Y`. For a letter `i ∈ 𝔽_{p^f}ˣ`, the finite set `S.jumpSet i` holds the jumps of the
Hodge filtration of `Y` at the embeddings of `O` that send `O.ζ` to the Teichmüller lift of `i`.

Suppose that all these jumps are `≤ n`, that `Y` is potentially crystalline and that a monic `q`
over `ℤ_p` kills the operator induced by `s` on `Bmax ⊗ Y`; the last two conditions are
`IsKilledBy`, whose `0` is the power of Frobenius composed with `s`. If `e ≤ p ^ m`,
`m (deg q + 1) ≤ κ` and `n + κ + 2 < p`, then `S.KillsCokernel i κ 0`: multiplication by
`p ^ κ * E ^ 0 = p ^ κ`, `E` the generator of `ker θ`, kills the cokernel at `i`. -/
lemma killsCokernel_of_isKilledBy {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {n m : ℕ} {q : ℤ_[p][X]} {S : d.PairingSide O}
    (hY_killed : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap ℤ_[p] O)))
    (h_jumps : ∀ i : d.Letter, ∀ u ∈ S.jumpSet i, u ≤ n) (hq_monic : q.Monic)
    (he_le : d.e ≤ p ^ m) {κ : ℕ} {i : d.Letter} (h_small : n + κ + 2 < p)
    (h_cost : m * (q.natDegree + 1) ≤ κ) :
    S.KillsCokernel i κ 0 := by
  classical
  -- Start from `z ^ ν`, `ν < e`, in the ideal of modulus `p ^ (κ + 1)` and lower the exponent
  -- one step at a time. With `Q = q * (X - 1)`, the step from `k` is free if
  -- `Q(tameMultiplier ^ k)` is a unit and costs a factor `p ^ m` if not; at most `deg Q` steps are
  -- costly.
  obtain ⟨ν, hzν, hν_le⟩ : ∃ ν : ℕ, (∀ i : Letter, d.z.val ^ ν ∈ S.liftIdeal (p ^ (κ + 1)) 0 i) ∧
      (p - 1) * ν ≤ d.e * (n + κ) :=
    exists_z_pow_mem_liftIdeal h_jumps κ
  have hν : ν < d.e := by nlinarith [NeZero.pos d.e, (by omega : n + κ < p - 1)]
  let Q : ℤ_[p][X] := q * (X - Polynomial.C 1)
  have hQ_kills : aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) Q = 0 := by
    simpa only [Q, C_1] using aeval_linearFrob_extensionLattice_eq_zero hY_killed
  let bad (k : ℕ) : Prop := constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0
  have h_count : m * (ν + 1).count bad ≤ κ := by
    have h_deg : (ν + 1).count bad ≤ Q.natDegree :=
      count_constantCoeff_aeval_tameMultiplier_pow_le (hq_monic.mul (monic_X_sub_C 1)) hν
    grw [h_deg, natDegree_mul_le, natDegree_X_sub_C, h_cost]
  suffices descent : ∀ k < d.e, ∀ t : ℕ, m * (k + 1).count bad + t ≤ κ →
      p ^ t * d.z.val ^ k ∈ S.liftIdeal (p ^ (κ + 1)) 0 i → S.KillsCokernel i κ 0 from
    descent ν hν 0 h_count (by simpa using hzν i)
  intro k hk t ht h_ideal
  induction k generalizing t with
  | zero =>
    -- As `t ≤ κ`, `p ^ κ` lies in the ideal, and Nakayama's lemma removes the modulus.
    refine killsCokernel_of_p_pow_mem_liftIdeal (Ideal.mem_of_dvd _ ?_ h_ideal)
    simpa using pow_dvd_pow (p : Ainf) (le_of_add_le_right ht)
  | succ k ih =>
    rw [Nat.count_succ] at ht
    split_ifs at ht with h_bad
    · -- Costly step: going down from `z ^ (k + 1)` to `z ^ k` costs `v_p(k + 1) + 1` factors `p`,
      -- at most `m` since `k + 1 < p ^ m`.
      have h_val : padicValNat p (k + 1) < m :=
        (padicValNat_le_nat_log (k + 1)).trans_lt
          (Nat.log_lt_of_lt_pow (by simp) (hk.trans_le he_le))
      have h_down : p ^ (t + padicValNat p (k + 1) + 1) * d.z.val ^ k ∈
          S.liftIdeal (p ^ (κ + 1)) 0 i :=
        p_pow_mul_z_pow_pred_mem_liftIdeal k.succ_pos h_ideal
      have h_lower : p ^ (t + m) * d.z.val ^ k ∈ S.liftIdeal (p ^ (κ + 1)) 0 i :=
        Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _) h_down
      exact ih hk.le (t + m) (by lia) h_lower
    · -- Free step: `Q(tameMultiplier ^ (k + 1))` is a unit.
      have h_unit : IsUnit (algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q)) :=
        (isUnit_of_coeff_zero_ne_zero _ h_bad).map _
      have h_mul : algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q) *
          (p ^ t * d.z.val ^ k) ∈ S.liftIdeal (p ^ (κ + 1)) 0 i :=
        aeval_tameMultiplier_pow_mul_mem_liftIdeal hQ_kills (eval_mul_X_sub_C 1) h_ideal
      have h_lower : p ^ t * d.z.val ^ k ∈ S.liftIdeal (p ^ (κ + 1)) 0 i :=
        (Ideal.unit_mul_mem_iff_mem _ h_unit).1 h_mul
      exact ih hk.le t ht h_lower

end TameChart

end TameKiller

/-!
## Existence of tame Kummer charts of given ramification index
-/

section TameChartExists

open _root_.GRHReadable.New.Period _root_.WittVector _root_.GRHReadable.New.Selmer _root_.NeZero _root_.GRHReadable.Function _root_.Function _root_.PadicComplex _root_.QuotientGroup

/-- Let `f` be a positive integer prime to `p`, let `e` divide `p ^ f - 1`, and let `ϖ ^ e = p` in
`ℚ̄_p`. The elements of `Gp p = Gal(ℚ̄_p/ℚ_p)` that fix `ϖ` and the image of the Witt vectors
`W(𝔽_{p^f})` in `A_inf` (`FixesLambda f`) form an open normal subgroup of index prime to `p`. -/
lemma exists_normal_fixer_index_coprime {p e : ℕ} [hp : ThePrime p] {f : ℕ+} (hf : ¬p ∣ f)
    (he : e ∣ p ^ f.val - 1) {ϖ : PadicAlgCl p} (hϖ : ϖ ^ e = p) :
    ∃ U : OpenSubgroup (Gp p),
      (∀ g : Gp p, g ∈ U ↔ FixesLambda f g ∧ g ϖ = ϖ) ∧ U.Normal ∧ U.index.Coprime p := by
  -- `U` is the stabiliser of `ϖ` in the fixer `V` of the `N`-th roots of unity, `N = p ^ f - 1`.
  -- The exponent of `G_p / U` divides `f * N`, which is prime to `p`.
  have hN : ¬p ∣ p ^ f.val - 1 := not_dvd_pow_sub_one
  have ϖ_ne : ϖ ≠ 0 :=
    ne_zero_pow (ne_zero_of_dvd_ne_zero (NeZero.ne _) he) (hϖ.trans_ne (NeZero.ne _))
  set N : ℕ := p ^ f.val - 1
  have quot_pow (g : Gp p) : (g ϖ / ϖ) ^ N = 1 := by
    obtain ⟨m, hm⟩ := he
    simp [hm, hϖ, pow_mul, div_pow, ← map_pow, hp.out.ne_zero]
  let V : Subgroup (Gp p) := (cyclotomicCharMod (Γ := Gp p) (PadicAlgCl p) N).ker
  have mem_V {g : Gp p} : g ∈ V ↔ ∀ ζ : PadicAlgCl p, ζ ^ N = 1 → g ζ = ζ := by
    simpa [V, Units.val_eq_one] using
      cyclotomicCharMod_eq_iff (Ω := PadicAlgCl p) (N := N) (g := g) (a := 1)
  let U : OpenSubgroup (Gp p) := ⟨V, isOpen_ker_cyclotomicCharMod.out⟩ ⊓
    ⟨MulAction.stabilizer (Gp p) ϖ, isLocalGalois_padic.isOpen_stabilizer ϖ⟩
  have mem_U {g : Gp p} : g ∈ U ↔ g ∈ V ∧ g ϖ = ϖ := .rfl
  -- An element `n` of `U` fixes `ϖ` and the root of unity `g⁻¹ ϖ / ϖ`, so it fixes `g⁻¹ ϖ`.
  have U_normal : U.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    obtain ⟨hn_V, hn_ϖ⟩ := mem_U.mp hn
    have h_fix : n (g.symm ϖ / ϖ) = g.symm ϖ / ϖ := mem_V.mp hn_V _ (quot_pow g.symm)
    refine mem_U.mpr ⟨(MonoidHom.normal_ker _).conj_mem n hn_V g, ?_⟩
    simpa [← g.eq_symm_apply, hn_ϖ, ϖ_ne] using h_fix
  -- An element of `V` multiplies `ϖ` by the root of unity `g ϖ / ϖ`, which it fixes.
  have pow_mem_U {g : Gp p} (hg : g ∈ V) : g ^ N ∈ U := by
    have pow_apply_varpi (n : ℕ) : (g ^ n) ϖ = (g ϖ / ϖ) ^ n * ϖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, mem_V.mp hg _ (quot_pow g),
          pow_succ, mul_assoc, div_mul_cancel₀ _ ϖ_ne]
    exact mem_U.mpr ⟨pow_mem hg N, by rw [pow_apply_varpi, quot_pow, one_mul]⟩
  -- Every `g` raises a root of unity `ζ` to some power `p ^ n`, and `p ^ f ≡ 1`, so `g ^ f ∈ V`.
  have pow_mem_V (g : Gp p) : g ^ f.val ∈ V := by
    refine mem_V.mpr fun ζ hζ ↦ ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, g ζ = ζ ^ p ^ n := exists_apply_eq_pow hN hζ g
    have pow_apply (j : ℕ) : (g ^ j) ζ = ζ ^ (p ^ j) ^ n := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, AlgEquiv.mul_apply, hn, map_pow, ih, ← pow_mul, pow_succ, mul_pow]
    have h_mod : (p ^ f.val) ^ n ≡ 1 ^ n [MOD N] := (Nat.modEq_sub one_le).pow n
    rw [pow_apply, pow_eq_pow_of_modEq h_mod hζ, one_pow, pow_one]
  -- `f * N` kills the finite group `G_p / U`, whose order then divides a power of `f * N`.
  have h_exp (x : Gp p ⧸ U.toSubgroup) : x ^ (f.val * N) = 1 := by
    obtain ⟨g, rfl⟩ := mk_surjective x
    rw [← mk_pow, eq_one_iff, pow_mul]
    exact pow_mem_U (pow_mem_V g)
  have h_pgroup : IsPGroup (f * N) (Gp p ⧸ U.toSubgroup) := fun x ↦ ⟨1, by simpa using h_exp x⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, U.index ∣ (f * N) ^ m := by
    simpa [Subgroup.index_eq_card] using h_pgroup.exists_card_dvd_pow
  have h_coprime : p.Coprime (f * N) := hp.out.coprime_iff_not_dvd.2 (hp.out.not_dvd_mul hf hN)
  refine ⟨U, fun g ↦ ?_, U_normal, .of_dvd_left hm (h_coprime.symm.pow_left m)⟩
  rw [mem_U, mem_V, fixes_roots_iff_fixesLambda]

/-- A chart is given by constants `W(𝔽_{p^f})`, an exponent `e` and an element `ϖ^♭` of the tilt of
`O_{ℂ_p}`, with coordinate `z = [ϖ^♭]`. If `ϖ ^ e = p`, some chart with the given `f` and `e` has
a `ϖ^♭` that untilts to `ϖ`. -/
lemma exists_chart_untilt_varpiFlat_eq {p e : ℕ} [ThePrime p] (f : ℕ+) {ϖ : OC} (hϖ : ϖ ^ e = p) :
    ∃ c : Chart, c.f = f ∧ c.e = e ∧ c.varpiFlat.untilt = ϖ := by
  obtain ⟨_, -, charts⟩ := exists_chart_of_pow_mul_eq_neg f (x := ϖ) (e := e) (-1) (by simp [hϖ])
  obtain ⟨c, hc_f, -, hc_untilt, hc_e, -⟩ := charts (-1) (by simp)
  exact ⟨c, hc_f, hc_e, hc_untilt⟩

/-- Inertia is transitive on towers of roots of `p`: if `ϖ^♭` of a chart `c` (with coordinate
`z = [ϖ^♭]`) and `x` both untilt to `e`-th roots of `p`, an element of inertia maps `z` to `[x]`. -/
lemma exists_inertia_smul_z_eq_teichmuller {p : ℕ} [ThePrime p] (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) {x : OFlat}
    (hx_untilt_pow : x.untilt ^ c.e = p) :
    ∃ s ∈ inertiaGroup (Gp p) (intQpBar p), s • c.z.val = teichmuller p x := by
  have h_trans {a b : PadicAlgCl p} {n : ℕ} (hn : 0 < n) (ha : a ^ n = p) (hb : b ^ n = a ^ n) :
      ∃ g ∈ inertiaGroup (Gp p) (intQpBar p), g • a = b :=
    isLocalGalois_padic.exists_inertia_smul_eq_of_pow_eq isUniformiser_ell hn (by simpa) hb
  rw [c.z_eq_teichmuller]
  exact exists_smul_teichmuller_eq _ h_trans c.varpiFlat x c.e (by simp [hc_untilt_pow])
    (hx_untilt_pow.trans hc_untilt_pow.symm)

/-- An element of inertia fixes the constants `W(𝔽_{p^f})`. -/
lemma fixesLambda_of_mem_inertiaGroup {p : ℕ} [ThePrime p] (f : ℕ+) {g : Gp p}
    (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) : FixesLambda f g :=
  (fixes_roots_iff_fixesLambda g).1 (apply_eq_self_of_mem_inertiaGroup not_dvd_pow_sub_one hg)

/-- Let `ϖ^♭` of the chart `c` (with coordinate `z = [ϖ^♭]` and exponent `e`) untilt to an `e`-th
root of `p`, and let `a ∈ 𝔽_{p^f}` be an `e`-th root of unity. Then an element of inertia multiplies
`z` by the constant `[a]`. -/
lemma exists_inertia_smul_z_eq_teichmuller_mul {p : ℕ} [ThePrime p] (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) {a : flatFq c.f} (ha : a ^ c.e = 1) :
    ∃ s ∈ inertiaGroup (Gp p) (intQpBar p),
      s • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a) * c.z.val := by
  have h_root : (a * c.varpiFlat : OFlat).untilt ^ c.e = p := by
    simp [← hc_untilt_pow, ← map_pow, mul_pow, ← Subring.coe_pow, ha]
  have h_teich :
      algebraMap (WittFq c.f) Ainf (teichmuller p a) = teichmuller p (a : OFlat) := by
    change _ = teichmuller p (algebraMap (flatFq c.f) OFlat a)
    simp [RingHom.algebraMap_toAlgebra]
  simpa [h_teich, map_mul, c.z_eq_teichmuller] using
    exists_inertia_smul_z_eq_teichmuller c hc_untilt_pow h_root

/-- If `g` fixes the constants `W(𝔽_{p^f})` of the chart `c` and multiplies its coordinate `z` by a
constant `ξ`, then `g ^ n` multiplies `z` by `ξ ^ n`. -/
lemma pow_smul_z_eq_pow_mul {p : ℕ} [ThePrime p] {c : Chart} {g : Gp p} {ξ : WittFq c.f}
    (hg : FixesLambda c.f g) (hz : g • c.z.val = algebraMap (WittFq c.f) Ainf ξ * c.z.val)
    (n : ℕ) : g ^ n • c.z.val = algebraMap (WittFq c.f) Ainf (ξ ^ n) * c.z.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, smul_mul', hg, hz, pow_succ, map_mul, mul_assoc]

/-- An `e`-th root `ϖ` of `p` in `ℚ̄_p`, `e ≠ 0`, is an element of the ring of integers of `ℂ_p`. -/
lemma exists_coe_eq_of_pow_eq_p {p e : ℕ} [ThePrime p] (he : e ≠ 0) {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) : ∃ ϖ' : OC, ϖ'.val = ϖ ∧ ϖ' ^ e = p := by
  have h_norm : ‖ϖ‖ ≤ 1 := by
    simpa [← pow_le_one_iff_of_nonneg (norm_nonneg ϖ) he, ← norm_pow, hϖ] using norm_p_lt_one.le
  exact ⟨⟨ϖ, by simpa using h_norm⟩, rfl, Subtype.ext (by simp [coe_eq, ← map_pow, hϖ])⟩

/-- Let the structure map `Γ → G_p = Gal(ℚ̄_p/ℚ_p)` be surjective and `f` a positive integer prime
to `p`. Let `e` divide `p ^ f - 1`, so that `𝔽_{p^f}` contains a primitive `e`-th root of unity.
Then there is a tame chart for `Γ` of exponent (ramification index) `e`. -/
lemma exists_tameChart {p e : ℕ} [hp : ThePrime p] [Γ : GroupOverGp p]
    (hsurj : Surjective Γ.overGp.toGp) (f : ℕ+) (hf : ¬p ∣ f) (he : e ∣ p ^ f.val - 1) :
    ∃ d : TameChart Γ, d.e = e := by
  -- Idea: take the chart at a root `ϖ` of `X ^ e - p` and let `U` be the fixer of `ϖ` and of the
  -- constants. Inertia permutes the towers of roots of `p`; this gives the Kummer elements and the
  -- tame generator `s`.
  have : NeZero e := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne (p ^ f.val - 1)) he⟩
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : PadicAlgCl p, ϖ ^ e = p := IsSepClosed.exists_pow_nat_eq _ e
  obtain ⟨a, ha⟩ : ∃ a : flatFq f, IsPrimitiveRoot a e :=
    (HasEnoughRootsOfUnity.of_dvd (flatFq f) he).prim
  obtain ⟨U, hU, U_normal, index_coprime⟩ : ∃ U : OpenSubgroup (Gp p),
      (∀ g : Gp p, g ∈ U ↔ FixesLambda f g ∧ g ϖ = ϖ) ∧ U.Normal ∧ U.index.Coprime p :=
    exists_normal_fixer_index_coprime hf he hϖ
  obtain ⟨ϖ', h_coe, hϖ'⟩ : ∃ ϖ' : OC, ϖ'.val = ϖ ∧ ϖ' ^ e = p :=
    exists_coe_eq_of_pow_eq_p (NeZero.ne e) hϖ
  obtain ⟨c, rfl, rfl, h_untilt⟩ : ∃ c : Chart, c.f = f ∧ c.e = e ∧ c.varpiFlat.untilt = ϖ' :=
    exists_chart_untilt_varpiFlat_eq f hϖ'
  have hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p := by rw [h_untilt, hϖ']
  have mem_U {g : Gp p} : g ∈ U ↔ c.FixesThetaZ g := by
    rw [hU g]
    exact and_congr_right' (by simp [c.z_eq_teichmuller, h_untilt, h_coe, Subtype.ext_iff])
  -- An inertial `t` with `t z = [ε] ^ l z` fixes the constants, and `θ z` since `θ [ε] = 1`.
  have exists_kummer (l : ℕ) :
      ∃ t : Γ, toGp t ∈ U ∧ toGp t • c.z.val = teichmuller p epsTilt ^ l * c.z := by
    obtain ⟨t, ht_inertia, ht⟩ := hsurj.exists.1
      (exists_inertia_smul_z_eq_teichmuller c hc_untilt_pow
        (x := epsTilt ^ l * c.varpiFlat) (by simp [hc_untilt_pow]))
    have hz : toGp t • c.z.val = teichmuller p epsTilt ^ l * c.z := by
      rw [ht, map_mul, map_pow, c.z_eq_teichmuller]
    exact ⟨t, mem_U.2 ⟨fixesLambda_of_mem_inertiaGroup c.f ht_inertia,
      by simp [← theta_smul, hz]⟩, hz⟩
  let kummer : KummerChart Γ :=
    { chart := c
      subgroup := .comap toGp U
      index_coprime := by rwa [U.index_comap_of_surjective hsurj]
      fixes g := mem_U.1 g.property
      isChartOf := hsurj.forall.2 fun g hg ↦ ⟨⟨g, mem_U.2 hg⟩, rfl⟩
      nearOne_le := by
        rw [Filter.map_top, Filter.le_principal_iff, Subgroup.coe_subtype, Subtype.range_coe]
        exact Filter.preimage_mem_comap U.mem_nhds_one
      exists_smul_z l := by simpa using exists_kummer l }
  -- The tame generator `s` multiplies `z` by the root of unity `[a]` of order `e`.
  obtain ⟨s, hs_inertia, hz⟩ : ∃ s : Γ, toGp s ∈ inertiaGroup (Gp p) (intQpBar p) ∧
      toGp s • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a) * c.z.val :=
    hsurj.exists.1 (exists_inertia_smul_z_eq_teichmuller_mul c hc_untilt_pow ha.pow_eq_one)
  have h_pow_z (n : ℕ) :
      toGp (s ^ n) • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a ^ n) * c.z.val := by
    simpa using pow_smul_z_eq_pow_mul (fixesLambda_of_mem_inertiaGroup c.f hs_inertia) hz n
  exact ⟨{ kummer with
    tameMultiplier := teichmuller p a
    tameGen := s
    isPrimitiveRoot_tameMultiplier := ha
    tameGen_pow_smul_z := h_pow_z
    isWeilPair_tameGen := isWeilPair_zero_iff.2 hs_inertia
    fixesLambda_tameGen_pow n := by
      rw [map_pow]
      exact fixesLambda_of_mem_inertiaGroup c.f (pow_mem hs_inertia n)
    ϖ := ϖ
    apply_varpi g := ((hU (toGp g.val)).1 g.property).2
    varpi_pow_eq := hϖ
    tame h := not_dvd_pow_sub_one (h.trans he)
    normal := U_normal.comap _ }, rfl⟩

end TameChartExists

end New.Lift
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CupOrthogonalityBounds
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_addVal _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift.KummerChart end GRHReadable.New.Lift.KummerChart
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# From sides to lattices: few low jumps, b-letters and tame types

Bounds for the power of p that makes the crystalline cocycles `New.Period.crysCocycles` of a lattice
L orthogonal (`New.Lift.cupOrthogonal`, under cup product) to a class of lattices
`New.Lift.InClass`. The class is given by admissibility, jump sets and polynomials that kill
inertia. The estimates themselves are proved for sides (`New.Lift.KummerChart.PairingSide`) over a
Kummer chart `New.Lift.KummerChart`. This file passes to lattices.

* `New.Lift.KummerChart.universalSide`,
  `New.Lift.KummerChart.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary`: the side of all
  crystalline cocycles of L, and orthogonality from the relation
  `New.Lift.Pairing.IsScaledCupCoboundary` for all paired sides.
* `New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le`: the defect `New.Lift.dualDefect` is 0
  if there is no small negative jump, and is bounded if there are few low jumps.
* `New.Lift.KummerChart.hasCupExponent_any_pattern`,
  `New.Lift.KummerChart.hasCupExponent_sparse_thick`: explicit exponents (`New.Lift.HasCupExponent`)
  for any pattern of b-letters and for sparse b-letters.
* `New.Lift.hasCupExponent_of_isTameType`: an explicit exponent for tame inertial types
  (`New.Lift.IsTameType`).

Jumps lie in windows `New.Lift.FitsWindows` = [−η, η] ∪ ε[b, b + W]. An embedding g of O lies
over the letter i if g ζ = θ(ω(i)), where ζ is a root of unity in O and ω(i) is the Teichmüller lift
of i. The jump set `New.Lift.KummerChart.letterJumps` at i collects 0 and the sets U g for the g
over i.

Notions from other files:
* `New.Lift.KummerChart.LetterRoot`: The elements ζ of O with ζ^q = 1, where q = p^f − 1 is the
  number of letters of the chart.
* `New.Lift.KummerChart.Letter`: The letters of a Kummer chart: the multiplicative group of the
  field with p^f elements in the tilt of the ring of integers of C_p.
* `New.Period.theta`: Fontaine's ring homomorphism θ from A_inf to the ring of integers of C_p,
  sending the Teichmüller lift [x] to x^♯.

## Relation to the literature

Over Q_p, take potentially crystalline lattices of tame inertial type with weights in two windows
small against p. For these, a power of p makes Bloch–Kato classes cup to zero with those of
congruent dual lattices. The exponent, used in the Selmer bound, depends on the sizes of the types
and windows but not on the ramification index. Small ramification, the tame potentially
Barsotti–Tate case and Kisin modules with descent data for generic tame types are treated in the
literature. Related work: Iovita–Marmora, Continuity of the finite Bloch–Kato cohomology, 2015;
Nekovář, Compatibility of arithmetic and algebraic local constants II, 2018; Le–Le Hung–Levin–Morra,
Local models for Galois deformation rings, 2023.

Work over unramified p-adic fields with p ≥ 5, where p divides no non-zero integer near 0 or the
large weights. There, crystalline classes modulo those cupping to zero with congruent dual lattices
have length O(1 + large weight/p) per low weight plus O(rank × (window width + 1)), times the
residue degree and the length of O/p, and zero length absent small negative weights. This bounds the
loss above p in the Selmer bound. No loss for weights below p−1, exact Breuil–Kisin sequences for
weights of one sign, and torsion located by weights modulo p are known in the literature. Related
work: Iovita–Marmora, Continuity of the finite Bloch–Kato cohomology, 2015; Čoupek–Gazaki–Marmora,
Exactness of Breuil–Kisin functors, 2026; Gao–Liu, Integral filtered Sen theory and applications,
2024.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.Function _root_.Function _root_.IsLocalRing _root_.Module.IsLocalRing _root_.Topology _root_.GRHReadable.New.Selmer _root_.Filter

variable {p : ℕ} [l : ThePrime p] [Γ : GroupOverGp p] {O : Type} [CommRing O] {r N : ℕ}
  [PadicIntegerRing O p] {L : GalLattice O Γ}
  {U U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} (k : KummerChart Γ) (ζ : k.LetterRoot O)

/-- The jumps at the letter `i` are `0` and the elements of the sets `U g` of the embeddings `g`
with `g ζ = theta (k.letterTeich i)`, the image under `theta` of the Teichmüller lift of `i`. -/
lemma KummerChart.mem_letterJumps {i : k.Letter} {u : ℤ} :
    u ∈ k.letterJumps ζ U i ↔
      u = 0 ∨ ∃ g : O →ₐ[ℤ_[p]] ℂ_[p], g ζ = (theta (k.letterTeich i) : ℂ_[p]) ∧ u ∈ U g := by
  simp [letterJumps]

/-- If the sets `U g` of all embeddings `g` lie in a window `[-η, η] ∪ ε [b, b + W]`, then so does
the jump set `letterJumps` at each letter. -/
lemma KummerChart.fitsWindows_letterJumps {η b W : ℕ} {ε : ℤˣ}
    (hU : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], FitsWindows η ε b W (U g)) (i : k.Letter) :
    FitsWindows η ε b W (k.letterJumps ζ U i) := by
  grind [mem_letterJumps]

/-- Let `P` pair the lattices of the sides `S` and `S'`. The jumps at the letter `i` of the side
`P.tateDualSide` of the Tate dual of their tensor product are `0` and the `-(v + v') - 1`, with `v`
and `v'` jumps of `S` and `S'` at `i`; so a common bound `B ≥ 0` for these bounds its jump set. -/
lemma KummerChart.le_of_mem_jumpSet_tateDualSide {S S' : k.PairingSide ⟨O, ζ⟩}
    (P : S.SidePairing S') {i : k.Letter} {B : ℤ} (hB : 0 ≤ B)
    (h_le : ∀ v ∈ S.jumpSet i, ∀ v' ∈ S'.jumpSet i, -(v + v') - 1 ≤ B)
    (u : ℤ) (hu : u ∈ P.tateDualSide.jumpSet i) : u ≤ B := by
  simp only [mem_insert, mem_image, mem_image₂] at hu
  grind

/-- For `q > 1`, the least common multiple of the `q ^ i - 1` for `1 ≤ i ≤ r` is at most
`q ^ r ^ 2`. -/
lemma lcm_pow_sub_one_le {q : ℕ} (hq : 1 < q) (r : ℕ) :
    ((Icc 1 r).lcm fun i : ℕ ↦ q ^ i - 1) ≤ q ^ r ^ 2 := by
  calc ((Icc 1 r).lcm fun i ↦ q ^ i - 1) ≤ ∏ i ∈ Icc 1 r, (q ^ i - 1) :=
        Nat.le_of_dvd (prod_pos fun i hi ↦ Nat.sub_pos_of_lt (Nat.one_lt_pow (by grind) hq))
          (lcm_dvd_prod _ _)
    _ ≤ ∏ _ ∈ Icc 1 r, q ^ r :=
        prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun i hi ↦ (Nat.sub_le _ _).trans (Nat.pow_le_pow_right hq.le (by grind))
    _ = q ^ r ^ 2 := by simp [← pow_mul, sq]

/-- Let `Γ → Gp p = Gal(ℚ̄_p / ℚ_p)` be an open embedding and `F` a filter on `Γ` whose sets contain
the subgroup `k.subgroup` of the chart. Let the lattices `Y` with property `Q` lie in
`InClass F ⊥ U` and `L` in `InClass F ⊥ U'`. Let `x` be a crystalline cocycle of `L` such that, for
all such `Y`, all pairings `P` and all crystalline cocycles `c` of `Y`, the cup product of `c` and
`p ^ e • x` is a coboundary. Then `p ^ e • x` lies in the annihilator `cupOrthogonal Q L` of these
lattices under cup products. -/
lemma KummerChart.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary [TopologicalSpace Γ]
    (k : KummerChart Γ) (ζ : k.LetterRoot O) (ho : IsOpenEmbedding Γ.overGp.toGp)
    {F : Filter Γ} (hF : Filter.map k.subgroup.subtype ⊤ ≤ F)
    {Q : GalLattice O Γ → Prop} (hQ : Q ≤ InClass F ⊥ U) (hL : InClass F ⊥ U' L) (e : ℕ)
    (x : crysCocycles L.ρ)
    (h_cup : ∀ (Y : GalLattice O Γ) (hY : Q Y)
      (P : (k.universalSide ζ hF (hQ Y hY)).SidePairing (k.universalSide ζ hF hL))
      (c : crysCocycles Y.ρ), P.IsScaledCupCoboundary e c x) :
    (p : O) ^ e • (x : Γ → L) ∈ cupOrthogonal Q L :=
  fun Y P hY y hy ↦ mod_cast h_cup Y hY P ⟨y, hy⟩ ho

/-- Let `Γ → Gp p` be injective. Restricting a lattice `Y` to the subgroup `k.subgroup` of a chart
does not change the operator `linearFrob` of `(s, m)` on the potentially crystalline periods. -/
lemma KummerChart.linearFrob_comp_subtype (h_inj : Injective Γ.overGp.toGp)
    (Y : GalLattice O Γ) (s : k.subgroup) (m : ℕ) :
    linearFrob (MonoidHom.comp Y.ρ k.subgroup.subtype) s m = linearFrob Y.ρ s m := by
  have Dpcris_eq : Dpcris (MonoidHom.comp Y.ρ k.subgroup.subtype) = Dpcris Y.ρ := by
    rw [Dpcris, Dpcris, ← map_nearOne k.subgroup.subtype h_inj OverGp.isOpen_range]
    rfl
  rw [linearFrob, linearFrob, Dpcris_eq]
  rfl

/-- Let `Γ → Gp p` be bijective, let `d` be a tame chart with subgroup `d.subgroup` and ramification
index `d.e`, and let `Y` be potentially crystalline. The elements `s` of inertia
(`IsWeilPair (toGp s) 0`) act on the periods of `Y` by `linearFrob Y.ρ s 0`. If `X ^ d.e - 1` kills
all these operators (`IsKilledBy`), then those of inertia elements in `d.subgroup` are trivial. -/
lemma TameChart.linearFrob_eq_one (d : TameChart Γ) (h_bij : Bijective Γ.overGp.toGp)
    {Y : GalLattice O Γ} (hY : IsPotentiallyCrystalline Y.ρ)
    (h_killed : ∀ s : Γ, IsWeilPair (toGp s) 0 → IsKilledBy Y.ρ s 0 (X ^ d.e - 1))
    (s : d.subgroup) (hs : IsWeilPair (toGp (s : Γ)) 0) : linearFrob Y.ρ s 0 = 1 := by
  -- On inertia `β = linearFrob Y.ρ · 0` is a homomorphism with open kernel that is killed by `d.e`.
  -- By tame inertia theory it is trivial on the stabiliser of the root `d.ϖ` of the uniformiser
  -- in inertia, which contains the inertia elements of `d.subgroup`.
  let J : Γ.G ≃* Gp p := .ofBijective toGp h_bij
  have toGp_symm (g : Gp p) : toGp (J.symm g) = g := J.apply_symm_apply g
  have weil (g : inertiaGroup (Gp p) (intQpBar p)) : IsWeilPair (toGp (J.symm g)) 0 := by
    simpa only [toGp_symm] using isWeilPair_zero_iff.2 g.prop
  let β : inertiaGroup (Gp p) (intQpBar p) →* End Bmax (TensorProduct ℤ_[p] Bmax Y) :=
    { toFun g := linearFrob Y.ρ (J.symm g) 0
      map_one' := by simpa using linearFrob_pow hY d.isWeilPair_tameGen 0
      map_mul' g g' := by simpa using linearFrob_mul hY (weil g) (weil g') }
  have ker_open : β.ker.IsOpen := by
    refine β.ker.isOpen_of_mem_nhds (g := 1) ?_
    filter_upwards [continuous_subtype_val.tendsto 1
      (mem_comap'.1 hY.eventually_linearFrob_eq_one)] with g hg using hg (toGp_symm g) (weil g)
  have β_pow (g : inertiaGroup (Gp p) (intQpBar p)) : β g ^ d.e = 1 := by
    simpa [β, sub_eq_zero] using (h_killed _ (weil g)).2
  have stabilizer_le : MulAction.stabilizer (inertiaGroup (Gp p) (intQpBar p)) d.ϖ ≤ β.ker :=
    (isLocalGalois_padic.tame_inertia isUniformiser_ell (valuation_natCast_eq_one d.tame)
      d.varpi_pow_eq β ker_open β_pow).left
  simpa [β] using (stabilizer_le (d.apply_varpi s) : β ⟨J s, isWeilPair_zero_iff.1 hs⟩ = 1)

/-- Descent along a tame chart. Let `Γ → Gp p` be a surjective open embedding, `F` any filter on
`Γ`, and `d` a tame chart with subgroup `d.subgroup` and ramification index `d.e`. Let the lattice
`Y` lie in `InClass F K U`: its periods fixed near `1` and on a set of `F` span, its jumps at each
embedding `g` lie in `U g`, and each polynomial allowed by `K s` kills `s` on the periods, for `s`
in inertia. If `K s` allows `X ^ d.e - 1` at every `s` in inertia, then `Y` is crystalline over
`d.subgroup` with jumps in `U`: it lies in the class of the filter of the sets containing
`d.subgroup` and the empty relation `⊥`. -/
lemma TameChart.inClass_of_pow_sub_one [TopologicalSpace Γ]
    (ho : IsOpenEmbedding Γ.overGp.toGp) {F : Filter Γ}
    (d : TameChart Γ) (h_surj : Surjective Γ.overGp.toGp)
    {K : Γ → O[X] → Prop} (hK : ∀ s : Γ, IsWeilPair (toGp s) 0 → K s (X ^ d.e - 1))
    (Y : GalLattice O Γ) (hY : InClass F K U Y) : InClass (map d.subgroup.subtype ⊤) ⊥ U Y := by
  have h_inertia (s : d.subgroup) (hs : IsWeilPair (toGp s) 0) :
      linearFrob (MonoidHom.comp Y.ρ d.subgroup.subtype) s 0 = 1 := by
    rw [d.linearFrob_comp_subtype ho.injective, d.linearFrob_eq_one ⟨ho.injective, h_surj⟩
      hY.isPotentiallyCrystalline (fun t ht ↦ hY.isKilledBy_of_isWeilPair (hK t ht) ht) s hs]
  -- A potentially crystalline lattice on which inertia acts trivially is crystalline.
  have h_adm : IsAdmissible Y.ρ (map d.subgroup.subtype ⊤) :=
    (isAdmissible_comp_iff d.subgroup.subtype OverGp.isOpen_range).1
      ((hY.isPotentiallyCrystalline.comp d.subgroup.subtype).isCrystalline_of_inertia_fixes
        h_inertia)
  exact ⟨h_adm.mono (sup_le d.nearOne_le le_rfl), hY.mem_of_jump_ne_zero, fun _ _ ↦ False.elim⟩

/-- If `Γ` maps onto `Gp p` and the number `r` is less than the prime `p`, there is a tame chart
whose ramification index is the least common multiple of the `p ^ i - 1` for `1 ≤ i ≤ r`. -/
lemma exists_tameChart_e_eq_lcm (h_surj : Surjective Γ.overGp.toGp) (hr : r < p) :
    ∃ d : TameChart Γ, d.e = (Icc 1 r).lcm fun i : ℕ ↦ p ^ i - 1 := by
  refine exists_tameChart h_surj ⟨r.factorial, r.factorial_pos⟩
    (fun h_dvd ↦ hr.not_ge (l.out.dvd_factorial.1 h_dvd)) (Finset.lcm_dvd fun i hi ↦ ?_)
  exact Nat.pow_sub_one_dvd_pow_sub_one p (Nat.dvd_factorial (by grind) (mem_Icc.1 hi).2)

/-- The number `differentBound` of a tame chart is at most `1`, since `p` does not divide the
ramification index. -/
lemma TameChart.differentBound_le_one (d : TameChart Γ) : d.differentBound ≤ 1 := by
  grind [KummerChart.differentBound, padicValNat.eq_zero_of_not_dvd d.tame]

/-- If `b + n < q`, then `q` divides no nonzero integer within distance `n` of `0`, `b` or `-b`. -/
lemma noMultipleNear_of_add_lt {q n b : ℕ} (h_lt : b + n < q) : NoMultipleNear q n b :=
  fun _ hy_ne hy_near h_dvd ↦ hy_ne (Int.eq_zero_of_abs_lt_dvd h_dvd (by grind))

/-- An element of `[-η, η] ∪ ε [b, b + W]` is at most `b + W + η`. -/
lemma FitsWindows.le_add_add {η b W : ℕ} {ε : ℤˣ} {V : Finset ℤ}
    (hV : FitsWindows η ε b W V) {u : ℤ} (hu : u ∈ V) : u ≤ b + W + η := by
  grind

/-- Let the set `V` lie in `[-η, η] ∪ -ε [b, b + W]` and `V'` in `[-η, η] ∪ ε [b, b + W]`, for a
sign `ε`. At most one of `v ∈ V` and `v' ∈ V'` is below `-η`, so `-(v + v') ≤ b + W + 2 η`. -/
lemma FitsWindows.neg_add_le_of_opposite {η b W : ℕ} {ε : ℤˣ} {V V' : Finset ℤ}
    (hV : FitsWindows η (-ε) b W V) (hV' : FitsWindows η ε b W V') {v v' : ℤ}
    (hv : v ∈ V) (hv' : v' ∈ V') : -(v + v') ≤ b + W + 2 * η := by
  have h_window : (-η ≤ v ∧ v ≤ η) ∨ (-(ε : ℤ) = 1 ∧ b ≤ v ∧ v ≤ b + W) ∨
      (-(ε : ℤ) = -1 ∧ b ≤ -v ∧ -v ≤ b + W) := hV v hv
  have h_window' : (-η ≤ v' ∧ v' ≤ η) ∨ ((ε : ℤ) = 1 ∧ b ≤ v' ∧ v' ≤ b + W) ∨
      ((ε : ℤ) = -1 ∧ b ≤ -v' ∧ -v' ≤ b + W) := hV' v' hv'
  omega

/-- Let `Γ → Gp p = Gal(ℚ̄_p / ℚ_p)` be a surjective open embedding. For each `s` in inertia let
`K s` be a tame type: it holds for `X ^ e - 1`, with `e` the least common multiple of the
`p ^ i - 1` for `1 ≤ i ≤ r`, and for a monic polynomial over `ℤ_[p]` of degree at most `N`. A
lattice lies in `InClass F K U` if its periods fixed on a neighbourhood of `1` that belongs to the
filter `F` span, its Hodge–Tate jumps at each embedding `g` of `O` lie in `U g`, and each polynomial
allowed by `K s` kills `s` on its periods, for `s` in inertia. Let `L` lie in the class for `U'` and
`s ↦ K s⁻¹`. If `U` and `U'` lie at each embedding in `[-η, η]` and in the opposite far windows
`∓ε [b, b + W]`, and `p > b + 6 (W + η) + r² (N + 1)² + 2`, then
`p ^ (3 r² (N + 1)² + 150 (η + W + 1))` times any crystalline cocycle of `L` has cup product a
coboundary with every crystalline cocycle of a lattice in `InClass F K U` paired with `L`. -/
lemma hasCupExponent_of_isTameType [TopologicalSpace Γ] (ho : IsOpenEmbedding Γ.overGp.toGp)
    (h_surj : Surjective Γ.overGp.toGp) {F : Filter Γ} {K : Γ → O[X] → Prop}
    (hL : InClass F (fun s : Γ ↦ K s⁻¹) U' L)
    (hK : ∀ s : Γ, IsWeilPair (toGp s) 0 → IsTameType p r N (K s)) {η W b : ℕ} {ε : ℤˣ}
    (hU : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], FitsWindows η (-ε) b W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], FitsWindows η ε b W (U' g))
    (hp : b + 6 * (W + η) + r ^ 2 * (N + 1) ^ 2 + 2 < p) :
    HasCupExponent (InClass F K U) L (3 * (r ^ 2 * (N + 1) ^ 2) + 150 * (η + W + 1)) := by
  -- Take a tame chart `d` of ramification index `e = lcm (p ^ i - 1)`, `1 ≤ i ≤ r`, over which all
  -- lattices of the class become crystalline, and apply `isScaledCupCoboundary_of_killsCokernel`
  -- with `a = 0` and `κ = r ^ 2 * (N + 1) ^ 2`. The three cokernels are killed by `p ^ κ` thanks to
  -- `TameChart.killsCokernel_of_isKilledBy`, which asks for a monic `q` killing the tame
  -- generator, `e ≤ p ^ r ^ 2` and `r ^ 2 * (q.natDegree + 1) ≤ κ`.
  have r_le : r ≤ r ^ 2 * (N + 1) ^ 2 :=
    (Nat.le_self_pow two_ne_zero r).trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨d, he⟩ : ∃ d : TameChart Γ, d.e = (Icc 1 r).lcm fun i : ℕ ↦ p ^ i - 1 :=
    exists_tameChart_e_eq_lcm h_surj (by omega)
  have he_le : d.e ≤ p ^ r ^ 2 := he.trans_le (lcm_pow_sub_one_le l.out.one_lt r)
  have h_pow (s : Γ) (hs : IsWeilPair (toGp s) 0) : K s (X ^ d.e - 1) := by
    simpa only [he] using (hK s hs).left
  -- Monic polynomials of degree at most `N` in `K s` and `K s⁻¹`, `s` the tame generator: `q` kills
  -- `s` on the lattices `Y` of the class, `q'` kills `s` on `L`.
  obtain ⟨-, q, hq, hq_deg, hKq⟩ : IsTameType p r N (K d.tameGen) := hK _ d.isWeilPair_tameGen
  obtain ⟨-, q', hq', hq'_deg, hKq'⟩ : IsTameType p r N (K d.tameGen⁻¹) :=
    hK _ d.isWeilPair_tameGen.inv
  have class_le : InClass F K U ≤ InClass (map d.subgroup.subtype ⊤) ⊥ U :=
    d.inClass_of_pow_sub_one ho h_surj h_pow
  have hL_crys : InClass (map d.subgroup.subtype ⊤) ⊥ U' L :=
    d.inClass_of_pow_sub_one ho h_surj (fun s hs ↦ h_pow s⁻¹ hs.inv) L hL
  let ζ : d.LetterRoot O := ⟨1, one_pow _⟩
  refine fun x hx ↦ d.toKummerChart.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary ζ ho le_rfl
    class_le hL_crys _ ⟨x, hx⟩ fun Y hY P c ↦ ?_
  -- A monic polynomial `q''` of degree at most `N ^ 2` kills the generator on the dual of `Y ⊗ L`.
  obtain ⟨q'', hq'', hq''_deg, h_killed⟩ : ∃ q'' : ℤ_[p][X], q''.Monic ∧
      q''.natDegree ≤ q'.natDegree * q.natDegree ∧
      IsKilledBy (Y.tensor L).tateDual.ρ d.tameGen 0 (q''.map (algebraMap ℤ_[p] O)) := by
    simpa only [inv_inv] using exists_isKilledBy_tateDual_tensor hY hL
      d.isWeilPair_tameGen.inv hq' hq hKq' (by rwa [inv_inv])
  have h_window (i : d.Letter) : FitsWindows η (-ε) b W (d.letterJumps ζ U i) :=
    d.fitsWindows_letterJumps ζ hU i
  have h_window' (i : d.Letter) : FitsWindows η ε b W (d.letterJumps ζ U' i) :=
    d.fitsWindows_letterJumps ζ hU' i
  -- All jumps of the three sides are at most `b + 6 (W + η)`.
  have window_le {s : ℤˣ} {V : Finset ℤ} (hV : FitsWindows η s b W V) :
      ∀ u ∈ V, u ≤ (b + 6 * (W + η) : ℕ) := fun u hu ↦ (hV.le_add_add hu).trans (by omega)
  -- The jumps of the Tate dual side are `0` and the `-(v + v') - 1`.
  have tateDual_le (i : d.Letter) :
      ∀ u ∈ P.tateDualSide.jumpSet i, u ≤ (b + 6 * (W + η) : ℕ) := by
    refine d.le_of_mem_jumpSet_tateDualSide ζ P (by positivity) fun v hv v' hv' ↦ ?_
    have neg_add_le : -(v + v') ≤ b + W + 2 * η :=
      (h_window i).neg_add_le_of_opposite (h_window' i) hv hv'
    omega
  have cost_le {n : ℕ} (hn : n ≤ N * N + N) : r ^ 2 * (n + 1) ≤ r ^ 2 * (N + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h_gap : NoMultipleNear p (6 * (0 + η + W)) b := noMultipleNear_of_add_lt (by omega)
  refine P.isScaledCupCoboundary_of_killsCokernel (a := 0) (κ := r ^ 2 * (N + 1) ^ 2)
    (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun _ ↦ h_gap) h_window h_window' (.inl (by simp))
    ?_ c ⟨x, hx⟩
  · exact d.killsCokernel_of_isKilledBy h_killed tateDual_le hq'' he_le hp (cost_le (by nlinarith))
  · exact d.killsCokernel_of_isKilledBy (hY.isKilledBy_of_isWeilPair hKq d.isWeilPair_tameGen)
      (fun i ↦ window_le (h_window i)) hq he_le hp (cost_le (by omega))
  · exact d.killsCokernel_of_isKilledBy (hL.isKilledBy_of_isWeilPair hKq' d.isWeilPair_tameGen)
      (fun i ↦ window_le (h_window' i)) hq' he_le hp (cost_le (by omega))
  · show 3 * (r ^ 2 * (N + 1) ^ 2 + (8 * (6 * (0 + η + W)) + 4) * d.differentBound) ≤
      3 * (r ^ 2 * (N + 1) ^ 2) + 150 * (η + W + 1)
    grw [d.differentBound_le_one]
    lia

end New.Lift
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.Basic
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_deltaE _root_.GRHReadable.New.Data.hasLogBound_f _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasLogBound_rootDisc _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealNatBLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealOffWeightHAddHSubLogBLogX₁LogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundLogX₁Log _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local loss above ℓ: main summand weights, b-places, crystalline relations and crystalline colength

This file provides the data for the bound on the loss of a lift at the places of `E` above `ℓ`
(`New.Selmer.eventually_exists_inClass_sum_dualDefect_le`). It defines the conditions on the weights
of a main summand and the unit of that bound, and studies the signs of the embeddings in a Galois
orbit that define b-places. Fix `ι : ℂ ≃ ℚ̄_ℓ` through `New.PadicIso`. For `e : E → ℚ̄_ℓ` and `g` in
`New.Gp ℓ`,
`New.Selmer.complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`. `New.Selmer.cmSign σ` is `1` if `σ` belongs to
the CM type and `-1` if not.

## Main definitions and results

* `New.Selmer.crystallineLoss`, `New.Selmer.defectBound`: the crystalline loss, and the unit of the
  bound on the total loss of a lift.
* `New.Selmer.ribetCocycles.exists_graph_subrepresentation`: for an element `a` of a noetherian ring
  `O` and finitely many matrix representations `u x` of a group, a cocycle with values in `(O/aO)^d`
  that obeys every linear relation among the families `(u x g - 1)_x` comes from an equivariant map
  on a subrepresentation, given by its graph. Its domain contains the families `(u x g - 1)_x` and
  all multiples of a power of `a` (Artin–Rees).
* `New.Selmer.SummandCoordIndex`, `New.Selmer.summandRep`: the summands of a lift, namely the main
  summand and `t` powers of the inverse cyclotomic character (`New.Selmer.tateTwist`).
* `New.Selmer.crysCocyclesAt`, `New.Selmer.crysRelations`: the crystalline cocycles at `v`, and the
  union over the places `v` above `ℓ` of the linear relations that hold on them, read as relations
  on functions on the global Galois group.
* `New.Selmer.crystallineColength`: the length by which cocycles in `New.Selmer.ribetCocycles`, with
  values in `(O/ℓ^M O)^n`, can miss these relations.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`. For these, `P.E s = K(ζ)`, where `K = ℚ(√-d)` and `P.ζ s` is
  a root of unity of order `P.q₁ s = 3^c 2^s q₀`, `c = ⌊log₃ s⌋ + 5`. The group `P.Φ s` of infinite
  places of `P.E s` is identified with `(ℤ/q₁)ˣ`, and `P.placeClass` reduces it modulo a divisor of
  `q₁`.
* `New.Data`: The admissible data `D`. Among them are the ranks `m`, `r`, `k = r + 1 - m`, the
  length `t = 5r`, the weight `natB` and the set `D.bPlaces` of b-places of `D.E = P.E D.towerExp`,
  which lies in the cyclotomic field of order `D.cyclotomicConductor = q₁ d`.
* `New.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `New.Period.crysCocycles`: Z_f(T), the module of maps c: Γ → T such that some y in B⊗T, B = B_max,
  has 1⊗c(g) = gy − y for all g.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.

## Relation to the literature

See `Lib.PadicHodge.BlochKato` and `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

namespace New.Selmer

/-!
## Signs of embeddings, jump conditions of a main summand and the defect bound

* `New.Selmer.IsMainSummandWeights`: where the jumps of a main summand lie and how many are small or
  negative.

The numbers `D.k = D.r + 1 - D.m`, `D.halfGap = D.r ^ 8` (half the gap) and `D.natB` are read off
the data.
-/

/-!
## Spacing and signs of the b-places in a Galois orbit

For `e : E → ℚ̄_ℓ`, each `g` gives a complex embedding `New.Selmer.complexEmbeddingOf e g`, and so
an infinite place. The infinite places of `E` form a group identified with `(ℤ/q₁)ˣ` through the
action on the root of unity `New.Parameters.ζ`.

The results use two properties of the set `D.bPlaces` of b-places: its members have class `-1`
modulo `q₀` (`New.Data.placeClass_of_mem_bPlaces`) and it is sparse (`New.Data.sparse`).
-/

section BPlaceSpacing

open _root_.Fact _root_.Int _root_.ZMod _root_.IsCyclotomicExtension _root_.GRHReadable.New.Parameters _root_.IsAlgClosed

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [hp : Fact ℓ.Prime]

/-- The field `D.E` of the data `D` lies in the cyclotomic field of order
`D.cyclotomicConductor = q₁ d`. So an element `g` of `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)` that fixes every `ζ` in
`ℚ̄_ℓ` with `ζ ^ D.cyclotomicConductor = 1` has `g (e x) = e x` for every embedding `e : D.E → ℚ̄_ℓ`
and every `x`. -/
lemma fixes_emb_of_fixes_rootsOfUnity {e : D.E →+* PadicAlgCl ℓ} {g : Gp ℓ}
    (h_roots : ∀ ζ : PadicAlgCl ℓ, ζ ^ D.cyclotomicConductor = 1 → g ζ = ζ) (x : D.E) :
    g (e x) = e x := by
  -- `e` extends to an embedding `ψ` of the cyclotomic field, which a root of unity generates
  let _ : Algebra (P.E D.towerExp) (cycloField (P.q₁ D.towerExp * P.d)) := toCycloField.toAlgebra
  obtain ⟨ψ, hψ⟩ : ∃ ψ : cycloField D.cyclotomicConductor →ₐ[ℚ] PadicAlgCl ℓ,
      ψ.domRestrict D.E = e.toRatAlgHom :=
    surjective_domRestrict_of_isAlgebraic (E := cycloField D.cyclotomicConductor) e.toRatAlgHom
  have h_zeta : g (ψ (zeta D.cyclotomicConductor ℚ _)) = ψ (zeta D.cyclotomicConductor ℚ _) :=
    h_roots _ (by rw [← map_pow, zeta_pow, map_one])
  have h_fix : (g.restrictScalars ℚ : PadicAlgCl ℓ →ₐ[ℚ] PadicAlgCl ℓ).comp ψ = ψ :=
    ((zeta_spec D.cyclotomicConductor ℚ _).powerBasis ℚ).algHom_ext h_zeta
  have hx : ψ (algebraMap D.E (cycloField D.cyclotomicConductor) x) = e x := DFunLike.congr_fun hψ x
  rw [← hx]
  exact DFunLike.congr_fun h_fix _

end BPlaceSpacing

/-! ## Cocycles obeying the relations among the u(g) − 1, and summands of a lift -/

/-!
## Crystalline conditions above ℓ as relations on cocycles, and crystalline colength

* `New.Selmer.localChart`: a chosen identification of the decomposition group at `v` with a subgroup
  of `Gal(ℚ̄_ℓ / ℚ_ℓ)`.

A relation is a finitely supported matrix-valued `f`, and `c` obeys it if `∑ γ, f γ • c γ = 0`.
`New.relationsOn Z` is the set of relations that hold on `Z`, `New.obeying R B` the module of
functions with values in `Bⁿ` that obey the relations `R`, and `New.relLength S T` the length of
`S / (S ⊓ T)`.
-/

/-!
## Embeddings at a place above ℓ, local degree and Tate twists

`New.Selmer.IsCompletionGroup e j` says that `j` is an open embedding onto the elements that fix
`e E`.
-/

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.CrystallineCocycles
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Set.Finite end GRHReadable.Set.Finite
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline cocycles and the defect of a crystalline lattice at a place above ℓ

This file gives local estimates at a place above ℓ for the module `New.Period.crysCocycles` of
crystalline cocycles of a Galois lattice `L` over a coefficient ring `O`. Throughout, the instance
`OverGp Γ ℓ` gives a homomorphism j from `Γ` to G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ) with open image.
`New.CoeffRing.normLength` normalises lengths so that `O / ℓ` has length `1`. For a crystalline
lattice, the defect `New.Lift.dualDefect` for a class of lattices is the length of the cocycles
modulo those in the annihilator `New.Lift.cupOrthogonal` of the lattices in the class. This file
computes the rank of the crystalline cocycles and bounds the normalised defect of a lattice whose
jumps lie in windows, under the size conditions `New.Selmer.CrystallineSizes`.

## Main definitions and results

* `New.Selmer.finrank_crysCocycles_eq_add_neg_jumps`: the rank is `rank L` plus the number of
  negative Hodge–Tate jumps at the embeddings that belong to the place.
* `New.Selmer.normLength_dualDefect_le_of_hasCupExponent`: if a power ℓ^k carries the cocycles into
  the annihilator of a class of lattices, as `New.Lift.HasCupExponent` says, then the defect is
  bounded in terms of k.
* `New.Selmer.normLength_dualDefect_le_of_crystallineSizes`: the defect is bounded in terms of the
  crystalline loss `New.Selmer.crystallineLoss`, uniformly in `ℓ`.

Notions from other files:
* `New.Lift.GalLattice`: A finite free O-module with a compatible ℤ_ℓ-module structure, together
  with an O-linear representation of the group Γ on it.
* `New.Period.IsPotentiallyCrystalline`: for a representation on T and the crystalline period ring
  B, the elements of B⊗T fixed by all g with j(g) near 1 span B⊗T over B.
* `New.Period.crysCocycles`: Z_f(T), the module, over the coefficient ring, of maps c: Γ → T such
  that some y in B⊗T has 1⊗c(g) = gy − y for all g.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over ℚ̄_ℓ (zero
  if infinite) of the space `New.Period.hodgeTateMaps`.

## Relation to the literature

See `New.Congruences.LocalLoss.CrystallineDefect` for related work.
-/

/-!
## Rank of crystalline cocycles and a length bound

`New.Period.HasJumps ρ γ J` says that `J` is the multiset of jumps at the coefficient embedding `γ`.
-/

namespace New.Selmer

export Lift (InClass)

open _root_.GRHReadable.New.Lift _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.crysCocycles _root_.Module _root_.GRHReadable.Set _root_.Set _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.DFunLike _root_.Submodule _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.GRHReadable.Set.Finite _root_.Set.Finite _root_.GRHReadable.TensorProduct _root_.TensorProduct

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {Γ : Type} {n : Type} [Group Γ] [Fintype n]
  [DecidableEq n] [𝒥 : OverGp Γ ℓ] {R : Type} [CommRing R] [Algebra ℤ_[ℓ] R] [TopologicalSpace Γ]
  {L : GalLattice O Γ}

/-- From an exponent to the defect. Let `L` be potentially crystalline, and let `ℓ ^ k` carry the
crystalline cocycles of `L` into `cupOrthogonal 𝒬 L`, the functions orthogonal to the lattices in
`𝒬` under the cup product (this is `HasCupExponent 𝒬 L k`). The defect `dualDefect 𝒬 L` is the
length of the crystalline cocycles modulo `cupOrthogonal 𝒬 L`. Then this defect, normalised so that
`O / ℓ` has length `1` (`normLength`), is at most `y` times the index of the image of `Γ` under
`𝒥.toGp` in `G_ℓ`, for any `y ≥ 2 k · rank L`. -/
lemma normLength_dualDefect_le_of_hasCupExponent {k : ℕ} (hL : IsPotentiallyCrystalline L.ρ)
    {𝒬 : GalLattice O Γ → Prop} {y : NNReal}
    (hy : finrank O L * (2 * k) ≤ y) (h_exp : HasCupExponent 𝒬 L k) :
    O.normLength (dualDefect 𝒬 L) ≤ 𝒥.toGp.range.index * y := by
  -- The defect is the length of a quotient of `crysCocycles / ℓ ^ k`, that is of `(O / ℓ ^ k) ^ r`,
  -- with `r` the `O`-rank of `crysCocycles`; this has normalised length `r * k`. Bloch–Kato bounds
  -- `r` by `2 * index * rank L`.
  have : Module.Finite O (crysCocycles L.ρ) := fg hL
  obtain ⟨K, hK_card, hK⟩ := hL.exists_hasJumps (ρ := overZp L.ρ) (Algebra.ofId ℤ_[ℓ] ℂ_[ℓ])
  set m : ℕ := 𝒥.toGp.range.index
  have hm : 0 < m := (𝒥.toGp.range.quotient_finite_of_isOpen 𝒥.isOpen_range.out).card_pos
  -- The rank over `ℤ_ℓ`: at most `rank L` of the jumps `K` are negative.
  have h_rankZ : finrank ℤ_[ℓ] (crysCocycles L.ρ) ≤ 2 * (m * finrank ℤ_[ℓ] L) :=
    calc _ = finrank ℤ_[ℓ] L + m * K.countP (· < 0) := (finrank_eq hL hK).2
      _ ≤ finrank ℤ_[ℓ] L + m * finrank ℤ_[ℓ] L := by grw [countP_le_card, hK_card]
      _ ≤ _ := by linarith [Nat.le_mul_of_pos_left (finrank ℤ_[ℓ] L) hm]
  -- The rank over `O`: divide by the degree of `O` over `ℤ_ℓ`.
  have h_rank : finrank O (crysCocycles L.ρ) ≤ 2 * (m * finrank O L) := by
    rw [← finrank_mul_finrank ℤ_[ℓ] O, ← finrank_mul_finrank ℤ_[ℓ] O L] at h_rankZ
    exact le_of_mul_le_mul_left (by linarith) (finrank_pos (R := ℤ_[ℓ]) (M := O))
  let I : Ideal O := Ideal.span {(ℓ : ↑O) ^ k}
  have h_sub : I • ⊤ ≤ (cupOrthogonal 𝒬 L).submoduleOf (crysCocycles L.ρ) := by
    rw [ideal_span_singleton_smul]
    rintro _ ⟨c, -, rfl⟩
    exact h_exp _ c.2
  calc _ ≤ O.normLength (length O (crysCocycles L.ρ ⧸ I • (⊤ : Submodule O _))) := by
        grw [dualDefect, relLength, length_le_of_surjective _ (factor_surjective h_sub)]
    _ = finrank O (crysCocycles L.ρ) * k := by
      rw [← (quotTensorEquivQuotSMul (crysCocycles L.ρ) I).length_eq,
        (equivFinsuppOfBasisRight (M := O ⧸ I) (finBasis O (crysCocycles L.ρ))).length_eq]
      simp [I]
    _ ≤ m * (finrank O L * (2 * k)) := mod_cast by linarith [Nat.mul_le_mul_right k h_rank]
    _ ≤ m * y := mul_le_mul_right (mod_cast hy) _

end New.Selmer

/-!
## The defect of a crystalline lattice with jumps in a window

`New.Lift.FitsWindows η ε b W U` says that the jump set `U` lies in the union of the low window
`[-η, η]` and the far window `ε [b, b + W]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.CrystallineDefect
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasLogBound_deltaE _root_.GRHReadable.New.Data.hasLogBound_rootDisc _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piMBar_ne_zero _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The defect of the dual of a summand at a place above ℓ

This file bounds, at a place above ℓ, the normalised defect of the Tate dual of a summand whose
class is adapted to the summands of the data `D`. Here `New.Selmer.IsCompletionGroup` identifies Γ
with the Galois group of a completion of E, and `complexEmbeddingOf e g` is the complex embedding of
E read by g in G_ℓ. This file checks that the data satisfy the size conditions of the crystalline
bound, treats the tame case at the primes `D.levelPrime n`, and compares both bounds with the local
loss `New.Selmer.defectBound`.

## Main definitions and results

* `New.Selmer.IsSummandClass`: The lattices `L i` are the summands at a place above `ℓ`, and `F`,
  `K`, `U` are the data of a class `New.Lift.InClass F K U` adapted to them. The summand `L none` is
  the main summand, of rank `r` and with jumps `J g` at `coefficientEmbedding O g`; the summand
  `L (some c)` has the single jump `c < t`.
* `New.Selmer.summand_defect_le_at_place`: let `D` be the data, take the coefficient ring `O`
  sufficiently large, and consider summands consisting of one lattice of rank r, the main summand,
  and further lattices with a single jump each. If a summand lies in a tame or crystalline class
  adapted to the summands, then the defect of its dual is at most [G_ℓ :
  j(Γ)] · rank · `New.Selmer.defectBound` / x, where x = 1 for the main summand and x = D.t
  otherwise.

Notions from other files:
* `New.Lift.GalLattice`: A finite free O-module with a compatible ℤ_ℓ-module structure, together
  with an O-linear representation of the group Γ on it.
* `New.Period.IsPotentiallyCrystalline`: for a representation on T and the crystalline period ring
  B, the elements of B⊗T fixed by all g with j(g) near 1 span B⊗T over B.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over ℚ̄_ℓ (zero
  if infinite) of the space `New.Period.hodgeTateMaps`.
* `New.Data.t`: The natural number t = 5r, where r is the rank in the data.
* `New.Selmer.CrystallineSizes`: the size conditions of the crystalline bound on its eight
  parameters.

## Relation to the literature

See `New.Congruences.FirstOrder.RibetElement` for related work. See `Lib.PadicHodge.BlochKato` for
sources.
-/

section OnePlaceDefect

open _root_.GRHReadable.New _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.GRHReadable.New.CoeffRing _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.NeZero _root_.NumberField _root_.GRHReadable.New.Data _root_.GRHReadable.Finset _root_.Finset

/-- Let `j : Γ → Gp ℓ` identify `Γ` with the completion group of an embedding `e` of `D.E`
(`IsCompletionGroup e j`). If `ℓ ≡ 1` modulo `D.cyclotomicConductor`, then all of `Gp ℓ` fixes the
image of `E`, so `j` is onto. -/
lemma New.Selmer.mem_range_of_modEq_one {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] {e : D.E →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ}
    (hj : IsCompletionGroup e j) (hℓ : ℓ ≡ 1 [MOD D.cyclotomicConductor]) (g : Gp ℓ) :
    g ∈ j.range := by
  refine (hj.2 g).2 (fixes_emb_of_fixes_rootsOfUnity fun z hz ↦ ?_)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, g z = z ^ ℓ ^ a :=
    exists_apply_eq_pow (P.not_dvd_q₁_mul_d_of_modEq_one hℓ) hz g
  simp [ha, pow_eq_pow_of_modEq (hℓ.pow a) hz]

/-- Let `ℓ = D.levelPrime n` be one of the two level primes of the data `D`, let `r = D.r` be the
rank, `t = D.t = 5 r` and `0 < x ≤ t`. The number `3 r² ((r + t) r + 1)² + 150 (h₂² + 4 t + 2)` is
the exponent of `ℓ` that `New.Lift.hasCupExponent_of_isTameType` gives at the sizes of the data.
Twice this number is at most `defectBound D ℓ / x`, with
`defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where `m = D.m`,
`k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the product of the
two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. The term `10⁶ (m / k) b v_ℓ(M) / x` suffices. -/
lemma New.Selmer.two_mul_tame_exponent_le_defectBound {P : Parameters} (D : Data P) (n : Fin 2)
    {x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    2 * ((3 * (D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2) +
      150 * (D.halfGap ^ 2 + 1 + 4 * D.t + 1) : ℕ) : NNReal) ≤
      defectBound D (D.levelPrime n) / x := by
  have h_val : 1 ≤ padicValNat (D.levelPrime n) D.M :=
    one_le_padicValNat_of_dvd out (by fin_cases n <;> simp [M])
  calc _ ≤ (10 ^ 6 * (D.m / D.k * (D.natB * 1)) / D.t : NNReal) := by
         -- A comparison of sizes, read off the logarithmic scales of the data.
         rify
         exact D.le_of_hasLogBound
    _ ≤ defectBound D (D.levelPrime n) / x := by
      grw [defectBound, ← h_val, ← le_self_add, hx_le]
      simp

/-- The tame case, at one of the two level primes `ℓ = D.levelPrime n` of the data `D`. Here `D.r`
is the rank parameter of the data and `D.t = 5 D.r`; the rank of the lattice `L` is arbitrary.
Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the elements of
`G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that fix `e E`, where `E = D.E`. A lattice lies in `InClass F K U` if its
crystalline periods fixed on a neighbourhood of `1` that belongs to the filter `F` span, its
Hodge–Tate jumps at each embedding `γ` of `O` lie in `U γ`, and each polynomial allowed by `K s`
kills `s` on its periods, for `s` in inertia. Assume:
* `hL`: `L` lies in the class for `F`, `s ↦ K s⁻¹` and `U'`;
* `h_tame`: for each `s` in inertia (`IsWeilPair (𝒥.toGp s) 0`) the condition `K s` on polynomials
  holds for `X ^ e' - 1`, with `e'` the least common multiple of the `ℓ ^ a - 1` for `1 ≤ a ≤ D.r`,
  and for a monic polynomial over `ℤ_ℓ` of degree at most `(D.r + D.t) D.r` (`IsTameType`);
* `hU`, `hU'`: with `η = h₂² + 1`, the sign `ε = cmSign σ` of a complex embedding `σ` for the CM
  type, and `S = farWindowStart D i σ` (the `i`-th lift weight at `σ` minus `2 D.t`, `i ≤ D.m`),
  each `U γ` lies in `[-η, η] ∪ -ε · [S, S + 4 D.t]` and each `U' γ` in
  `[-η, η] ∪ ε · [S, S + 4 D.t]`.

Then the defect of `L` for the class `InClass F K U`, the length of the crystalline cocycles modulo
those orthogonal, under cup products, to the crystalline cocycles of the lattices in the class,
normalised so that `O / ℓ` has length `1`, is at most `[G_ℓ : Γ] · rank L · defectBound D ℓ / x` for
`0 < x ≤ D.t`. Here `defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where
`m = D.m`, `k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the
product of the two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. -/
lemma New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType_oai {P : Parameters} {D : Data P}
    {n : Fin 2} [ThePrime (D.levelPrime n)] [PadicIso (D.levelPrime n)] {Γ : Type} [Group Γ]
    [𝒥 : OverGp Γ (D.levelPrime n)] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl (D.levelPrime n)} (h_group : IsCompletionGroup e 𝒥.toGp)
    {O : CoeffRing (D.levelPrime n)} {L : GalLattice O Γ} {F : Filter Γ}
    {K : Γ → Polynomial O → Prop} {U U' : (O →ₐ[ℤ_[D.levelPrime n]] ℂ_[D.levelPrime n]) → Finset ℤ}
    (hL : InClass F (fun s : Γ ↦ K s⁻¹) U' L)
    (h_tame : ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 →
      IsTameType (D.levelPrime n) D.r ((D.r + D.t) * D.r) (K s))
    {i : ℕ} (hi : i ≤ D.m) {σ : D.E →+* ℂ}
    (hU : ∀ γ : O →ₐ[ℤ_[D.levelPrime n]] ℂ_[D.levelPrime n],
      FitsWindows (D.halfGap ^ 2 + 1) (-cmSign σ) (farWindowStart D i σ) (4 * D.t) (U γ))
    (hU' : ∀ γ : O →ₐ[ℤ_[D.levelPrime n]] ℂ_[D.levelPrime n],
      FitsWindows (D.halfGap ^ 2 + 1) (cmSign σ) (farWindowStart D i σ) (4 * D.t) (U' γ))
    {x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    O.normLength (dualDefect (InClass F K U) L) ≤
      𝒥.toGp.range.index * ↑(finrank O L * (defectBound D (D.levelPrime n) / x)) := by
  -- `ℓ` exceeds the bound that `hasCupExponent_of_isTameType` asks for, at b-places and at the
  -- other places.
  have h_large : farWindowStart D i σ + 6 * (4 * D.t + (D.halfGap ^ 2 + 1)) +
      D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2 + 2 < D.levelPrime n := by
    grw [farWindowStart, sub_le, hi]
    split_ifs <;> exact D.nat_lt_of_hasLogBound
  exact normLength_dualDefect_le_of_hasCupExponent hL.isPotentiallyCrystalline
    (by grw [two_mul_tame_exponent_le_defectBound D n hx_pos hx_le])
    (hasCupExponent_of_isTameType (Γ := ⟨Γ⟩) h_group.1
      (mem_range_of_modEq_one h_group (D.levelPrime_modEq_one n)) hL h_tame hU hU' h_large)

end OnePlaceDefect
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType_oai := @GRHReadable.New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType_oai
