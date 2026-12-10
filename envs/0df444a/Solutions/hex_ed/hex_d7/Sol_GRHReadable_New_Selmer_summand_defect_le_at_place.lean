-- Prove2me | solution 1 for GRHReadable.New.Selmer.summand_defect_le_at_place
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:37.799433+00:00
-- url     : https://prove2.me/submissions/6c073554-ab50-4702-9aa3-f17ea993e782

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158
import Definitions.hex_4a.hex_f4.Def_GRHReadableT159
import Definitions.hex_df.hex_80.Def_GRHReadableT167
import Theorems.hex_51.hex_74.Thm_GRHReadable_New_Lift_KummerChart_hasCupExponent_sparse_thick
import Theorems.hex_ed.hex_f1.Thm_GRHReadable_New_Selmer_CrystallineSizes_hasCupExponent_of_cube_le
import Theorems.hex_de.hex_f4.Thm_GRHReadable_New_Selmer_normLength_dualDefect_le_defectBound_of_isTameType
import Theorems.hex_5f.hex_cd.Thm_GRHReadable_New_Selmer_normLength_dualDefect_le_of_noMultipleNear

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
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
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.CrystallineDuality
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

variable {p : ℕ} [ThePrime p] (O Γ : Type) [CommRing O] [Algebra ℤ_[p] O] [Group Γ]

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

variable {O Γ} [OverGp Γ p]
  (F : Filter Γ) (K : Γ → O[X] → Prop) (U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ) (Y L : GalLattice O Γ)

variable {Y L} (P : Pairing Y L)

/-- A larger power of `p` also carries the crystalline cocycles into `cupOrthogonal 𝒬 L`. -/
lemma HasCupExponent.mono [TopologicalSpace Γ] {𝒬 : GalLattice O Γ → Prop} {L : GalLattice O Γ}
    {e e' : ℕ} (h : HasCupExponent 𝒬 L e) (h_le : e ≤ e') : HasCupExponent 𝒬 L e' := by
  intro x hx
  rw [← Nat.sub_add_cancel h_le, pow_add, mul_smul]
  exact smul_mem _ _ (h x hx)

end

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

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

/-- For `k ≠ 0`, all coefficient rings `O` (rings of integers of finite Galois extensions of ℚ_ℓ
inside ℚ̄_ℓ) that are sufficiently large with respect to inclusion contain a primitive `k`-th root
of unity. -/
lemma eventually_exists_isPrimitiveRoot (k : ℕ) [NeZero k] :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∃ ζ : ↑O, IsPrimitiveRoot ζ k := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl ℓ) k
  -- a root of unity has norm `1`, so it lies in all large enough `O`
  filter_upwards [eventually_mem (hζ.isOfFinOrder (NeZero.ne k)).norm_eq_one.le] with O hO
  exact ⟨⟨ζ, hO⟩, .coe_submonoidClass_iff.1 hζ⟩

end CoeffRing

end Valuation

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.Basic
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_deltaE _root_.GRHReadable.New.Data.hasLogBound_f _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasLogBound_rootDisc _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealNatBLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealOffWeightHAddHSubLogBLogX₁LogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundLogX₁Log _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.k_pos _root_.GRHReadable.New.Data.piMBar_ne_zero _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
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

section MainSummandWeights

variable {E : Type*} [Field E] {P : Parameters} (D : Data P)

/-- Let `σ` be a complex embedding of the field `E` of the admissible data `D`, with sign
`cmSign σ` equal to `1` if `σ` belongs to the CM type and `-1` if not. Let `w` be the weight
`D.liftWeight j` of the character of the `j`-th lift at the infinite place of `σ`, and let
`D.t = 5 * D.r`. If an integer `u` lies within `D.t` of `-cmSign σ * w`, then `|u|` exceeds every
`B` with `B + D.t < w`. -/
lemma lt_natAbs_of_abs_add_liftWeight_le {D : Data P} {j B : ℕ} {σ : D.E →+* ℂ} {u : ℤ}
    (hB : B + D.t < D.liftWeight j (NumberField.InfinitePlace.mk σ))
    (h_near : |cmSign σ * u + D.liftWeight j (NumberField.InfinitePlace.mk σ)| ≤ D.t) :
    B < u.natAbs := by
  rw [abs_le] at h_near
  obtain hσ | hσ := Int.units_eq_one_or (cmSign σ) <;>
    simp only [hσ, Units.val_neg, Units.val_one] at h_near <;> omega

end MainSummandWeights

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

/-- A complex embedding `σ` sends `√-d` to `cmSign σ` times the chosen square root of `-d`. -/
lemma map_sqrtNegDInE_eq_cmSign_mul (σ : D.E →+* ℂ) :
    σ (P.sqrtNegDInE D.towerExp) = cmSign σ * QuadField.sqrtNegD P.d := by
  -- `σ` or its conjugate is chosen by the CM type at its place, and conjugation negates `√-d`
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ <;> rw [← hσ] <;> simp [cmSign, ← RCLike.star_def]

/-- Let `E = K(ζ)` with `K = ℚ(√-d)` and `ζ = P.ζ D.towerExp` a root of unity. For an infinite place
`w` of `E`, `Φ w` is the embedding at `w` that belongs to the CM type, the one that sends `√-d` to
the chosen complex root. For a complex embedding `σ` with place `w`, `Φ w` sends `ζ` to
`σ ζ ^ cmSign σ`. -/
lemma map_zeta_eq_zpow_cmSign (σ : D.E →+* ℂ) :
    Φ (NumberField.InfinitePlace.mk σ) (P.ζ D.towerExp) = σ (P.ζ D.towerExp) ^ (cmSign σ).val := by
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ
  · -- `σ` is the embedding chosen by the CM type at its place: sign `1`
    rw [← hσ]
    simp [cmSign]
  · -- `σ` is its conjugate: sign `-1`, and conjugation inverts `P.ζ`
    rw [← hσ]
    simp [cmSign, ← RCLike.star_def, ← map_star_complex]

variable [PadicIso ℓ]

/-- Let `P` be the parameters of the data `D`, `ζ = P.ζ D.towerExp` the root of unity of order `q₁`
in `E`, `e : E → ℚ̄_ℓ`, and `g`, `g'` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`, with complex embeddings
`σ = complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e` and `σ' = ι⁻¹ ∘ g'⁻¹ ∘ e` for the fixed `ι : ℂ ≃ ℚ̄_ℓ`.
Suppose `g' * g⁻¹` raises `e ζ ^ ℓ ^ a` to the power `ℓ ^ n`. Let `y` be the ratio of the places of
`σ` and `σ'` in the group `P.Φ D.towerExp ≃ (ℤ/q₁)ˣ` of infinite places of `E`. For `m ∣ q₁` prime
to `ℓ ^ a`, the reduction `P.placeClass hm y` of `y` modulo `m` is
`cmSign σ * cmSign σ' * ℓ ^ n`. -/
lemma placeClass_eq_cmSign_mul_pow (e : D.E →+* PadicAlgCl ℓ) (g g' : Gp ℓ) (a n : ℕ)
    (h_act : (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ n)
    {y : P.Φ D.towerExp} (m : ℕ) (hm : m ∣ P.q₁ D.towerExp) (h_coprime : (ℓ ^ a).Coprime m)
    (hy : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') * y =
      NumberField.InfinitePlace.mk (complexEmbeddingOf e g)) :
    (P.placeClass hm y).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n := by
  -- A place sends `P.ζ` to the value of its embedding or to the inverse, according to `cmSign`, and
  -- `y` acts on `P.ζ` as the power `k`, its class mod `q₁`. Comparing the two places on `P.ζ`
  -- gives an equation between powers of the primitive root `z`, hence a congruence of exponents.
  set z : PadicAlgCl ℓ := e (P.ζ D.towerExp)
  set k : ℕ := (P.placeMulEquiv D.towerExp y : ZMod (P.q₁ D.towerExp)).val
  have z_prim : IsPrimitiveRoot z (P.q₁ D.towerExp) :=
    isPrimitiveRoot_zeta.map_of_injective e.injective
  have h_places :
      complexEmbeddingOf e g (P.ζ D.towerExp) ^ (cmSign (complexEmbeddingOf e g)).val =
        (complexEmbeddingOf e g' (P.ζ D.towerExp) ^ (cmSign (complexEmbeddingOf e g')).val) ^
          k := by
    rw [← map_zeta_eq_zpow_cmSign, ← map_zeta_eq_zpow_cmSign, ← hy, phi_mul, galOfPlace_zeta,
      map_pow]
  generalize cmSign (complexEmbeddingOf e g) = s,
    cmSign (complexEmbeddingOf e g') = s' at h_places ⊢
  -- carry the equation over to `PadicAlgCl ℓ` by `ιℓ`, then apply `g'`
  have h_padic : (g' * g⁻¹) z ^ s.val = (z ^ s'.val) ^ k := by
    simpa [complexEmbeddingOf] using congrArg (fun w : ℂ ↦ g' (ιℓ w)) h_places
  -- raise to the power `ℓ ^ a`, where `h_act` applies
  have h_pow : z ^ ((ℓ : ℤ) ^ n * s * ℓ ^ a) = z ^ ((s' : ℤ) * k * ℓ ^ a) :=
    calc
      z ^ ((ℓ : ℤ) ^ n * s * ℓ ^ a) = ((z ^ ℓ ^ a) ^ ℓ ^ n) ^ s.val := by
        simp only [← zpow_natCast, ← zpow_mul, Nat.cast_pow, mul_rotate ((ℓ : ℤ) ^ a)]
      _ = ((g' * g⁻¹) z ^ s.val) ^ ℓ ^ a := by
        rw [← h_act, map_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm]
      _ = z ^ ((s' : ℤ) * k * ℓ ^ a) := by
        simp only [h_padic, ← zpow_natCast, ← zpow_mul, Nat.cast_pow]
  have h_dvd : (P.q₁ D.towerExp : ℤ) ∣ (ℓ ^ n * s - s' * k) * ℓ ^ a := by
    have z_ne : z ≠ 0 := z_prim.ne_zero (NeZero.ne _)
    rw [← z_prim.zpow_eq_one_iff_dvd, sub_mul, zpow_sub₀ z_ne, h_pow,
      div_self (zpow_ne_zero _ z_ne)]
  -- modulo `m` the factor `ℓ ^ a` cancels
  have h_dvd_sub : (m : ℤ) ∣ ℓ ^ n * s - s' * k :=
    h_coprime.symm.cast.dvd_of_dvd_mul_right (mod_cast hm.natCast.trans h_dvd)
  have h_mod : ((s' : ℤ) * k : ZMod m) = ℓ ^ n * (s : ℤ) :=
    mod_cast (intCast_eq_intCast_iff_dvd_sub (s' * k) (ℓ ^ n * s) m).2 h_dvd_sub
  -- multiply by the sign `s'`, whose square is `1`
  calc
    (P.placeClass hm y).val = (s' : ℤ) * ((s' : ℤ) * k) := by
      simp [k, placeClass, unitsMap, ← mul_assoc, ← Int.cast_mul]
    _ = (s * s' : ℤ) * ℓ ^ n := by simp [h_mod, mul_comm, mul_left_comm, mul_assoc]

/-- Spacing of the b-places `D.bPlaces`, the sparse set of infinite places of `E` of weight `b` in
the data `D`. Let `e : E → ℚ̄_ℓ` for a prime `ℓ ≤ D.k * D.t = (D.r + 1 - D.m) * (5 * D.r)`, and let
`0 < i < n < l₀ s`, where `s = D.towerExp` and `l₀ s` is the least power of `3` above `27 s`. Let
`g' * g⁻¹` and `g' * g₁⁻¹` in `Gp ℓ` raise `e ζ ^ ℓ ^ a` to the powers `ℓ ^ n` and `ℓ ^ i`, where
`ζ = P.ζ s` generates `E` over `K = ℚ(√-d)`. Each `γ` in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)` gives the complex
embedding `complexEmbeddingOf e γ = ι⁻¹ ∘ γ⁻¹ ∘ e`, for the fixed `ι : ℂ ≃ ℚ̄_ℓ`. If the embeddings
given by `g` and `g'` lie over b-places, then the one given by `g₁` does not. -/
lemma notMem_bPlaces_of_short_arc {e : D.E →+* PadicAlgCl ℓ} {g g' g₁ : Gp ℓ} {a i n : ℕ}
    (h_mem : NumberField.InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
    (h_mem' : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') ∈ D.bPlaces)
    (h_act : (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ n)
    (h_act₁ : (g' * g₁⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ a) = (e (P.ζ D.towerExp) ^ ℓ ^ a) ^ ℓ ^ i)
    (hℓ_le : ℓ ≤ D.k * D.t) (hi_pos : 0 < i) (hi_lt : i < n) (hn_lt : n < l₀ D.towerExp) :
    NumberField.InfinitePlace.mk (complexEmbeddingOf e g₁) ∉ D.bPlaces := by
  -- By `placeClass_eq_cmSign_mul_pow`, the ratios of the places of `g₁` and `g` to that of `g'` are
  -- `± ℓ ^ i` and `± ℓ ^ n` modulo the part of `q₁` prime to `ℓ`, which the sparseness of
  -- `D.bPlaces` excludes.
  intro h_mem₁
  have h_coprime : (ℓ ^ a).Coprime (ordCompl[ℓ] D.q₁) :=
    (Nat.coprime_ordCompl hp.out (NeZero.ne D.q₁)).pow_left a
  let place (γ : Gp ℓ) : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e γ)
  have h_ratio₁ : (P.placeClass (Nat.ordCompl_dvd D.q₁ ℓ) (place g₁ / place g')).val =
      (cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ i :=
    placeClass_eq_cmSign_mul_pow e g₁ g' a i h_act₁ _ _ h_coprime
      (mul_div_cancel (place g') (place g₁))
  have h_ratio : (P.placeClass (Nat.ordCompl_dvd D.q₁ ℓ) (place g / place g')).val =
      (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n :=
    placeClass_eq_cmSign_mul_pow e g g' a n h_act _ _ h_coprime
      (mul_div_cancel (place g') (place g))
  exact D.sparse ℓ hp.out hℓ_le i n hi_pos hi_lt hn_lt
    ⟨place g', h_mem', place g₁, h_mem₁, place g, h_mem,
      cmSign (complexEmbeddingOf e g₁) * cmSign (complexEmbeddingOf e g'),
      cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g'), h_ratio₁, h_ratio⟩

/-- Let the prime `ℓ` divide `D.cyclotomicConductor = q₁ d`, let `e : E → ℚ̄_ℓ`, and let `g`, `g'`
be in `Gp ℓ = Gal(ℚ̄_ℓ/ℚ_ℓ)`. Suppose the complex embeddings
`complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e` and `ι⁻¹ ∘ g'⁻¹ ∘ e`, for the fixed `ι : ℂ ≃ ℚ̄_ℓ`, both
lie over b-places: members of the set `D.bPlaces` of infinite places of `E` of weight `b`, all of
class `-1` modulo `q₀`. Then both or neither belong to the CM type, so their signs `cmSign`
agree. -/
lemma cmSign_eq_of_mem_bPlaces {e : D.E →+* PadicAlgCl ℓ} {g g' : Gp ℓ}
    (h_mem : NumberField.InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
    (h_mem' : NumberField.InfinitePlace.mk (complexEmbeddingOf e g') ∈ D.bPlaces)
    (hℓ_cond : ℓ ∣ D.cyclotomicConductor) :
    cmSign (complexEmbeddingOf e g) = cmSign (complexEmbeddingOf e g') := by
  -- Suppose the signs are opposite, and split by whether `ℓ` divides `q₁` or `ℓ = d`.
  by_contra h_ne
  have h_neg : cmSign (complexEmbeddingOf e g) = -cmSign (complexEmbeddingOf e g') :=
    units_ne_iff_eq_neg.1 h_ne
  by_cases hℓ_q₁ : ℓ ∣ D.q₁
  · -- `ℓ ∣ q₁`: `g * g'⁻¹` sends `x = (1 + √-d) / 2` to `1 - x`, so both have the same norm;
    -- it is `< 1` as `ℓ` divides `x * (1 - x)`, against `x + (1 - x) = 1`.
    set x : PadicAlgCl ℓ := e (P.betaKInE D.towerExp)
    have sqrt_sum : complexEmbeddingOf e g (P.sqrtNegDInE D.towerExp) +
        complexEmbeddingOf e g' (P.sqrtNegDInE D.towerExp) = 0 := by
      rw [map_sqrtNegDInE_eq_cmSign_mul, map_sqrtNegDInE_eq_cmSign_mul, h_neg]
      simp
    -- apply `g ∘ ιℓ` to `sqrt_sum`
    have x_conj : (g * g'⁻¹) x = 1 - x := by
      have h_padic : 2 * x - 1 + (2 * (g * g'⁻¹) x - 1) = 0 := by
        simpa [sqrtNegDInE, map_ofNat, complexEmbeddingOf] using
          congrArg (fun w : ℂ ↦ g (ιℓ w)) sqrt_sum
      linear_combination h_padic / 2
    -- the Galois group acts on `PadicAlgCl ℓ` by isometries
    have norm_eq : ‖1 - x‖ = ‖x‖ := by simpa [← x_conj] using dist_smul (g * g'⁻¹) x 0
    have x_mul : x * (1 - x) = ((P.d + 1) / 4 : ℕ) := by
      simpa [map_ofNat] using congrArg
        (fun w : NumberField.RingOfIntegers (P.E D.towerExp) ↦ e w)
          (P.betaKInE_mul_one_sub D.towerExp)
    have norm_mul_lt : ‖x‖ * ‖x‖ < 1 :=
      calc
        ‖x‖ * ‖x‖ = ‖(((P.d + 1) / 4 : ℕ) : PadicAlgCl ℓ)‖ := by rw [← x_mul, norm_mul, norm_eq]
        _ < 1 := by
          rw [← map_natCast (algebraMap ℚ_[ℓ] _), PadicAlgCl.norm_extends]
          exact Padic.norm_natCast_lt_one_iff.2 (P.dvd_d_add_one_div_four_of_dvd_q₁ out hℓ_q₁)
    have one_le : 1 ≤ ‖x‖ := by simpa [norm_eq] using dist_triangle_max 1 (1 - x) 0
    exact (one_le_mul_of_one_le_of_one_le one_le one_le).not_gt norm_mul_lt
  · -- `ℓ = d`: `g' * g⁻¹` acts on `P.ζ` as some power `d ^ n`, so the ratio of the two places is
    -- both `-d ^ n` and `1` modulo `q₀` (b-places have class `-1`); but no power of `d` is `-1`.
    have ℓ_eq : ℓ = P.d :=
      (Nat.prime_dvd_prime_iff_eq out out).1 ((hp.out.dvd_mul.1 hℓ_cond).resolve_left hℓ_q₁)
    have hζ_pow : (e (P.ζ D.towerExp) ^ ℓ ^ 0) ^ D.q₁ = 1 := by
      simp [← map_pow, isPrimitiveRoot_zeta.pow_eq_one]
    obtain ⟨n, hn⟩ : ∃ n : ℕ,
        (g' * g⁻¹) (e (P.ζ D.towerExp) ^ ℓ ^ 0) = (e (P.ζ D.towerExp) ^ ℓ ^ 0) ^ ℓ ^ n :=
      exists_apply_eq_pow hℓ_q₁ hζ_pow (g' * g⁻¹)
    let τ : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e g)
    let τ' : P.Φ D.towerExp := NumberField.InfinitePlace.mk (complexEmbeddingOf e g')
    have hq₀_dvd : P.q₀ ∣ P.q₁ D.towerExp := P.q₀.dvd_mul_right (towerDeg D.towerExp)
    have h_ratio : (P.placeClass hq₀_dvd (τ / τ')).val =
        (cmSign (complexEmbeddingOf e g) * cmSign (complexEmbeddingOf e g') : ℤ) * ℓ ^ n :=
      placeClass_eq_cmSign_mul_pow e g g' 0 n hn P.q₀ hq₀_dvd (by simp) (mul_div_cancel τ' τ)
    have h_one : (1 : ZMod P.q₀) = -P.d ^ n := by
      simpa [τ, τ', D.placeClass_of_mem_bPlaces, h_mem, h_mem', h_neg, ℓ_eq] using h_ratio
    exact P.d_pow_ne_neg_one n (by rw [h_one, neg_neg])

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

section LocalEmbeddings

open _root_.GRHReadable.New.Period _root_.IsAlgClosed _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Set _root_.Set _root_.Algebra.IsAlgebraic _root_.Setoid _root_.QuotientGroup

variable {ℓ : ℕ} [ThePrime ℓ] {E Γ : Type _} [Field E] [Group Γ] [TopologicalSpace Γ]
  {e : E →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ}

variable [PadicIso ℓ]

/-- Let `j : Γ → Gp ℓ` be an open embedding whose image is the group of elements that fix `e E`
pointwise (`IsCompletionGroup e j`). Then `g` and `g'` give the same complex embedding
`ι⁻¹ ∘ g⁻¹ ∘ e` if and only if `g * g'⁻¹` is in the image of `j`. -/
lemma IsCompletionGroup.complexEmbeddingOf_eq_iff (hj : IsCompletionGroup e j) {g g' : Gp ℓ} :
    complexEmbeddingOf e g = complexEmbeddingOf e g' ↔ g * g'⁻¹ ∈ j.range := by
  have h_range : ∀ g : Gp ℓ, g ∈ j.range ↔ ∀ x : E, g (e x) = e x := hj.2
  -- the left side says that `g⁻¹` and `g'⁻¹` agree on `e E`, the right that `g * g'⁻¹` fixes it
  simp [complexEmbeddingOf, g.symm_apply_eq, eq_comm, RingHom.ext_iff, h_range]

/-- Let `j : Γ → Gp ℓ` be an open embedding whose image is the group of elements that fix `e E`
pointwise. The index of this image is the number of distinct complex embeddings
`complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`, for `g` in `Gp ℓ`. -/
lemma IsCompletionGroup.index_eq_card_range (hj : IsCompletionGroup e j) :
    j.range.index = Nat.card (range (complexEmbeddingOf e)) := by
  -- Two elements give the same embedding iff their inverses lie in one coset of `j.range`.
  have h_left (g g' : Gp ℓ) : leftRel j.range g g' ↔ ker (complexEmbeddingOf e) g⁻¹ g'⁻¹ := by
    simp [hj.complexEmbeddingOf_eq_iff, leftRel_eq]
  exact Nat.card_congr
    ((Quotient.congr (Equiv.inv (Gp ℓ)) h_left).trans
      (quotientKerEquivRange (complexEmbeddingOf e)))

end LocalEmbeddings

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.CrystallineCocycles
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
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

section CrystallineBound

open _root_.GRHReadable.New _root_.GRHReadable.New.Lift _root_.GRHReadable.Nat _root_.Nat _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Period _root_.Real

/-- The crystalline loss `crystallineLoss h b ℓ` is the `ℓ`-adic valuation of `(2 b)!` times the
`h³`-th power of the product of the positive integers in `(b - 30 h³, b + 30 h³]`. If `ℓ ^ n`
divides this number, then `n ≤ crystallineLoss h b ℓ`. -/
lemma New.Selmer.le_crystallineLoss_of_pow_dvd {ℓ h b n : ℕ} [ThePrime ℓ]
    (hn : ℓ ^ n ∣ (2 * b)! * (∏ k ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k) ^ h ^ 3) :
    n ≤ crystallineLoss h b ℓ := by
  rwa [crystallineLoss, ← padicValNat_dvd_iff_le (by simp [factorial_ne_zero, prod_eq_zero_iff])]

/-- The bound `2 b < ℓ (crystallineLoss h b ℓ + 1)` on the crystalline loss `crystallineLoss h b ℓ`,
the `ℓ`-adic valuation of `(2 b)! (∏ k) ^ h³`, where `k` runs over the positive integers in
`(b - 30 h³, b + 30 h³]`. The factor `(2 b)!` alone gives it. -/
lemma New.Selmer.two_mul_lt_mul_crystallineLoss_succ {ℓ : ℕ} [hp : ThePrime ℓ] (h b : ℕ) :
    2 * b < ℓ * (crystallineLoss h b ℓ + 1) := by
  have h_val : padicValNat ℓ (2 * b)! ≤ crystallineLoss h b ℓ :=
    le_crystallineLoss_of_pow_dvd (pow_padicValNat_dvd.mul_right _)
  have h_div : 2 * b / ℓ ≤ padicValNat ℓ (2 * b)! := by
    rw [← padicValNat_mul_div_factorial, padicValNat_factorial_mul]
    exact Nat.le_add_left _ _
  calc 2 * b < ℓ * (2 * b / ℓ + 1) := lt_mul_div_succ _ hp.out.pos
    _ ≤ ℓ * (crystallineLoss h b ℓ + 1) := by grw [h_div, h_val]

/-- If `ℓ` divides some positive integer in `(b - 30 h³, b + 30 h³]`, then the crystalline loss
`crystallineLoss h b ℓ` is at least `h³`. -/
lemma New.Selmer.cube_le_crystallineLoss_of_dvd {ℓ h b n : ℕ} [ThePrime ℓ]
    (hn : n ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3)) (hℓ : ℓ ∣ n) : h ^ 3 ≤ crystallineLoss h b ℓ :=
  le_crystallineLoss_of_pow_dvd
    ((pow_dvd_pow_of_dvd (hℓ.trans (dvd_prod_of_mem _ hn)) _).mul_left _)

/-- If `H ≤ 4 b` and `2 log (4 b) < m`, then `⌊log_ℓ H⌋ < m`, because `log ℓ ≥ 1 / 2`. -/
lemma New.Selmer.natLog_lt_of_two_mul_log_lt {ℓ H b m : ℕ} [hp : ThePrime ℓ]
    (hm : 2 * Real.log (4 * b : ℝ) < m) (hH : H ≤ 4 * b) : ℓ.log H < m := by
  have h_half : (2 : ℝ)⁻¹ ≤ Real.log ℓ := by
    grw [← hp.out.two_le, cast_two, ← one_sub_inv_le_log_of_pos two_pos]
    norm_num
  have h_nonneg : 0 ≤ Real.log (4 * b : ℝ) := by exact_mod_cast log_natCast_nonneg (4 * b)
  rw [← Nat.cast_lt (α := ℝ)]
  calc (ℓ.log H : ℝ) ≤ ℓ.log (4 * b) := by grw [hH]
    _ ≤ logb ℓ (4 * b : ℕ) := natLog_le_logb _ _
    _ = Real.log (4 * b : ℝ) / Real.log ℓ := by simp [logb]
    _ ≤ Real.log (4 * b : ℝ) / 2⁻¹ := by gcongr
    _ = 2 * Real.log (4 * b : ℝ) := by ring
    _ < m := hm

/-- Suppose that `ℓ > G + δ + n` divides no integer in `(b - c, b + c]` and that `δ + n < c`. Then
`NoMultipleNear ℓ n a` holds for `a = b + δ` and for `a = G + δ`: `ℓ` divides no nonzero integer
within `n` of `0` or `± a`. -/
lemma New.Selmer.noMultipleNear_of_forall_not_dvd {ℓ n G b c δ a : ℕ} (h_large : G + δ + n < ℓ)
    (hc : δ + n < c) (h_not : ∀ u ∈ Ioc (b - c) (b + c), ¬ℓ ∣ u) (ha : a = b + δ ∨ a = G + δ) :
    Lift.NoMultipleNear ℓ n a := by
  intro u hu₀ hu h_dvd
  -- a nonzero multiple of `ℓ` is too large for the windows at `0` and `± (G + δ)`
  have h_le : ℓ ≤ u.natAbs := Int.natAbs_le_of_dvd_ne_zero h_dvd hu₀
  refine h_not u.natAbs ?_ (Int.natCast_dvd.mp h_dvd)
  simp only [abs_le, mem_Ioc] at hu ⊢
  omega

open scoped _root_.Classical in
/-- Let `k` be a Kummer chart of `Γ`. Its letters `i` are the units of `𝔽_{ℓ^f}`, and
`ω = theta (k.letterTeich i)` is the root of unity in `ℂ_ℓ` that Fontaine's map `θ` gives to the
Teichmüller lift of `i`; `ζ` in `O` has `ζ ^ (ℓ ^ f - 1) = 1`. `FitsWindows η ε a W V` says
`V ⊆ [-η, η] ∪ ε · [a, a + W]`. Let the jump sets `U g` fit the windows with sign `ε g`, with
`a = b + δ` at thick `g` (`th g`) and `a = G + δ` at thin ones, and let `g ζ` determine thickness
and sign through `T` and `s` at thick `g`, and at all `g` if `Q < ℓ`. Then `k.letterJumps ζ U i`,
the union of `{0}` and the `U g` with `g ζ = ω`, fits the windows given by `T ω` and `s ω`, with the
low window widened to `[-2 G, 2 G]` if `ℓ ≤ Q`: it holds the old low window as `η ≤ G`, and the far
windows of the thin `g` as `δ + W ≤ G`. -/
lemma New.Selmer.fitsWindows_letterJumps {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    {O : CoeffRing ℓ} {k : KummerChart Γ} {ζ : k.LetterRoot O} {Q G b δ η W : ℕ}
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} {T : ℂ_[ℓ] → Prop} {s : ℂ_[ℓ] → ℤˣ}
    (h_thick : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], th g ∨ Q < ℓ → (th g ↔ T (g ζ)))
    (h_sign : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], th g ∨ Q < ℓ → ε g = s (g ζ))
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], FitsWindows η (ε g) ((if th g then b else G) + δ) W (U g))
    (hη : η ≤ G) (hW : δ + W ≤ G) (i : k.Letter) :
    FitsWindows (if ℓ ≤ Q then 2 * G else η) (s (theta (k.letterTeich i)))
      (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U i) := by
  intro u hu
  obtain rfl | hu := mem_insert.1 hu
  · exact .inl ⟨by omega, by omega⟩
  obtain ⟨g, h_letter, hu_g⟩ :
      ∃ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], g ζ = theta (k.letterTeich i) ∧ u ∈ U g := by
    simpa using mem_biUnion.1 hu
  -- `u` is in the low window or in the far window of `g`, as `FitsWindows` says.
  have h_win := hU g u hu_g
  rw [← h_letter]
  by_cases h_read : th g ∨ Q < ℓ
  · -- The letter reads `th g` and `ε g`, so only the low window changes.
    simp only [← h_sign g h_read, ← h_thick g h_read, ← ite_add]
    exact h_win.imp_left fun h_low ↦ by split_ifs <;> omega
  · -- The embedding is thin and `ℓ ≤ Q`: both windows of `g` lie in `[-2 G, 2 G]`.
    obtain ⟨h_thin, hℓ⟩ := not_or.1 h_read
    rw [ite_eq_right h_thin] at h_win
    rw [ite_eq_left (not_lt.1 hℓ)]
    omega

/-- Assume the size conditions `CrystallineSizes`, that the ramification index `e` of the Kummer
chart `k` is at most `h`, and that `2 (b + δ) < h² K`. Then `20 (⌊log_ℓ h³⌋ + 1 + d) · 2 G + ⌊log_ℓ
(2 (b + δ + 10 G))⌋ ≤ K`, where `d = k.differentBound` is `0` if `e = 1` and `v_ℓ(e) + 1`
otherwise. -/
lemma New.Selmer.CrystallineSizes.differentBound_mul_add_log_le {ℓ : ℕ} [ThePrime ℓ]
    [Γ : GroupOverGp ℓ] {k : KummerChart Γ} {Q m h G b δ η W K : ℕ}
    (h_sizes : CrystallineSizes Q m h G b δ η W) (he : k.e ≤ h) (hK : 2 * (b + δ) < h ^ 2 * K) :
    20 * (ℓ.log (h ^ 3) + 1 + k.differentBound) * (2 * G) +
      ℓ.log (2 * (b + δ + 5 * (2 * G))) ≤ K := by
  -- The bracket is at most `h`, the logarithm at most `h G`, and `41 G h ≤ K` because
  -- `198 G h³ ≤ 2 b < h² K`.
  have ⟨_, (hQ : 99 * (Q * Q + (W + 1) * Q + Q + W + m) ≤ h), (hG : 99 * h ^ 3 ≤ G),
    (hb : 99 * (G * h ^ 3 + G) ≤ b), _, (hδ : δ < η),
    (hη : 99 * ((η + W) * Q + η + h) ≤ h ^ 3)⟩ := h_sizes
  have h_log {H : ℕ} (hH : H ≤ 4 * b) : ℓ.log H < m :=
    natLog_lt_of_two_mul_log_lt h_sizes.log_lt hH
  have h_bracket : ℓ.log (h ^ 3) + 1 + k.differentBound ≤ h := by
    have h_cube : ℓ.log (h ^ 3) < m := h_log (by omega)
    have h_val : padicValNat ℓ k.e < m := (padicValNat_le_nat_log k.e).trans_lt (h_log (by omega))
    grw [KummerChart.differentBound, ite_le_sup]
    omega
  have h_last : ℓ.log (2 * (b + δ + 5 * (2 * G))) ≤ h * G :=
    calc _ ≤ m := (h_log (by omega)).le
      _ ≤ h := by omega
      _ ≤ h * G := Nat.le_mul_of_pos_right h (by omega)
  grw [h_bracket, h_last]
  nlinarith only [hK, hb]

/-- The exponent for small primes `ℓ ≤ Q`. Let `Γ → G_ℓ` be an open embedding. The hypothesis
`h_sizes` is the list of inequalities `Q² ≪ h`, `m ≪ h`, `W Q ≪ h`, `h³ ≪ G`, `h³ G ≪ b`,
`Q η ≪ h³`, `2 log (4 b) < m` and `δ < η`. `InClass ⊤ ⊥ U` is the class of crystalline lattices
whose Hodge–Tate jumps at each embedding `g` of `O` lie in `U g`; let `L` lie in the class for `U'`.
Let `k` be a Kummer chart of `Γ`. The letters `i` of `k` are the units of `𝔽_{ℓ^f}`; `ζ` in `O` has
`ζ ^ (ℓ ^ f - 1) = 1`, and `k.letterJumps ζ U i` is the union of `{0}` and the sets `U g` for the
embeddings `g : O → ℂ_ℓ` such that `g ζ` is the Teichmüller root of unity of `i`. The predicate `T`
(thick) and the sign `s` on `ℂ_ℓ` satisfy `LettersReadThick`: the ramification of `k` is at most
`h`, the chart is unramified with `ℓ ≥ 7` or `s` is constant, and thick values are sparse along
`z ↦ z ^ ℓ`; `ι`, `letter`, `th`, `ε` enter only through `h_chart`. At each letter let the jumps
from `U` and `U'` lie in the union of `[-2 G, 2 G]` and opposite far windows of width `W`, starting
at `b + δ` if the letter is thick and at `G + δ` otherwise. If `2 (b + δ) < h² K`, then
`ℓ ^ (10⁴ K (⌊log_ℓ h³⌋ + 1))` times any crystalline cocycle of `L` is orthogonal under cup products
to the class for `U`. -/
lemma New.Selmer.LettersReadThick.hasCupExponent_of_le {ℓ : ℕ} [hp : ThePrime ℓ]
    [Γ : GroupOverGp ℓ] [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} {k : KummerChart Γ} {ι : Type} {letter : ι → ℂ_[ℓ]}
    {th : ι → Prop} {ε : ι → ℤˣ} {Q m h G b δ η W K : ℕ} {T : ℂ_[ℓ] → Prop} [DecidablePred T]
    {s : ℂ_[ℓ] → ℤˣ} (h_chart : LettersReadThick k letter th ε Q h T s)
    (h_sizes : CrystallineSizes Q m h G b δ η W) (hℓ : ℓ ≤ Q) (hK : 2 * (b + δ) < h ^ 2 * K)
    (ζ : k.LetterRoot O) (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ i : k.Letter, FitsWindows (2 * G) (-s (theta (k.letterTeich i)))
      (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter, FitsWindows (2 * G) (s (theta (k.letterTeich i)))
      (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U' i)) :
    HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 4 * (K * (ℓ.log (h ^ 3) + 1))) := by
  -- The thick letters are sparse, with gaps measured up to `J = ⌊log_ℓ h³⌋`, so
  -- `hasCupExponent_sparse_thick` applies with low window `[-2 G, 2 G]` and costs `2 K` and `K`.
  have ⟨_, hQ, (hG : 99 * h ^ 3 ≤ G), (hb : 99 * (G * h ^ 3 + G) ≤ b), _, hδ, hη⟩ := h_sizes
  have he : k.e ≤ h := h_chart.e_le
  have h_pow : h ^ 3 ≤ ℓ ^ (ℓ.log (h ^ 3) + 1) := (lt_pow_succ_log_self hp.out.one_lt _).le
  have h_depth : k.e * (2 * (b + δ + 5 * (2 * G))) ≤ ℓ ^ (ℓ.log (h ^ 3) + 1) * (2 * K) := by
    have h_le : 2 * (b + δ + 5 * (2 * G)) ≤ 2 * (2 * (b + δ)) := by omega
    grw [← h_pow, h_le, hK, he]
    linarith
  have h_far : 10 * ℓ ^ ℓ.log (h ^ 3) * (2 * G) ≤ b + δ := by
    grw [pow_log_le_self _ (by omega)]
    linarith
  have h_sign : k.IsUnramified ∧ 7 ≤ ℓ ∧ 10 * ℓ ^ ℓ.log (h ^ 3) * (2 * G) ≤ b + δ ∨
      (∀ i i' : k.Letter, s (theta (k.letterTeich i)) = s (theta (k.letterTeich i'))) ∧
        8 * k.e ≤ ℓ ^ (ℓ.log (h ^ 3) + 1) := by
    obtain ⟨h_un, h_seven⟩ | ⟨-, h_same⟩ := h_chart.isUnramified_or_sign_eq
    · exact .inl ⟨h_un, h_seven, h_far⟩
    · exact .inr ⟨fun i i' ↦ h_same _ _, h_pow.trans' (by omega)⟩
  have h_gaps : 1 ≤ ℓ.log (h ^ 3) := Nat.log_pos hp.out.one_lt (by omega)
  have h_sparse (i : k.Letter) : ∀ a ∈ Icc 1 (ℓ.log (h ^ 3)), ∀ a' ∈ Icc 1 (ℓ.log (h ^ 3)),
      T (theta (k.letterTeich i)) → T (theta (k.letterTeich ((k.letterFrob ^ a) i))) →
        ¬T (theta (k.letterTeich ((k.letterFrob ^ (a + a')) i))) := by
    -- The Frobenius on letters is `z ↦ z ^ ℓ`.
    have h_shift (t : ℕ) : ⇑(k.letterFrob ^ t) = fun i ↦ i ^ ℓ ^ t :=
      (k.letterFrob.coe_pow t).trans (pow_iterate ℓ t)
    simpa [h_shift] using h_chart.not_thick_pow hℓ (theta (k.letterTeich i))
  have h_exp : HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 3 * (2 * K + (ℓ.log (h ^ 3) + 1) * K)) :=
    k.hasCupExponent_sparse_thick ζ h_open (by omega) hL hU hU' (by omega) h_gaps h_sparse h_sign
      h_depth (h_sizes.differentBound_mul_add_log_le he hK)
  exact h_exp.mono (by lia)

/-- The gap condition for small loss. Under the size conditions `h_sizes`, let `2 b < ℓ (v + 1)`
with `v < h³`, and let `ℓ` divide no integer in `(b - 30 h³, b + 30 h³]`. Then `ℓ` divides no
nonzero integer within `6 (2 (v + 1) + η + W)` of `0` or `± a`, for `a = b + δ` and `a = G + δ`. -/
lemma New.Selmer.CrystallineSizes.noMultipleNear {ℓ Q m h G b δ η W v a : ℕ}
    (h_sizes : CrystallineSizes Q m h G b δ η W) (h_loss : 2 * b < ℓ * (v + 1)) (hv : v < h ^ 3)
    (h_not : ∀ u ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), ¬ℓ ∣ u) (ha : a = b + δ ∨ a = G + δ) :
    NoMultipleNear ℓ (6 * (2 * (v + 1) + η + W)) a := by
  have ⟨_, (hQ : 99 * (Q * Q + (W + 1) * Q + Q + W + m) ≤ h), (hG : 99 * h ^ 3 ≤ G),
    (hb : 99 * (G * h ^ 3 + G) ≤ b), _, (hδ : δ < η),
    (hη : 99 * ((η + W) * Q + η + h) ≤ h ^ 3)⟩ := h_sizes
  have h_large : 9 * G ≤ ℓ := by nlinarith only [h_loss, hv, hb]
  have h_lt : G + δ + 6 * (2 * (v + 1) + η + W) < ℓ := by omega
  exact noMultipleNear_of_forall_not_dvd h_lt (by omega) h_not ha

open scoped _root_.Classical in
/-- Let `Γ → G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` be an open embedding (`h_open`), `O` the ring of integers of a
finite Galois extension of `ℚ_ℓ`, and `L` a finite free `O`-module with an action of `Γ`. Each
embedding `g` of `O` into `ℂ_ℓ` is thick (`th g`) or thin, has a sign `ε g`, and has finite sets
`U g` and `U' g` of allowed Hodge–Tate jumps; `InClass ⊤ ⊥ U` is the class of crystalline lattices
whose jumps at each `g` lie in `U g`. Assume:
* `h_sizes`: `Q² ≪ h`, `h³ ≪ G`, `h³ G ≪ b`, `Q η ≪ h³`, `2 log (4 b) < m` and `δ < η`, in the
  explicit form of `CrystallineSizes`;
* `hU`, `hU'`: with `a = b + δ` at thick `g` and `a = G + δ` at thin `g`, the set `U g` lies in
  `[-η, η] ∪ -ε g · [a, a + W]` and `U' g` lies in `[-η, η] ∪ ε g · [a, a + W]`;
* `hL`: `L` is crystalline with jumps in `U'`;
* `h_jumps`: either the negative members of all `U g` and `U' g` are at most `-h / 2` and at most
  `μ` jumps of `L` at each `g` lie in `[-η, η]`, or every `U' g` lies in `[-η, 0]`;
* `h_chart`: `k` is a Kummer chart of `Γ` of degree `e f = [G_ℓ : Γ]` and ramification `e ≤ h`, and
  `ζ` in `O` has `ζ ^ (ℓ ^ f - 1) = 1`. At thick `g`, and at all `g` if `Q < ℓ`, thickness is
  `T (g ζ)` and the sign is `s (g ζ)`. The chart is unramified with `ℓ ≥ 7`, or `ℓ ≤ Q` and `s` is
  constant. If `ℓ ≤ Q`, no three values with `T` follow one another at distances at most `log_ℓ h³`
  along `z ↦ z ^ ℓ`;
* `hy`: `y ≥ 10⁵ (rank L · ⌊2 λ / Q⌋ · m + μ λ)`, where `λ = crystallineLoss h b ℓ` is the `ℓ`-adic
  valuation of `(2 b)! (∏ n) ^ h³`, with `n` over the positive integers in `(b - 30 h³, b + 30 h³]`.

The defect `dualDefect (InClass ⊤ ⊥ U) L` is the length of the crystalline cocycles of `L` modulo
those orthogonal, under cup products, to the crystalline cocycles of all lattices in the class.
Normalised so that `O / ℓ` has length `1`, it is at most `[G_ℓ : Γ] · y`. -/
lemma New.Selmer.normLength_dualDefect_le_of_crystallineSizes {ℓ : ℕ} [hp : ThePrime ℓ]
    [Γ : GroupOverGp ℓ] [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    (Q m h μ : ℕ) {G b δ η W : ℕ} {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} (h_sizes : CrystallineSizes Q m h G b δ η W)
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], FitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], FitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (hL : InClass ⊤ ⊥ U' L)
    (h_jumps : HasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Icc (-η : ℤ) 0)
    {y : NNReal}
    (hy : (10 ^ 5 * (finrank O L * (2 * crystallineLoss h b ℓ / Q * m) +
      μ * crystallineLoss h b ℓ) : ℕ) ≤ y)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (k : KummerChart Γ) (ζ : k.LetterRoot O) {T : ℂ_[ℓ] → Prop} {s : ℂ_[ℓ] → ℤˣ}
    (h_chart : LettersReadThick k (fun g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ g ζ) th ε Q h T s) :
    O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y := by
  -- Write `v = crystallineLoss h b ℓ` and `K = ⌊2 v / Q⌋`. If `ℓ ≤ Q` or `v ≥ h³`, a power
  -- `ℓ ^ (10⁴ K x)` with `x ≤ m` carries `crysCocycles` into the annihilator, which gives the
  -- bound. Otherwise `ℓ` divides no nonzero integer near the windows, and
  -- `normLength_dualDefect_le_of_noMultipleNear` applies.
  have hQ : 99 * (Q * Q + (W + 1) * Q + Q + W + m) ≤ h := h_sizes.sq_le
  have hG : 99 * h ^ 3 ≤ G := h_sizes.cube_le
  have hb : 99 * (G * h ^ 3 + G) ≤ b := h_sizes.mul_cube_le
  have hδ : δ < η := h_sizes.shift_lt
  have hη : 99 * ((η + W) * Q + η + h) ≤ h ^ 3 := h_sizes.low_le
  have hη_le : η ≤ G := by omega
  have hW_le : δ + W ≤ G := by omega
  -- Besides `hy`, only these facts about `v` and `K` are used below.
  have h_loss : 2 * b < ℓ * (crystallineLoss h b ℓ + 1) := two_mul_lt_mul_crystallineLoss_succ h b
  have h_cube {n : ℕ} (hn : n ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3)) (h_dvd : ℓ ∣ n) :
      h ^ 3 ≤ crystallineLoss h b ℓ := cube_le_crystallineLoss_of_dvd hn h_dvd
  have hK : 2 * crystallineLoss h b ℓ < 2 * crystallineLoss h b ℓ / Q * Q + Q :=
    lt_div_mul_add h_sizes.bound_pos
  generalize crystallineLoss h b ℓ = v at *
  generalize 2 * v / Q = K at *
  -- The windows in terms of the letters.
  have h_winU (i : k.Letter) :
      FitsWindows (if ℓ ≤ Q then 2 * G else η) (-s (theta (k.letterTeich i)))
        (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U i) :=
    fitsWindows_letterJumps (s := fun z ↦ -s z) h_chart.thick_iff
      (fun g hg ↦ congrArg Neg.neg (h_chart.sign_eq g hg)) hU hη_le hW_le i
  have h_winU' (i : k.Letter) :
      FitsWindows (if ℓ ≤ Q then 2 * G else η) (s (theta (k.letterTeich i)))
        (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U' i) :=
    fitsWindows_letterJumps h_chart.thick_iff h_chart.sign_eq hU' hη_le hW_le i
  -- An exponent `10⁴ K x` with `x ≤ m` is small enough for the bound.
  have h_exp {x : ℕ} (hx : x ≤ m) : finrank O L * (2 * (10 ^ 4 * (K * x) : ℕ)) ≤ y := by
    refine hy.trans' (mod_cast ?_)
    grw [hx]
    ring_nf
    omega
  by_cases hℓ : ℓ ≤ Q
  · -- For small `ℓ` the thick letters are sparse.
    simp only [hℓ, ite_true] at h_winU h_winU'
    have hbK : 2 * (b + δ) < h ^ 2 * K := by
      have h_add : h + δ ≤ b := by omega
      nlinarith only [hK, h_loss, hℓ, hQ, h.le_mul_self, h_add]
    have h_log : ℓ.log (h ^ 3) < m := natLog_lt_of_two_mul_log_lt h_sizes.log_lt (by omega)
    exact normLength_dualDefect_le_of_hasCupExponent hL.isPotentiallyCrystalline (h_exp h_log)
      (h_chart.hasCupExponent_of_le h_sizes hℓ hbK ζ h_open hL h_winU h_winU')
  -- From now on `ℓ > Q`, so the chart is unramified and `ℓ ≥ 7`.
  simp only [hℓ, ite_false] at h_winU h_winU'
  obtain ⟨h_un, h_seven⟩ : k.IsUnramified ∧ 7 ≤ ℓ :=
    h_chart.isUnramified_or_sign_eq.resolve_right fun ⟨h_le, _⟩ ↦ hℓ h_le
  by_cases hv : h ^ 3 ≤ v
  · exact normLength_dualDefect_le_of_hasCupExponent hL.isPotentiallyCrystalline (h_exp le_rfl)
      (h_sizes.hasCupExponent_of_cube_le h_un h_seven (not_le.1 hℓ) ζ h_open hL h_winU h_winU'
        h_loss hv hK)
  -- If `v < h³`, then `ℓ` divides no integer near `b`.
  have h_gap (z : ℂ_[ℓ]) :
      NoMultipleNear ℓ (6 * (2 * (v + 1) + η + W)) (if T z then b + δ else G + δ : ℕ) :=
    h_sizes.noMultipleNear h_loss (not_le.1 hv) (fun u hu h_dvd ↦ hv (h_cube hu h_dvd))
      (ite_eq_or_eq (T z) (b + δ) (G + δ))
  have h_index : k.f = Γ.overGp.toGp.range.index := by
    obtain ⟨-, he_one : k.e = 1, -⟩ := h_un
    rw [← h_chart.e_mul_f_eq_index, he_one, one_mul]
  exact normLength_dualDefect_le_of_noMultipleNear h_sizes h_un h_seven h_index ζ h_open hL
    h_winU h_winU' h_jumps h_loss (not_le.1 hv) hK (fun i ↦ h_gap (theta (k.letterTeich i))) hy

end CrystallineBound
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.CrystallineDefect
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasLogBound_deltaE _root_.GRHReadable.New.Data.hasLogBound_rootDisc _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeZeroNatHSubPrimeNormOfNat _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piMBar_ne_zero _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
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

/-- Let `w_i = D.liftWeight i` be the `i`-th weight at the place of `σ`, and let `ε = cmSign σ` be
`1` if `σ` is in the CM type and `-1` otherwise. Let each member of `J` be low
(`Δ / 4 ≤ |u| ≤ 2 m Δ` with `Δ = D.gap`) or within `D.t` of `-ε w_i`, and let each member of `U` lie
in `J` or in `[0, t)`, with `t ≤ D.t`. Put `η = h₂² + 1` with `h₂ = D.halfGap`, and let
`S = farWindowStart D i σ`, which equals `w_i - 2 D.t`. Then `U` lies in the union of `[-η, η]` and
`-ε [S, S + 4 D.t]`, and the dual jumps `-u - 1` lie in the union of `[-η, η]` and
`ε [S, S + 4 D.t]`. -/
lemma New.Selmer.fitsWindows_and_image_neg_sub_one {P : Parameters} {D : Data P} {t i : ℕ}
    {σ : D.E →+* ℂ} {J : Multiset ℤ} {U : Finset ℤ} (ht : t ≤ D.t)
    (hJ : ∀ u ∈ J, D.gap ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * D.m * D.gap ∨
      |cmSign σ * u + D.liftWeight i (InfinitePlace.mk σ)| ≤ D.t)
    (hU : ∀ u ∈ U, u ∈ J ∨ ∃ c < t, u = (c : ℕ)) :
    FitsWindows (D.halfGap ^ 2 + 1) (-cmSign σ) (farWindowStart D i σ) (4 * D.t) U ∧
      FitsWindows (D.halfGap ^ 2 + 1) (cmSign σ) (farWindowStart D i σ) (4 * D.t)
        (U.image fun u : ℤ ↦ -u - 1) := by
  have ht_pos : 0 < D.t := D.t_odd.pos
  have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
  have h_low_le : 2 * D.m * D.gap ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  set S : ℕ := farWindowStart D i σ with hS
  have hw : D.liftWeight i (.mk σ) = S + 2 * D.t := by
    simp only [hS, liftWeight_eq, weight_eq_ite, farWindowStart]
    split_ifs <;> omega
  -- A member of `U` is low, or `∓ u` lies within `D.t` of `w_i = S + 2 D.t`.
  have h_range (u : ℤ) (hu : u ∈ U) :
      u.natAbs ≤ D.halfGap ^ 2 ∨
      ((cmSign σ : ℤ) = 1 ∧ S + D.t ≤ -u ∧ -u ≤ S + 3 * D.t) ∨
      ((cmSign σ : ℤ) = -1 ∧ S + D.t ≤ u ∧ u ≤ S + 3 * D.t) := by
    obtain huJ | ⟨c, hc, rfl⟩ := hU u hu
    · obtain ⟨-, h_low⟩ | h_high := hJ u huJ
      · exact .inl (h_low.trans h_low_le)
      have hσ : (cmSign σ : ℤ) = 1 ∨ (cmSign σ : ℤ) = -1 := Int.isUnit_iff.1 (cmSign σ).isUnit
      rw [hw, abs_le] at h_high
      lia
    · rw [sq]
      have h_sq : D.halfGap ≤ D.halfGap * D.halfGap := D.halfGap.le_mul_self
      omega
  refine ⟨fun u hu ↦ ?_, forall_mem_image.2 fun u hu ↦ ?_⟩
  · specialize h_range u hu
    rw [Units.val_neg]
    omega
  · specialize h_range u hu
    omega

/-- If `2 ≤ h²`, the members `a` of `J` whose dual jump `-a - 1` lies in `[-h² - 1, h² + 1]` are
at most as many as those with `|a| ≤ 2 h²`, both counted with multiplicity. -/
lemma New.Selmer.sum_count_neg_sub_one_le {h : ℕ} (hh : 2 ≤ h ^ 2) (J : Multiset ℤ) :
    ∑ u ∈ Finset.Icc (-1 + -(h : ℤ) ^ 2) ((h : ℤ) ^ 2 + 1), Multiset.count (-u - 1) J ≤
      J.countP (·.natAbs ≤ 2 * h ^ 2) := by
  induction J using Multiset.induction with
  | empty => simp
  | cons a J ih =>
    -- The new member `a` is counted on the left at `u = -a - 1` only.
    have h_iff (u : ℤ) : -u - 1 = a ↔ u = -a - 1 := by omega
    simp only [Multiset.count_cons, Multiset.countP_cons, sum_add_distrib, h_iff, sum_ite_eq',
      mem_Icc]
    lia

/-- A relation between two letters determines the action on roots of unity: if `ζ` in `O` is a
primitive `N`-th root of unity and `g' ζ = (g ζ) ^ n`, then `g' g⁻¹` raises every `N`-th root of
unity to the power `n`. -/
lemma New.Selmer.smul_eq_pow_of_coefficientEmbedding_eq_pow {ℓ N n : ℕ} [ThePrime ℓ] [NeZero N]
    {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ N) {g g' : Gp ℓ}
    (h_pow : coefficientEmbedding O g' ζ = coefficientEmbedding O g ζ ^ n) :
    ∀ z : PadicAlgCl ℓ, z ^ N = 1 → (g' * g⁻¹) • z = z ^ n := by
  have h_prim : IsPrimitiveRoot (g ζ) N :=
    (IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ).map_of_injective g.injective
  have h_smul : (g' * g⁻¹) • g ζ = g ζ ^ n := by simpa [coefficientEmbedding, ← map_pow] using h_pow
  exact cyclotomicCharMod_eq_iff.mp (cyclotomicCharMod_eq_of_isPrimitiveRoot h_prim h_smul)

/-- Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that
fix `e E`. Let `k` be a Kummer chart of `Γ` (a subring `W(𝔽_{ℓ^f})⟦z⟧` of `A_inf` adapted to `Γ`)
that is unramified, with `f = k.f`, and let `ζ` in `O` be a primitive `(ℓ ^ f - 1)`-th root of
unity. If `g ζ = g' ζ`, where `coefficientEmbedding O g` is the embedding `x ↦ g x` of `O ⊆ ℚ̄_ℓ`
into `ℂ_ℓ`, then `g` and `g'` give the same complex embedding of `E`. -/
lemma New.Selmer.complexEmbeddingOf_eq_of_coefficientEmbedding_eq {P : Parameters} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} (h_group : IsCompletionGroup e 𝒥.toGp) {k : KummerChart ⟨Γ⟩}
    (h_un : k.IsUnramified) {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ (ℓ ^ k.f.val - 1))
    {g g' : Gp ℓ} (h_eq : coefficientEmbedding O g ζ = coefficientEmbedding O g' ζ) :
    complexEmbeddingOf e g = complexEmbeddingOf e g' := by
  -- The element `g g'⁻¹` fixes the constants `W(𝔽_{ℓ^f})` of the chart (`FixesLambda`) and the
  -- image `theta k.z = -ℓ` of its variable, so it lies in the image of `Γ`.
  have h_roots : ∀ z : PadicAlgCl ℓ, z ^ (ℓ ^ k.f.val - 1) = 1 → (g * g'⁻¹) • z = z ^ 1 :=
    smul_eq_pow_of_coefficientEmbedding_eq_pow hζ (h_eq.trans (pow_one _).symm)
  have h_const : FixesLambda k.f (g * g'⁻¹) :=
    (fixes_roots_iff_fixesLambda _).mp (by simpa using h_roots)
  have h_z : (g * g'⁻¹) • theta k.z = theta k.z := by
    obtain ⟨hE : k.E = k.z + ℓ, -⟩ := h_un
    rw [← sub_eq_iff_eq_add.mpr hE]
    simp [k.theta_E]
  have h_mem : g * g'⁻¹ ∈ 𝒥.toGp.range := k.chart_isChartOf _ ⟨h_const, h_z⟩
  exact h_group.complexEmbeddingOf_eq_iff.mpr h_mem

/-- If a Frobenius `F` for `ℓ ^ f` (`IsFrob (intQpBar ℓ) (ℓ ^ f) F`) fixes a primitive `N`-th root
of unity `z`, then `z ^ ℓ ^ v` is an `(ℓ ^ f - 1)`-th root of unity. Here `v = N.factorization ℓ` is
the `ℓ`-adic valuation of `N`, so `z ^ ℓ ^ v` has order prime to `ℓ`. -/
lemma New.Selmer.pow_ordProj_pow_sub_one_eq_one {ℓ N : ℕ} [hp : ThePrime ℓ] [NeZero N] {f : ℕ+}
    {F : Gp ℓ} (hF : IsFrob (intQpBar ℓ) (ℓ ^ f.val) F) {z : PadicAlgCl ℓ}
    (hz : IsPrimitiveRoot z N) (h_fix : F z = z) :
    (z ^ ℓ ^ N.factorization ℓ) ^ (ℓ ^ f.val - 1) = 1 := by
  set ξ : PadicAlgCl ℓ := z ^ ℓ ^ N.factorization ℓ with hξ
  have h_prim : IsPrimitiveRoot ξ (N / ℓ ^ N.factorization ℓ) :=
    hz.pow_of_dvd (NeZero.ne _) (ordProj_dvd N ℓ)
  have h_frob : F ξ = ξ ^ ℓ ^ f.val :=
    apply_eq_pow_of_isFrob hF (not_dvd_ordCompl hp.out (NeZero.ne N)) h_prim.pow_eq_one
  have h_mul : ξ ^ (ℓ ^ f.val - 1) * ξ = ξ := by
    rw [pow_sub_one_mul (NeZero.ne _), ← h_frob, hξ, map_pow, h_fix]
  exact (mul_eq_right₀ (pow_ne_zero _ (hz.ne_zero (NeZero.ne N)))).1 h_mul

/-- No three b-places follow one another closely along `z ↦ z ^ ℓ`, for `ℓ ≤ D.k * D.t`. Here
`D.bPlaces` is the sparse set of infinite places of `E = D.E` of weight `D.natB`. Let `j : Γ → G_ℓ`
be an open embedding onto the elements that fix `e E`, let its image contain `F` acting as
`x ↦ x ^ ℓ ^ f` on the residue field of the valuation ring `intQpBar ℓ` of `ℚ̄_ℓ`, and let `ζ` in
`O` be a primitive `(ℓ ^ f - 1)`-th root of unity. Write `g ζ` for `coefficientEmbedding O g ζ`. If
`g₁ ζ = (g₀ ζ) ^ ℓ ^ a` and `g₂ ζ = (g₀ ζ) ^ ℓ ^ (a + b)` with `1 ≤ a, b ≤ ⌊log_ℓ (D.halfGap ^ 3)⌋`,
and the complex embeddings `complexEmbeddingOf e g` of `E` for `g = g₀` and `g = g₂` lie at places
in `D.bPlaces`, then that for `g = g₁` does not. -/
lemma New.Selmer.notMem_bPlaces_of_coefficientEmbedding_eq_pow {P : Parameters} {D : Data P} {ℓ : ℕ}
    [hp : ThePrime ℓ] [PadicIso ℓ] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ} (hj : IsCompletionGroup e j) {f : ℕ+} {F : Gp ℓ}
    (hF_mem : F ∈ j.range) (hF : IsFrob (intQpBar ℓ) (ℓ ^ f.val) F) (hℓ : ℓ ≤ D.k * D.t)
    {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ (ℓ ^ f.val - 1)) {a b : ℕ}
    (ha : a ∈ Icc 1 (ℓ.log (D.halfGap ^ 3))) (hb : b ∈ Icc 1 (ℓ.log (D.halfGap ^ 3)))
    {g₀ g₁ g₂ : Gp ℓ} (hg₁ : coefficientEmbedding O g₁ ζ = coefficientEmbedding O g₀ ζ ^ ℓ ^ a)
    (hg₂ : coefficientEmbedding O g₂ ζ = coefficientEmbedding O g₀ ζ ^ ℓ ^ (a + b))
    (h_mem₀ : InfinitePlace.mk (complexEmbeddingOf e g₀) ∈ D.bPlaces)
    (h_mem₂ : InfinitePlace.mk (complexEmbeddingOf e g₂) ∈ D.bPlaces) :
    InfinitePlace.mk (complexEmbeddingOf e g₁) ∉ D.bPlaces := by
  -- By `notMem_bPlaces_of_short_arc` it suffices that `g₂ g₀⁻¹` and `g₂ g₁⁻¹` raise `ξ` to the
  -- powers `ℓ ^ (a + b)` and `ℓ ^ b`, with `a + b < l₀`. Here `ξ` is the prime-to-`ℓ` part of the
  -- `q₁`-th root of unity `P.ζ D.towerExp`.
  let ξ : PadicAlgCl ℓ := e (P.ζ D.towerExp) ^ ℓ ^ (P.q₁ D.towerExp).factorization ℓ
  obtain ⟨-, h_range : ∀ g : Gp ℓ, g ∈ j.range ↔ ∀ x : D.E, g (e x) = e x⟩ := hj
  have hξ : ξ ^ (ℓ ^ f.val - 1) = 1 :=
    pow_ordProj_pow_sub_one_eq_one hF (P.isPrimitiveRoot_zeta.map_of_injective e.injective)
      ((h_range F).1 hF_mem _)
  have h_log : ℓ.log (D.halfGap ^ 3) ≤ D.towerExp * 12 := by
    have h_size : D.halfGap ^ 3 ≤ (2 ^ D.towerExp) ^ 12 := D.nat_le_of_hasLogBound
    simpa [← pow_mul 2] using log_mono .refl hp.out.one_lt h_size
  have hg₂₁ : coefficientEmbedding O g₂ ζ = coefficientEmbedding O g₁ ζ ^ ℓ ^ b := by
    rw [hg₂, hg₁, pow_add, pow_mul]
  obtain ⟨hb_pos, hb_lt, h_short⟩ : 0 < b ∧ b < a + b ∧ a + b ≤ 27 * D.towerExp := by
    rw [mem_Icc] at ha hb
    omega
  exact notMem_bPlaces_of_short_arc h_mem₀ h_mem₂
    (smul_eq_pow_of_coefficientEmbedding_eq_pow hζ hg₂ ξ hξ)
    (smul_eq_pow_of_coefficientEmbedding_eq_pow hζ hg₂₁ ξ hξ) hℓ hb_pos hb_lt
    (h_short.trans_lt (mul_lt_l₀ D.towerExp))

/-- Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that
fix `e E`, where `E = D.E`, and put `Q = D.k * D.t`. For `O` large there are a Kummer chart of `Γ`
(a subring `W(𝔽_{ℓ^f})⟦z⟧` of `A_inf` adapted to `Γ`, of ramification `k.e` and with `f = k.f`) `k`,
an element `ζ` of `O` with `ζ ^ (ℓ ^ f - 1) = 1`, a predicate `T` and a sign `s` on `ℂ_ℓ` with the
following properties, the clauses of `LettersReadThick`. The degree `k.e * k.f` is `[G_ℓ : Γ]` and
`k.e ≤ h₂ = D.halfGap`. Write `g ζ` for `coefficientEmbedding O g ζ` and
`σ = complexEmbeddingOf e g`. The place of `σ` lies in the set `D.bPlaces` of places of weight
`D.natB` if and only if `T (g ζ)`, and the sign `cmSign σ` of `σ` for the CM type is `s (g ζ)`; this
holds for every `g` if `Q < ℓ`, and otherwise for the `g` at b-places. The chart is unramified with
`7 ≤ ℓ`, or else `ℓ ≤ Q` and `s` is constant. For `ℓ ≤ Q` no three values with `T` follow one
another at distances `≤ log_ℓ h₂³` along `z ↦ z ^ ℓ`. -/
lemma New.Selmer.eventually_exists_lettersReadThick {P : Parameters} {D : Data P} {ℓ : ℕ}
    [hp : ThePrime ℓ] [PadicIso ℓ] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) O) (T : ℂ_[ℓ] → Prop) (s : ℂ_[ℓ] → ℤˣ),
        LettersReadThick k (fun g : Gp ℓ ↦ coefficientEmbedding O g ζ)
          (fun g : Gp ℓ ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
          (fun g : Gp ℓ ↦ cmSign (complexEmbeddingOf e g)) (D.k * D.t) D.halfGap T s := by
  -- The letter of `g` is `g ζ`, with `ζ` a primitive `(ℓ^f - 1)`-th root of unity. If `ℓ` is prime
  -- to the conductor, the chart is unramified and the letter determines the embedding of `g`.
  -- Otherwise `ℓ` is small and all b-place embeddings have the same sign.
  obtain ⟨k, -, h_index : k.e * k.f = 𝒥.toGp.range.index,
      h_unram : inertiaGroup (Gp ℓ) (intQpBar ℓ) ≤ 𝒥.toGp.range → k.IsUnramified,
      F, hF_mem : F ∈ 𝒥.toGp.range, hF : IsFrob (intQpBar ℓ) (ℓ ^ k.f.val) F⟩ :=
    exists_kummerChart Γ
  have h_small (h_cond : ℓ ∣ D.cyclotomicConductor) : ℓ ≤ D.k * D.t :=
    (le_of_dvd one_le (hp.out.dvd_of_dvd_pow (h_cond.trans P.q₁_mul_d_dvd_q₂))).trans
      D.nat_le_of_hasLogBound
  -- If `ℓ` is prime to the conductor, inertia fixes `E`, so the chart is unramified.
  have h_un (h_cond : ¬ℓ ∣ D.cyclotomicConductor) : k.IsUnramified :=
    h_unram fun g hg ↦ (h_group.2 g).mpr
      (fixes_emb_of_fixes_rootsOfUnity (apply_eq_self_of_mem_inertiaGroup h_cond hg))
  filter_upwards [eventually_exists_isPrimitiveRoot (ℓ ^ k.f.val - 1)] with O ⟨ζ, hζ⟩
  have h_root : ζ ^ Nat.card (k.Letter (Γ := ⟨Γ⟩)) = 1 := by
    simp [KummerChart.Letter, Nat.card_units, card_flatFq, hζ.pow_eq_one]
  let letter (g : Gp ℓ) : ℂ_[ℓ] := coefficientEmbedding O g ζ
  have h_emb (h_cond : ¬ℓ ∣ D.cyclotomicConductor) (g g' : Gp ℓ)
      (h_letter : letter g = letter g') :
      complexEmbeddingOf e g = complexEmbeddingOf e g' :=
    complexEmbeddingOf_eq_of_coefficientEmbedding_eq h_group (h_un h_cond) hζ h_letter
  -- A letter is a b-place letter if it is the letter of a `g` at a b-place. The sign of a letter
  -- `z` is read at a chosen `g` with `reads z g`.
  let reads (z : ℂ_[ℓ]) (g : Gp ℓ) : Prop :=
    if ℓ ∣ D.cyclotomicConductor then .mk (complexEmbeddingOf e g) ∈ D.bPlaces else letter g = z
  refine ⟨k, ⟨ζ, h_root⟩, fun z ↦ ∃ g : Gp ℓ,
    .mk (complexEmbeddingOf e g) ∈ D.bPlaces ∧ letter g = z,
    fun z ↦ cmSign (complexEmbeddingOf e (Classical.epsilon (reads z))),
    ⟨h_index, ?_, fun g hg ↦ ?_, fun g hg ↦ ?_, ?_, ?_⟩⟩
  · -- The index `e f` counts the embeddings in an orbit, so it is at most the degree of `E`.
    have h_card : Nat.card (D.E →+* ℂ) ≤ D.halfGap := by
      simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using D.nat_le_of_hasLogBound
    grw [Nat.le_mul_of_pos_right k.e k.f.pos, h_index, h_group.index_eq_card_range,
      Finite.card_subtype_le, h_card]
  · -- The letters read whether `g` is a b-place: a `g` that is not a b-place has `Q < ℓ`, so its
    -- letter determines its embedding.
    refine ⟨fun h_thick ↦ ⟨g, h_thick, rfl⟩, fun ⟨g', h_thick, h_letter⟩ ↦ ?_⟩
    obtain h_thick' | hℓ := hg
    · exact h_thick'
    · rwa [← h_emb (fun h ↦ hℓ.not_ge (h_small h)) g' g h_letter]
  · -- The letters read the sign.
    by_cases h_cond : ℓ ∣ D.cyclotomicConductor
    · -- Here `ℓ` is small, so `g` is a b-place, and b-place embeddings have one sign.
      have h_thick : InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces :=
        hg.resolve_right (h_small h_cond).not_gt
      have h_reads : reads (letter g) (Classical.epsilon (reads (letter g))) :=
        Classical.epsilon_spec ⟨g, (ite_eq_left h_cond).mpr h_thick⟩
      exact cmSign_eq_of_mem_bPlaces h_thick ((ite_eq_left h_cond).mp h_reads) h_cond
    · -- Here the letter determines the embedding.
      have h_reads : reads (letter g) (Classical.epsilon (reads (letter g))) :=
        Classical.epsilon_spec ⟨g, (ite_eq_right h_cond).mpr rfl⟩
      rw [h_emb h_cond _ g ((ite_eq_right h_cond).mp h_reads)]
  · -- The chart is unramified, or all letters have one sign.
    by_cases h_cond : ℓ ∣ D.cyclotomicConductor
    · -- Here `reads z` does not depend on `z`.
      exact .inr ⟨h_small h_cond, by simp [reads, h_cond]⟩
    · -- The primes up to 7 divide the conductor.
      refine .inl ⟨h_un h_cond, le_of_not_ge fun h_le ↦ h_cond ?_⟩
      have h_dvd : ℓ ∣ P.q₀ := (hp.out.dvd_primorial_iff.mpr h_le).trans (.trans (by cbv) P.dvd_q₀)
      exact (h_dvd.mul_right _).mul_right _
  · -- No three letters of b-places are close.
    rintro hℓ z a ha b hb ⟨g₀, h_mem₀, rfl⟩ ⟨g₁, h_mem₁, hg₁⟩ ⟨g₂, h_mem₂, hg₂⟩
    exact notMem_bPlaces_of_coefficientEmbedding_eq_pow h_group hF_mem hF hℓ hζ ha hb hg₁ hg₂
      h_mem₀ h_mem₂ h_mem₁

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

/-- Every jump `u` of a main summand, that is every member of a multiset `J σ` that satisfies
`New.Selmer.IsMainSummandWeights`, has `|u| ≥ h₂ / 2` with `h₂ = D.halfGap`: either it is low, so
that `|u| ≥ Δ / 4` with `Δ = D.gap = 2 h₂`, or it lies within `D.t` of the weight `∓ w_i` of the
data, signed by the CM type (`cmSign`), and `w_i ≥ h₂ ≥ 3 D.t`. -/
lemma New.Selmer.IsMainSummandWeights.le_two_mul_natAbs {P : Parameters} {D : Data P} {r t : ℕ}
    {J : (D.E →+* ℂ) → Multiset ℤ} (hJ : IsMainSummandWeights D r t J) {σ : D.E →+* ℂ} {u : ℤ}
    (hu : u ∈ J σ) : D.halfGap ≤ 2 * u.natAbs := by
  obtain ⟨i, -, h_mem⟩ := hJ.low_or_high
  have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
  have hw : D.halfGap ≤ D.liftWeight i (InfinitePlace.mk σ) := by grind
  obtain ⟨h_low, -⟩ | h_high := h_mem σ u hu
  · grind [Data.gap]
  · have ht_pos : 0 < D.t := D.t_odd.pos
    have h_lt : D.halfGap / 2 < u.natAbs := lt_natAbs_of_abs_add_liftWeight_le (by omega) h_high
    omega

/-- Let `t = D.t = 5 D.r` and `0 < x ≤ t`. Then
`10⁵ (ρ ⌊2 λ / (k t)⌋ m + ⌊ρ m / (k x)⌋ λ) ≤ ρ · defectBound D ℓ / x`, with
`defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where `m = D.m`,
`k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the product of the
two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. The left side is the bound of
`New.Selmer.normLength_dualDefect_le_of_crystallineSizes` for a lattice of rank `ρ`, with `Q = k t`
and `μ = ⌊ρ m / (k x)⌋`. -/
lemma New.Selmer.crystalline_bound_le_defectBound {P : Parameters} (D : Data P) (ℓ ρ : ℕ) {x : ℕ}
    (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    ((10 ^ 5 * (ρ * (2 * crystallineLoss D.halfGap D.natB ℓ / (D.k * D.t) * D.m) +
      ρ * D.m / (D.k * x) * crystallineLoss D.halfGap D.natB ℓ) : ℕ) : NNReal) ≤
      ρ * (defectBound D ℓ / x) := by
  have hk_pos : 0 < D.k := D.k_pos
  set v : ℕ := crystallineLoss D.halfGap D.natB ℓ with hv
  have h_div : ((2 * v / (D.k * D.t) : ℕ) : NNReal) ≤ 2 * v / (D.k * x) := by
    grw [cast_div_le, ← hx_le]
    simp
  have h_low : ((ρ * D.m / (D.k * x) : ℕ) : NNReal) ≤ ρ * D.m / (D.k * x) :=
    cast_div_le.trans_eq (by simp)
  calc _ ≤ (10 ^ 5 * (ρ * (2 * v / (D.k * x) * D.m) + ρ * D.m / (D.k * x) * v) : NNReal) := by
         push_cast
         gcongr
         norm_num
    _ = 3 * 10 ^ 5 * ρ * D.m * v / (D.k * x) := by
      field_simp
      ring
    _ ≤ 10 ^ 6 * ρ * D.m * (D.natB * padicValNat ℓ D.M + v) / (D.k * x) := by
      grw [← le_add_self]
      gcongr
      norm_num
    _ = ρ * (defectBound D ℓ / x) := by
      rw [defectBound, ← hv]
      field_simp

/-- The data satisfy the size conditions `CrystallineSizes` with `Q = D.k * D.t`, `m = D.m`,
`h = D.halfGap`, `G = D.offWeight`, `b = D.natB`, `η = h² + 1`, `W = 4 D.t` and the shift
`δ = i D.gap + h - 2 D.t`, for `i ≤ D.m`; each condition is a comparison of logarithmic scales. -/
lemma New.Selmer.crystallineSizes_data {P : Parameters} (D : Data P) {i : ℕ} (hi : i ≤ D.m) :
    CrystallineSizes (D.k * D.t) D.m D.halfGap D.offWeight D.natB
      (i * D.gap + D.halfGap - 2 * D.t) (D.halfGap ^ 2 + 1) (4 * D.t) := by
  have h_shift : i * D.gap + D.halfGap - 2 * D.t < D.halfGap ^ 2 + 1 := by
    grw [sub_le, hi]
    exact D.nat_lt_of_hasLogBound
  exact ⟨D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound,
    D.nat_le_of_hasLogBound, D.lt_of_hasLogBound, h_shift, D.nat_le_of_hasLogBound⟩

/-- Put `h₂ = D.halfGap`, `m = D.m` and `k = D.k = D.r + 1 - m`. Let the multisets `J σ`, for the
complex embeddings `σ` of `D.E`, be the weights of a main summand. Let `L` be a potentially
crystalline lattice over the ring of integers `O` of a finite Galois extension of `ℚ_ℓ`, with an
action of `Γ → G_ℓ`, whose Hodge–Tate jumps at each embedding `γ` of `O`, with multiplicity
`jump L.ρ γ u`, are `J (σ γ)`. Let `U γ` consist of members of `J (σ γ)` and integers in `[0, t)`,
and `U' γ` of jumps of the Tate dual of `L`. Then the dual has few low jumps (`HasFewLowJumps`): the
negative members of `U γ` and `U' γ` are at most `-h₂ / 2`, and at most `⌊r m / k⌋` of its jumps at
`γ` lie in `[-h₂² - 1, h₂² + 1]`. -/
lemma New.Selmer.hasFewLowJumps_tateDual_of_isMainSummandWeights {P : Parameters} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ] {O : CoeffRing ℓ}
    {L : GalLattice O Γ} (hL : IsPotentiallyCrystalline L.ρ) {r t : ℕ}
    {J : (D.E →+* ℂ) → Multiset ℤ}
    (hJ : IsMainSummandWeights D r t J) {σ : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → D.E →+* ℂ}
    (h_jumps : ∀ (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ), jump L.ρ γ u = Multiset.count u (J (σ γ)))
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hU : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ, u ∈ J (σ γ) ∨ ∃ c < t, u = (c : ℕ))
    (hU' : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U' γ, jump L.tateDual.ρ γ u ≠ 0) :
    HasFewLowJumps L.tateDual D.halfGap (r * D.m / D.k) (D.halfGap ^ 2 + 1) U U' := by
  refine ⟨fun γ u hu_neg h_mem ↦ ?_, fun γ ↦ ?_⟩
  · obtain hu | hu := h_mem
    · -- A negative member of `U γ` is a jump of the main summand.
      have h_main : u ∈ J (σ γ) := (hU γ u hu).resolve_right fun ⟨_, _, hc⟩ ↦ by omega
      have h_size : D.halfGap ≤ 2 * u.natAbs := hJ.le_two_mul_natAbs h_main
      omega
    · have h_main : -u - 1 ∈ J (σ γ) := by simpa [jump_tateDual hL, h_jumps] using hU' γ u hu
      have h_size : D.halfGap ≤ 2 * (-u - 1).natAbs := hJ.le_two_mul_natAbs h_main
      omega
  · have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
    have h_sq : 2 ≤ D.halfGap ^ 2 := by nlinarith [D.t_odd.pos]
    suffices (∑ u ∈ Finset.Icc (-1 + -(D.halfGap : ℤ) ^ 2) ((D.halfGap : ℤ) ^ 2 + 1),
        Multiset.count (-u - 1) (J (σ γ))) * D.k ≤ r * D.m by
      simpa [jump_tateDual hL, h_jumps, le_div_iff_mul_le D.k_pos] using this
    grw [sum_count_neg_sub_one_le h_sq, hJ.card_small_le]

/-- If the lattice `L` is potentially crystalline with the single Hodge–Tate jump `c < D.t`, then
every jump of its Tate dual, which is `-c - 1`, lies in `[-h₂² - 1, 0]`, where `h₂ = D.halfGap`. -/
lemma New.Selmer.subset_Icc_of_jump_eq_single {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    {Γ : Type} [Group Γ] [OverGp Γ ℓ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    (hL : IsPotentiallyCrystalline L.ρ) {c : ℕ} (hc : c < D.t)
    (h_jumps : ∀ (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ), jump L.ρ γ u = Multiset.count u {(c : ℤ)})
    {γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {U : Finset ℤ} (hU : ∀ u ∈ U, jump L.tateDual.ρ γ u ≠ 0) :
    U ⊆ Finset.Icc (-(D.halfGap ^ 2 + 1 : ℕ) : ℤ) 0 := by
  intro u hu
  have hu_eq : -u - 1 = c := by simpa [jump_tateDual hL, h_jumps] using hU u hu
  have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
  exact mem_Icc.2 ⟨by push_cast; nlinarith, by omega⟩

/-- The defect bound at one place above `ℓ`. Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the
elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that fix `e E`, where `E = D.E`; each `g` in `G_ℓ` gives a
complex embedding `complexEmbeddingOf e g` of `E`. Let the multisets `J σ` be the weights of a main
summand (`IsMainSummandWeights`): `1 ≤ r ≤ D.r`, `t ≤ D.t = 5 D.r`, each member `u` of `J σ` has
`h₂ / 2 ≤ |u| ≤ 4 m h₂` or lies within `D.t` of `∓ w_i(σ)` for one lift weight
`w_i = D.liftWeight i` with `i ≤ m`, at most `r m / k` members have `|u| ≤ 2 h₂²`, and at most `r`
members of `J σ` and `J σ̄` together are negative. Here `O` runs over the rings of integers of
finite Galois extensions of `ℚ_ℓ`, and large means containing a given one. Let `O` be large. A
lattice lies in `InClass F K U` if its crystalline periods fixed on a neighbourhood of `1` that
belongs to the filter `F` span, its Hodge–Tate jumps at each embedding `γ` of `O` lie in `U γ`, and
each polynomial allowed by `K s` kills `s` on its periods, for `s` in inertia. Let the class be
adapted to the lattices `L c` (`IsSummandClass`): it is tame with `ℓ` a level prime of `D`, or
crystalline (`F = ⊤`, `K = ⊥`); each member of `U γ` is a jump of some `L c`; the main summand
`L none` has rank `r` and jumps `J (complexEmbeddingOf e g)` at the embedding `a ↦ g a` of `O`; and
`L (some c)` has the single jump `c`. If `L c` lies in the class, then the defect of its Tate dual,
the length of the crystalline cocycles modulo those orthogonal, under cup products, to the
crystalline cocycles of the lattices in the class, normalised so that `O / ℓ` has length `1`, is at
most `[G_ℓ : Γ] · rank (L c) · defectBound D ℓ / x`, where `x = 1` for the main summand and
`x = D.t` otherwise. Here `defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals,
where `m = D.m`, `k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is
the product of the two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`; the division by `x` is exact. -/
lemma New.Selmer.normLength_dualDefect_le_of_isSummandClass {P : Parameters} {ℓ : ℕ} {Γ : Type}
    {D : Data P} [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} {r t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (hJ : IsMainSummandWeights D r t J) (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
        {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ},
      IsSummandClass D r (fun g : Gp ℓ ↦ J (complexEmbeddingOf e g)) L F K U →
      ∀ c : Option (Fin t), InClass F K U (L c) →
        O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
          𝒥.toGp.range.index *
            ↑(finrank O (L c) * (defectBound D ℓ / (if c = none then 1 else D.t : ℕ))) := by
  -- In the tame case the bound is `normLength_dualDefect_le_defectBound_of_isTameType`; in the
  -- crystalline case it is `normLength_dualDefect_le_of_crystallineSizes`, with the sizes of the
  -- data checked by `crystallineSizes_data`.
  filter_upwards [eventually_exists_lettersReadThick (D := D) h_group] with
    O h_chart L F K U ⟨h_type, h_jump, h_main, h_char, h_rank⟩ c h_in
  subst h_rank
  set x : ℕ := if c = none then 1 else D.t
  obtain ⟨i, hi, h_mem⟩ := hJ.low_or_high
  obtain ⟨hx_le, hx_pos⟩ : x ≤ D.t ∧ 0 < x := by have := D.t_odd.pos; lia
  -- Every coefficient embedding is given by an element of `G_ℓ`.
  choose lift h_lift using
    (coefficientEmbedding_surjective : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∃ g : Gp ℓ,
      coefficientEmbedding O g = γ)
  let σ (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : D.E →+* ℂ := complexEmbeddingOf e (lift γ)
  have h_count (b : Option (Fin t)) (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) :
      jump (L b).ρ γ u = Multiset.count u (b.elim (J (σ γ)) fun c : Fin t ↦ {↑c}) := by
    cases b with
    | none => simpa only [h_lift, Option.elim_none] using h_main (lift γ) u
    | some c => simpa only [h_lift, Option.elim_some] using h_char c (lift γ) u
  -- A jump of the class is a jump of the main summand or of one of the characters.
  have hU : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ, u ∈ J (σ γ) ∨ ∃ c < t, u = (c : ℕ) := by
    simpa [h_count, Option.exists, Fin.exists_iff] using h_jump
  -- The jumps of the class and of its dual lie in opposite windows.
  have h_win (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) :
      FitsWindows (D.halfGap ^ 2 + 1) (-cmSign (σ γ)) (farWindowStart D i (σ γ)) (4 * D.t)
          (U γ) ∧
        FitsWindows (D.halfGap ^ 2 + 1) (cmSign (σ γ)) (farWindowStart D i (σ γ)) (4 * D.t)
          ((U γ).image fun u : ℤ ↦ -u - 1) :=
    fitsWindows_and_image_neg_sub_one hJ.t_le (h_mem (σ γ)) (hU γ)
  have h_dual : InClass F (fun s : Γ ↦ K s⁻¹)
      (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ (U γ).image fun u : ℤ ↦ -u - 1) (L c).tateDual := h_in.dual
  obtain ⟨n, rfl, h_tame⟩ | ⟨rfl, rfl⟩ := h_type
  · -- Tame case, `ℓ = D.levelPrime n`. As `ℓ ≡ 1` modulo the conductor, all `g` read the same
    -- embedding.
    have h_emb (g : Gp (D.levelPrime n)) : complexEmbeddingOf e g = complexEmbeddingOf e 1 :=
      h_group.complexEmbeddingOf_eq_iff.2
        (mem_range_of_modEq_one h_group (D.levelPrime_modEq_one n) _)
    simp only [σ, h_emb] at h_win
    simpa only [finrank_linearMap_self] using
      normLength_dualDefect_le_defectBound_of_isTameType h_group h_dual h_tame hi
        (fun γ ↦ (h_win γ).1) (fun γ ↦ (h_win γ).2) hx_pos hx_le
  -- Crystalline case: `normLength_dualDefect_le_of_crystallineSizes` with `Q = k t`, `h = h₂`,
  -- `G = offWeight`, `b = natB` and at most `μ = rank · m / (k x)` low jumps.
  obtain ⟨k, ζ, T, s, h_reads⟩ := h_chart
  -- The class of the dual is kept with its true jumps only.
  let U' (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : Finset ℤ :=
    ((U γ).image fun u : ℤ ↦ -u - 1).filter (jump (L c).tateDual.ρ γ · ≠ 0)
  have hU' (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : ∀ u ∈ U' γ, jump (L c).tateDual.ρ γ u ≠ 0 :=
    fun _ hu ↦ (mem_filter.1 hu).2
  have h_dual' : InClass ⊤ ⊥ U' (L c).tateDual := h_dual.imp_right (by simp +contextual [U'])
  have h_reads' : LettersReadThick k (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ γ ζ)
      (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ InfinitePlace.mk (σ γ) ∈ D.bPlaces)
      (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ cmSign (σ γ)) (D.k * D.t) D.halfGap T s :=
    { h_reads with
      thick_iff := fun γ hγ ↦ by simpa only [h_lift] using h_reads.thick_iff (lift γ) hγ
      sign_eq := fun γ hγ ↦ by simpa only [h_lift] using h_reads.sign_eq (lift γ) hγ }
  refine normLength_dualDefect_le_of_crystallineSizes (Γ := ⟨Γ⟩) (D.k * D.t) D.m D.halfGap
    (finrank O (L c) * D.m / (D.k * x)) (crystallineSizes_data D hi) (fun γ ↦ (h_win γ).1)
    (fun γ u hu ↦ (h_win γ).2 u (filter_subset _ _ hu)) h_dual' ?_ ?_ h_group.1 k ζ h_reads'
  · cases c with
    | none =>
      -- The main summand: the negative jumps are at most `-h₂ / 2`, and few jumps are low.
      refine .inl ?_
      simpa [x] using hasFewLowJumps_tateDual_of_isMainSummandWeights h_in.isPotentiallyCrystalline
        hJ (h_count none) hU hU'
    | some c =>
      -- A character: the only jump is `-c - 1`, which is low and negative.
      exact .inr fun γ ↦ subset_Icc_of_jump_eq_single h_in.isPotentiallyCrystalline
        (c.2.trans_le hJ.t_le) (h_count (some c)) (hU' γ)
  · simpa only [finrank_linearMap_self] using
      crystalline_bound_le_defectBound D ℓ (finrank O (L c)) hx_pos hx_le

/-- The bound of `New.Selmer.normLength_dualDefect_le_of_isSummandClass`, with the clauses of
`New.Selmer.IsSummandClass` as separate hypotheses. Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto
the elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that fix `e E`, where `E = D.E`. Let the multisets `J σ`,
for the complex embeddings `σ` of `E`, be the weights of a main summand (`IsMainSummandWeights`):
`1 ≤ r ≤ D.r`, `t ≤ D.t = 5 D.r`, each member `u` of `J σ` has `h₂ / 2 ≤ |u| ≤ 4 m h₂` or lies
within `D.t` of `∓ w_i(σ)` for one lift weight `w_i = D.liftWeight i` with `i ≤ m`, at most
`r m / k` members have `|u| ≤ 2 h₂²`, and at most `r` members of `J σ` and `J σ̄` together are
negative. Let the coefficient ring `O` be large. The class `InClass F K U` of lattices (given by
admissibility along `F`, polynomial conditions `K s` on inertia and allowed Hodge–Tate jumps `U γ`)
is crystalline without condition on inertia, or tame: `ℓ` is one of the two level primes
`D.levelPrime n`, and for each `s` in inertia (`IsWeilPair (𝒥.toGp s) 0`) the condition `K s` on
polynomials holds for `X ^ e' - 1`, with `e'` the least common multiple of the `ℓ ^ a - 1` for
`1 ≤ a ≤ D.r`, and for a monic polynomial over `ℤ_ℓ` of degree at most `(D.r + D.t) D.r`
(`IsTameType`). Each member of `U γ` is a jump of a summand `L i`. At the embedding
`coefficientEmbedding O g : a ↦ g a` of `O`, the main summand `L none`, of rank `r`, has the jumps
`J σ` for the complex embedding `σ = complexEmbeddingOf e g` given by `g`, and `L (some c)` has the
single jump `c`. If `L c` lies in the class, the defect of its Tate dual, the length of the
crystalline cocycles modulo those orthogonal, under cup products, to the crystalline cocycles of the
lattices in the class, normalised so that `O / ℓ` has length `1`, is at most
`[G_ℓ : Γ] · rank (L c) · defectBound D ℓ / x`, where `x = 1` for the main summand and `x = D.t`
otherwise. Here `defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where
`m = D.m`, `k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the
product of the two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. -/
lemma New.Selmer.summand_defect_le_at_place_oai {P : Parameters} {ℓ : ℕ} {Γ : Type} {D : Data P}
    [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} {r t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (h_weights : IsMainSummandWeights D r t J) (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
        {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
        (_h_tame_or_crystalline : (∃ n : Fin 2, ℓ = D.levelPrime n ∧
            ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 → IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)) ∨
          (F = ⊤ ∧ K = ⊥))
        (_h_class_jump : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ,
          ∃ i : Option (Fin t), jump (L i).ρ γ u ≠ 0)
        (_h_jumps : ∀ (i : Option (Fin t)) (g : Gp ℓ), HasJumps (L i).ρ (coefficientEmbedding O g)
          (i.elim (J (complexEmbeddingOf e g)) fun c : Fin t ↦ {↑c}))
        (_h_rank : finrank O (L none) = r) (c : Option (Fin t)) (_h_mem : InClass F K U (L c)),
        O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
          𝒥.toGp.range.index *
            ↑(finrank O (L c) * (defectBound D ℓ / (if c = none then 1 else D.t : ℕ))) := by
  filter_upwards [normLength_dualDefect_le_of_isSummandClass h_weights h_group] with
    O h_bound L F K U h_type h_jump h_jumps h_rank
  exact h_bound ⟨h_type, h_jump, h_jumps none, fun c ↦ h_jumps (some c), h_rank⟩

end OnePlaceDefect
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.summand_defect_le_at_place_oai := @GRHReadable.New.Selmer.summand_defect_le_at_place_oai
