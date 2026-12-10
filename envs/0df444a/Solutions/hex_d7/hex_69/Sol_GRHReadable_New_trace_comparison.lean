-- Prove2me | solution 1 for GRHReadable.New.trace_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:52:09.441602+00:00
-- url     : https://prove2.me/submissions/44b11fed-cbbe-484c-be23-3ead9f3f5ad3

import Mathlib
import Definitions.hex_1b.hex_4f.Def_GRHReadableT162
import Definitions.hex_df.hex_80.Def_GRHReadableT167

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.DefiniteClassSums
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsLevelPrincipalLevelOfFactNeRingOfIntegersOfNat _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.HasFiniteType end GRHReadable.New.HasFiniteType
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mahler's criterion for hermitian spaces and class sums for definite spaces

For a hermitian space `V : New.Space E n s`, the rational unitary group embeds in the adelic unitary
group `New.G E s` with image `V.Γ`, and in its finite part with image `V.Γf`. Mahler's criterion
follows from short bases, whose Gram matrices take finitely many values. It gives compactness modulo
the rational points when all signs agree. For the signs `1`, it also gives finiteness of classes.
For such a space, the integral over `Γ \ G` of a suitable invariant function is then a class
sum. Here `K₀` is `New.stdLevel`, and `New.classSum` sums over the double cosets `Γf \ G_f / K` with
weights `1 / #(Γf ∩ g K g⁻¹)`.

## Main definitions and results

* `New.Space.mahler_criterion`: Mahler's criterion; the `g` of bounded height lie in `V.Γ * C` for
  one compact set `C`.
* `New.Space.isCocompact_of_definite`: if all signs agree, the adelic group is compact modulo
  `V.Γ`. `New.Space.isCocompact_Gamma` is the case of the signs `1`.
* `New.Space.isCocompact_finitePart`: for the signs `1`, the finite part of the group is
  compact modulo `V.Γf`.
* `New.Space.hasFiniteType_of_isLevel`: for the signs `1`, finitely many classes with finite
  stabilisers.
* `New.Space.integral_quotMeasure_eq_classSum`: take a space with signs `1` and a continuous, left
  `Γ`-invariant function on `G`. Suppose that its average over the infinite places is fixed under
  right translation by an open `K ≤ K₀`. Then its integral over `Γ \ G` is `[K₀ : K]⁻¹` times the
  class sum of this average. `New.Space.classIntegral_eq_integral` is the case of functions of the
  finite part.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s), with s the signs, at the infinite places and 1 at the finite places.
* `New.Space.move`: the space `V.move g` is the space with the same J and the point x g; its lattice
  `baseLattice` is the lattice at `g`, and the norm of `archCoords u` is the length of u at `g`.
* `New.Space.height`: the height ht(g) = 1/λ, with λ the first minimum cut off at 1
  (`New.Space.firstMinimum`) of the moved space `V.move g`.
* `New.IsLevel`: an open subgroup of `K₀`, with index `New.stdLevelIndex` in `K₀`.

## Relation to the literature

Known; see `Lib.Adelic.Reduction.FiniteVolume` and `Lib.Adelic.QuotientMeasure.Basic` for sources.
-/

/-!
## Mahler compactness, and finiteness of classes in the definite case

`V` is a matrix `J` over `E` with an adelic point `x`. `New.G E s` is the unitary group of the
standard form. `V.ratEmbed γ = x⁻¹ γ x` embeds `U(J)(E)` in it with image `V.Γ` (finite parts:
`V.Γf`), and `V.toRatCoords g = x g x⁻¹`.
-/

/-!
## Unimodularity and the integral over [G] as a class sum

The Haar measures of `New.Gf` (finite points) and `New.G` (all adelic points) are right invariant.
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.DoubleCoset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.HasFiniteType

section FinitePart

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]

lemma measureReal_pos_of_isLevel (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    0 < volume.real (K : Set (Gf E n)) :=
  ENNReal.toReal_pos (hK.isOpen.measure_ne_zero _ ⟨1, K.one_mem⟩) hK.isCompact.measure_ne_top

end FinitePart

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.ParahoricStructure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Parahoric and pro-p Iwahori subgroups of GL_n over a local field and U_t operators

This file develops the structure theory of `GL_n(F)` that is needed to describe representations by
their vectors of Iwahori level. Here `F` is a field with a discrete valuation and compact ring of
integers. The valuation `v` is multiplicative with values in `ℤᵐ⁰`, and `v x ≤ 1` means that `x` is
integral. The file defines the parahoric and pro-`p` Iwahori subgroups. For a complex representation
`ρ` of a group `G`, it also constructs the subrepresentation generated by a vector and the
subrepresentation of smooth vectors.

## Main definitions and results

* `New.blockParahoric`, `New.proIwahori`: parahoric subgroups and the pro-`p` Iwahori subgroup I₁.
  They are compact and open.
* `New.exists_iwasawa_bruhat`: the Iwasawa–Bruhat decomposition and the Iwahori factorisation.
* `New.iwahoriHeckeHom`: the operators `U_t` = (mean over I₁) ∘ `ρ(t)` on the I₁-fixed vectors are
  multiplicative in the dominant diagonal `t` (`New.dominantTorus`).
* `New.IsIwahoriEigen`, `New.IsExponent`: eigenvectors and eigenforms of the `U_t`. `New.torusChar`
  builds characters of the torus from characters of `Fˣ`.

Notions from other files:
* `New.IsSmoothRep`: The representation ρ is smooth: every vector is fixed by all g in some
  neighbourhood of 1.
* `New.intGL`: For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.
* `New.parabolic`: The subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.diagGL`: The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R)
  with these entries.
* `New.unitriangular lev R`: the matrices in GL_n(R) that agree with the identity matrix at every
  entry `(i, j)` with `lev j ≤ lev i`; for `lev = id` these are the upper unitriangular matrices.

## Relation to the literature

Known result: Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
factorisation. Only existence is proved here. By row operations, every element is a unitriangular
matrix times a monomial matrix times an element of the pro-p Iwahori group, and that group factors
into upper and lower parts. The statement does not use double cosets, and uniqueness is not proved.
Source: Iwahori–Matsumoto, Publ. IHES 25 (1965); Casselman, Introduction to admissible
representations of p-adic groups: GL_n (notes), §13.

The last section proves conjugacy in I₁ t I₁, twisted by an isometric automorphism of the field
(`New.exists_inv_mul_mul_map_eq_diagGL_mul`). Source: Görtz–Haines–Kottwitz–Reuman, Compositio 146
(2010), Thm 1.1.5 (conjugacy in I t I).

See also `Lib.LocalGL.Iwahori.HeckeDegrees`.
-/

noncomputable section

/-!
## Iwahori level structure of GL_n and the operators U_t

`New.compactMean` is the mean over a compact subgroup, and `New.levelSpace ρ K` is the space of
vectors fixed by `K`.
-/

section IwahoriDefs

open _root_.GRHReadable.Finset _root_.Finset _root_.Units _root_.Equiv _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.IsLocalRing _root_.PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-! ### Permutation matrices and residues -/

lemma permGL_mem_intGL : permGL σ ∈ intGL n O := ⟨permGL σ, by aesop⟩

/-! ### Parahoric and pro-`p` Iwahori subgroups -/

/-! ### Eigenforms, eigenvectors and characters of the torus -/

/-! ### Membership in the pro-`p` Iwahori subgroup -/

end New

end IwahoriDefs

/-! ## Cyclic subrepresentations and smooth vectors -/

/-!
## Twisted conjugacy in the double cosets of the pro-p Iwahori subgroup

Twisted conjugacy in the double coset `K t K` (`New.iwahoriDoubleCoset`) of the pro-`p` Iwahori
subgroup `K = New.proIwahori` of `GL_N(F)`. Here `t` is diagonal and the valuations `v` of its
entries increase strictly.

* `New.exists_inv_mul_mul_map_eq_diagGL_mul`: every `g ∈ K t K` can be moved by `g ↦ k⁻¹ g σ(k)`,
  `k ∈ K`, to `t d` with `d` diagonal in `K`. Here `σ` is a continuous endomorphism of `F` that
  keeps `v` and is surjective on `GL_N(F)`; it may be the identity.
* `New.eventually_pow_mul_mem_dominantTorus`: for all large `k`, `t ^ k * s` is dominant
  (`New.dominantTorus`).
* `New.diagGL_mem_proIwahori`: a diagonal matrix lies in `K` if and only if each entry is congruent
  to `1` modulo the maximal ideal.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.IsotropicStabiliser
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The stabiliser of an isotropic subspace

Let `J` be a nondegenerate hermitian form and `A` an isotropic subspace, spanned by the columns of
a matrix `X`. An isometry that keeps `A ≠ 0` has a reducible characteristic polynomial. If an
isometry keeps `A`, its characteristic polynomial does not change under left multiplication by the
unipotent radical of the stabiliser of `A`.

Notions from other files:
* `U J` is the unitary group of `J`: the invertible matrices `g` with `gᴴ * J * g = J`.
* `dilationGroup X` consists of the pairs `(g, c)` of an isometry and a unit such that
  `g * X = c • X` and `g` is the identity on `A^⊥` modulo its radical. Its members with `c = 1`
  form the unipotent radical.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial

namespace New

variable {E n : Type} [Field E] [Fintype n] [DecidableEq n]

/-- An invertible matrix `γ` with `γ * X = X * r`, where `X ≠ 0` and `r` is singular, has a
reducible characteristic polynomial. -/
lemma not_irreducible_charpoly_of_mul_eq_mul {γ X r : Matrix n n E} (hγ : γ.det ≠ 0) (hX : X ≠ 0)
    (h_keeps : γ * X = X * r) (hr : r.det = 0) : ¬Irreducible γ.charpoly := by
  intro h_irred
  -- The polynomial of `r`, taken at `γ`, kills `X`. So it has a common factor with the
  -- polynomial of `γ`, hence equals it, and then `γ` is singular.
  have h_kills : aeval γ r.charpoly * X = 0 := by
    rw [← aeval_semiconj h_keeps.symm, aeval_self_charpoly, mul_zero]
  have h_dvd : γ.charpoly ∣ r.charpoly := by
    by_contra h_not_dvd
    have h_unit : IsUnit (aeval γ r.charpoly) :=
      isUnit_aeval_iff_isCoprime.2 (h_irred.coprime_iff_not_dvd.2 h_not_dvd)
    exact hX (h_unit.mul_right_eq_zero.1 h_kills)
  have h_eq : r.charpoly = γ.charpoly :=
    eq_of_monic_of_dvd_of_natDegree_le γ.charpoly_monic r.charpoly_monic h_dvd (by simp)
  exact hγ (by rw [det_eq_sign_charpoly_coeff, ← h_eq, ← det_eq_sign_charpoly_coeff, hr])

variable [StarRing E]

variable {J X Y : Matrix n n E}

namespace IsIsotropicFrame

/-- In an isotropic frame `(J, X, Y)`, the matrix `X ≠ 0` is singular, since its columns span an
isotropic subspace for the nondegenerate form `J`. -/
lemma det_eq_zero (h : IsIsotropicFrame J X Y) (hX : X ≠ 0) : X.det = 0 := by
  by_contra h_ne
  have h_unit : IsUnit Xᴴ := ((isUnit_iff_isUnit_det X).2 (Ne.isUnit h_ne)).star
  have h_zero : J * X = 0 := h_unit.mul_right_eq_zero.1 h.isotropic
  exact hX (h.isUnit.mul_right_eq_zero.1 h_zero)

/-- In an isotropic frame `(J, X, Y)` with `X ≠ 0`, an isometry that keeps the isotropic subspace
spanned by the columns of `X` has a reducible characteristic polynomial. -/
lemma not_irreducible_charpoly (h : IsIsotropicFrame J X Y) (hX : X ≠ 0) {γ : U J}
    (hγ : γ ∈ spanStabilizer J X) : ¬Irreducible (γ : Matrix n n E).charpoly := by
  obtain ⟨c, hc⟩ := h.exists_mul_mul_eq_of_orthogonal_right
  have h_keeps : γ * X = X * (c * (γ * X)) := (hc _ (h.mem_spanStabilizer_iff.1 hγ)).symm
  have h_singular : (c * (γ * X)).det = 0 := by simp [h.det_eq_zero hX]
  exact not_irreducible_charpoly_of_mul_eq_mul (GeneralLinearGroup.det_ne_zero (γ : GL n E))
    hX h_keeps h_singular

end IsIsotropicFrame

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.TestFunction
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Test functions and the two local conditions of the comparison of traces

Test functions on a topological group, their translates, and the function `a ⋆ 1_K` of an element
`a` of the group algebra. On the finite adelic group the comparison of traces asks for two
conditions: the test function is cuspidal at a split place (`IsCuspidalAt`), and at a second place
the components of the elements of its support are integral with a simple eigenvalue zero modulo the
place. `HasSimpleZero` is this last property of one matrix over the completion at the place.

Notions from other files:
* `Gf E n`: the group of finite adelic points of the unitary group of the `n × n` identity matrix;
* `LocField w`, `LocInt w`, `ResField w`, `localIntGL n w`: the completion at a finite place `w`,
  its ring of integers, its residue field, and `GL_n` of that ring inside `GL_n` of the completion;
* `ofSplitPlace hw`: at a split place `w`, the map from `GL_n` of the completion at `w` to `Gf E n`;
* `radicalHom`: for an idempotent `ε`, the homomorphism `Y ↦ 1 + ε Y (1 - ε)` onto the unipotent
  radical of the parabolic subgroup that keeps the image of `ε`.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

open _root_.NumberField _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.Multiplicative

namespace New

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

open scoped _root_.Classical in
/-- For a compact open subgroup `K`, a group element `b` and a scalar `c`, the test function
`(c b) ⋆ 1_K` given by `convIndicator` is `c` on the coset `b K` and zero elsewhere. -/
lemma convIndicator_single {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) (b : G) (c : ℂ) (x : G) :
    (convIndicator hK_open hK_compact (.single b c) : G → ℂ) x =
      if b⁻¹ * x ∈ K then c else 0 := by
  simp [convIndicator, TestFunction.indicator, Set.indicator_apply]

end Group

section Radical

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] (T : Finset n)

/-- A ring homomorphism `f`, applied entrywise, takes the element `1 + ε Z (1 - ε)` of the unipotent
radical (`radicalHom`), with `ε` the diagonal projector on the coordinates in `T`, to the element
attached in the same way to `T` and `f(Z)`. -/
lemma map_radicalHom_coordProjector {k' : Type} [CommRing k'] (f : k →+* k') (Z : Matrix n n k) :
    GeneralLinearGroup.map f (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z)) =
      radicalHom (isIdempotentElem_coordProjector T) (ofAdd (Z.map f)) := by
  ext1
  simp [radicalHom, coordProjector, Matrix.map_add, Matrix.map_sub, apply_ite f]

end Radical

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E}

omit [IsCMField E] in
/-- Let `T` be a set of coordinates. Every element `1 + ε Z (1 - ε)` (`radicalHom`, with `ε` the
projector on `T`) over the residue field at `w` is the reduction (`reduceGL`) of an element
`1 + ε Y (1 - ε)` over `E_w` that lies in `localIntGL n w`, the group `GL_n(O_w)`. -/
lemma exists_radicalHom_reduceGL_eq (T : Finset n) (Z : Matrix n n (ResField w)) :
    ∃ (Y : Matrix n n (LocField w)) (hY :
      radicalHom (isIdempotentElem_coordProjector T) (ofAdd Y) ∈ localIntGL n w),
      reduceGL ⟨radicalHom (isIdempotentElem_coordProjector T) (ofAdd Y), hY⟩ =
        radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) := by
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix n n (LocInt w), Y.map (residue (LocInt w)) = Z :=
    residue_surjective.comp_left.comp_left Z
  refine ⟨Y.map (LocInt w).subtype, ?_⟩
  rw [← map_radicalHom_coordProjector T (LocInt w).subtype Y]
  refine ⟨⟨radicalHom (isIdempotentElem_coordProjector T) (ofAdd Y), rfl⟩, ?_⟩
  -- the reduction of the image of an integral matrix is computed entrywise
  change GeneralLinearGroup.map (residue (LocInt w))
    (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Y)) = _
  exact map_radicalHom_coordProjector T (residue (LocInt w)) Y

/-- Let the test function `φ` on the finite adelic group `Gf E n` be cuspidal at the split place
`w` and let `T` be a set of coordinates, neither empty nor everything. Then there is a finite
nonempty family `κ` of matrices over `E_w`, written multiplicatively, with the following property:
for every `k` in `GL_n(O_w)`, the right translates of `φ` by the images in `Gf E n` of the products
`(1 + ε (κ i) (1 - ε)) * k` sum to zero over `i`. Here `1 + ε (κ i) (1 - ε)` is `radicalHom` of
`κ i` for the projector `ε` on `T`, and the images are taken under the embedding `ofSplitPlace` at
`w`. -/
lemma IsCuspidalAt.exists_sum_translate_eq_zero {hw : w.IsSplit} {φ : TestFunction (Gf E n)}
    (hφ : IsCuspidalAt hw φ) {T : Finset n} (hT_empty : T ≠ ∅) (hT_univ : T ≠ univ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (κ : ι → Multiplicative (Matrix n n (LocField w))), ∀ k ∈ localIntGL n w,
      ∑ i : ι, TestFunction.translate
        (1, ofSplitPlace hw (radicalHom (isIdempotentElem_coordProjector T) (κ i) * k)) φ = 0 := by
  -- Take for `κ` one lift of each matrix over the residue field.
  choose Y hY_mem hY using exists_radicalHom_reduceGL_eq (w := w) T
  let _ : Fintype (Matrix n n (ResField w)) := .ofFinite _
  refine ⟨Matrix n n (ResField w), inferInstance, inferInstance, ofAdd ∘ Y,
    fun (k : GL n (LocField w)) (hk : k ∈ localIntGL n w) ↦ ?_⟩
  ext g
  let lift (Z : Matrix n n (ResField w)) : localIntGL n w :=
    ⟨radicalHom (isIdempotentElem_coordProjector T) (ofAdd (Y Z)), hY_mem Z⟩ * ⟨k, hk⟩
  have h_lift (Z : Matrix n n (ResField w)) :
      reduceGL (lift Z) = radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) * reduceGL
        ⟨k, hk⟩ := by
    rw [← hY Z]
    exact reduceGL.map_mul _ _
  have h_sum : ∑ᶠ Z : Matrix n n (ResField w), φ.1 (g * ofSplitPlace hw (lift Z)) = 0 :=
    hφ T hT_empty hT_univ _ lift h_lift g
  simpa [lift, finsum_eq_sum_of_fintype] using h_sum

/-- If a monic polynomial over an integrally closed domain is a `j`-th power over the fraction
field, with `j ≠ 0`, then it is the `j`-th power of a polynomial over the domain. -/
lemma exists_eq_pow_of_monic_of_map_eq_pow {R K : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {p : R[X]}
    (hp : p.Monic) {Q : K[X]} {j : ℕ} (hj : j ≠ 0) (h_map : p.map (algebraMap R K) = Q ^ j) :
    ∃ P : R[X], p = P ^ j := by
  -- Up to its leading coefficient `Q` is integral, as it divides a monic integral polynomial.
  obtain ⟨P, hP⟩ : ∃ P : R[X], P.map (algebraMap R K) * C Q.leadingCoeff = Q :=
    IsIntegrallyClosed.eq_map_mul_C_of_dvd K hp (by simp [h_map, dvd_pow_self Q hj])
  have h_lead : Q.leadingCoeff ^ j = 1 := by
    rw [← leadingCoeff_pow, ← h_map, (hp.map _).leadingCoeff]
  refine ⟨P, Polynomial.map_injective _ (IsFractionRing.injective R K) ?_⟩
  rw [h_map, ← hP, mul_pow, ← C_pow, h_lead, C_1, mul_one, Polynomial.map_pow]

omit [IsCMField E] in
/-- If the matrix `g` has entries in `O_w` and `0` is a simple root of its characteristic polynomial
modulo `w` (`HasSimpleZero g`), then the characteristic polynomial of `g` over `E_w` itself is no
`j`-th power for `j > 1`. -/
lemma HasSimpleZero.charpoly_ne_pow {g : GL n (LocField w)} (hg : HasSimpleZero g)
    (Q : (LocField w)[X]) {j : ℕ} (hj : 1 < j) : g.1.charpoly ≠ Q ^ j := by
  classical
  intro h_pow
  obtain ⟨h_int, h_simple⟩ : (∀ a b : n, Valued.v (g a b) ≤ 1) ∧
      (g.1.map residueOrZero).charpoly.rootMultiplicity 0 = 1 := hg
  let M : Matrix n n (LocInt w) := of fun a b : n ↦ ⟨g a b, h_int a b⟩
  have h_red : g.1.map residueOrZero = M.map (residue (LocInt w)) :=
    Matrix.ext fun a b : n ↦ residueOrZero_coe (M a b)
  have h_map : M.charpoly.map (algebraMap (LocInt w) (LocField w)) = Q ^ j := by
    rw [← charpoly_map, show M.map (algebraMap (LocInt w) (LocField w)) = g.1 from rfl, h_pow]
  obtain ⟨P, h_pow_int⟩ : ∃ P : (LocInt w)[X], M.charpoly = P ^ j :=
    exists_eq_pow_of_monic_of_map_eq_pow M.charpoly_monic (by omega) h_map
  -- Modulo `w` every root of `P ^ j` has multiplicity divisible by `j`.
  have h_count : j * (P.map (residue (LocInt w))).roots.count 0 = 1 := by
    rw [← Multiset.count_nsmul, ← roots_pow, ← Polynomial.map_pow, ← h_pow_int, count_roots,
      ← charpoly_map, ← h_red, h_simple]
  exact hj.ne' (Nat.eq_one_of_mul_eq_one_right h_count)

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.Convergence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Convergence of the geometric side

Let `k` be a function on the real points that decays against a high power of the norm, and let `φ`
be a test function on the finite points. The sums of `(k ⊗ φ)(x⁻¹ γ x)` over rational points `γ`
converge absolutely, with a bound by a power of the height of `x`. High in a cusp, short lattice
vectors span an isotropic subspace `A`, and the bound improves: for the `γ` that move `A`, the
points `x⁻¹ γ x` are large at infinity, and, if `k` is a cusp kernel, the terms of the `γ` that keep
`A` cancel along the unipotent radical. So the sum over the `γ` whose characteristic polynomial lies
in a given set is bounded uniformly in `x` and in the set, and the sum over the `γ` with irreducible
polynomial is bounded absolutely. These are known arguments for convergence in a simple trace
formula (cf. Flicker and Kazhdan).

Notions from other files:
* `New.Space E n s`: a hermitian form `J` over `E` with an adelic point. `G E s` is the unitary
  group `GInf E s × Gf E n`, and `V.ratEmbed` embeds the rational unitary group `U V.J` in it.
* `New.Space.height`: `V.height x` is the inverse of the first minimum, cut off at `1`, of the space
  `V.move x` whose point is moved by `x`.
* `New.IsCuspKernel B k`: `k` is a minimal idempotent kernel on the real points with decay of order
  `B`, an integrable moment and a compactly supported function that reproduces it.

## Main definitions and results

* `New.Space.exists_tsum_enorm_kernelTerm_le_height`: the bound by a power of the height.
* `New.Space.exists_norm_tsum_polyTerm_le`: the uniform bound for a set of polynomials.
* `New.Space.exists_tsum_enorm_irreducibleTerm_le`: the absolute bound for irreducible polynomials.
-/

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Matrix.Norms.L2Operator

noncomputable section

namespace New

namespace Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} (V : Space E n s)

/-- If `k` has decay of order at least `13 (card n)³`, then the sum of the moduli of the values of
`k ⊗ φ` at `x⁻¹ γ x`, over the rational points `γ` with irreducible characteristic polynomial, is
bounded in `x`. -/
theorem exists_tsum_enorm_irreducibleTerm_le {B : ℕ} {k : GInf E s → ℂ}
    (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C) :
    ∃ C : ℝ, ∀ x : G E s, ∑' γ : U V.J, ‖V.irreducibleTerm k φ γ x‖ₑ ≤ ENNReal.ofReal C := by
  -- Either the height of `x` is bounded, or `x` is high in a cusp with an isotropic subspace,
  -- which no rational point with irreducible polynomial keeps.
  set d : ℕ := 4 * Core.numInfPlaces E * card n ^ 2
  obtain ⟨κ, -, h_cusp⟩ := exists_cuspFrame_of_height (s := s) (⊤ : OpenSubgroup (Gf E n))
  obtain ⟨C₀, hC₀, h_low⟩ := V.exists_tsum_enorm_kernelTerm_le_height
    (eight_mul_sq_lt_of_thirteen_mul_cube_le card_pos hB) φ hk
  obtain ⟨C₁, -, h_moves⟩ := V.exists_tsum_enorm_kernelTerm_le_of_notMem hB φ hk
  refine ⟨max (C₀ * κ ^ d) (C₁ * κ ^ d), fun x ↦ ?_⟩
  have h_height : 0 < V.height x := V.height_pos x
  -- The equation `δ ^ card n * V.height x = κ` eliminates `κ`.
  obtain ⟨δ, hδ, rfl, h_frame⟩ := h_cusp V x
  simp only [irreducibleTerm, polyTerm_eq_kernelTerm_indicator]
  obtain h_one | h_one := le_total 1 δ
  · -- The height is bounded, so the bound by a power of the height suffices.
    refine (h_low _ x x).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_left ?_))
    gcongr
    exact V.height_le_pow_mul_height h_one x
  -- High in a cusp, a point with irreducible polynomial moves the isotropic subspace.
  obtain ⟨A, -⟩ := h_frame h_one
  exact (h_moves x δ hδ.le A _ fun γ hγ h_keeps ↦
    A.isIsotropicFrame.not_irreducible_charpoly A.ne_zero h_keeps hγ).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end Space

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.FibreIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.TestFunction end GRHReadable.New.TestFunction
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integration over the fibres of a conjugation map

A group `Γ` acts on a group `G` by conjugation through `j : Γ → G`. Let `X` be a slice of a closed
set `C ⊆ G` (`IsSlice`): the map `(g, y) ↦ g y g⁻¹` from `Γ × X` onto `C` is open in the sense of
`IsSlice.eventually_exists_conj_mem`, and its fibres are the orbits of a closed subgroup `H` of `Γ`.
The file proves two steps of the descent of invariant distributions from `C` to `X`.

* Step 1, images. Integration over the fibres takes a test function `Ψ` on `Γ × G` to a test
  function on `C`. A test function on `G` that extends it is an image of `Ψ` (`IsImage`), and one
  exists (`IsSlice.exists_isImage`).
* Step 2, Haar measure. An invariant distribution on `C` kills the image of `Ψ` as soon as the
  integrals of `Ψ (·, y)` over `Γ` vanish for all `y ∈ X`
  (`IsInvariantDistribution.eq_zero_of_isImage`).

Functions on `Γ × X` and on `C` are handled as restrictions of test functions on `Γ × G` and on `G`.

Notions from other files:
* `TestFunction G`: the locally constant functions of compact support from `G` to `ℂ`.
* `TestFunction.translate (a, b) f`: the test function `x ↦ f (a⁻¹ * x * b)`.
* `compactMean ρ L x`: the mean of the orbit of the vector `x` under a compact subgroup `L`.

## Relation to the literature

Known result: descent of invariant distributions to a slice, after Harish-Chandra.
-/

open _root_.GRHReadable.Set _root_.Set _root_.Topology _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Pointwise

namespace New
/-! ### Conjugation of test functions -/

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

/-- The conjugate of the test function `f` by `g ∈ Γ` through `j : Γ → G` takes the value
`f ((j g)⁻¹ * x * j g)` at `x`. -/
lemma TestFunction.conjugate_apply (j : Γ →ₜ* G) (g : Γ) (f : TestFunction G) (x : G) :
    (conjugate j g f).1 x = f.1 ((j g)⁻¹ * x * j g) := rfl

/-! ### Test functions on products and on closed subsets -/

section Space

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

lemma TestFunction.eval_apply (x : Y) (f : TestFunction Y) : eval x f = f.1 x := rfl

/-- A test function is integrable for every measure that is finite on compact sets. -/
lemma TestFunction.integrable [MeasurableSpace Y] [OpensMeasurableSpace Y] (f : TestFunction Y)
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] : Integrable f.1 μ :=
  (isLocallyConstant f).continuous.integrable_of_hasCompactSupport (hasCompactSupport f)

variable [T2Space Y] [T2Space Z]

/-- The product of the test functions `a` and `b` takes the value `a y * b z` at `(y, z)`. -/
lemma TestFunction.tensor_apply (a : TestFunction Y) (b : TestFunction Z) (y : Y) (z : Z) :
    (tensor a b).1 (y, z) = a.1 y * b.1 z := rfl

/-- For a test function `Ψ` on `Y × Z`, the function `y ↦ Ψ (y, z)` is integrable for every measure
that is finite on compact sets. -/
lemma TestFunction.integrable_prodMk_left [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (Ψ : TestFunction (Y × Z)) (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] (z : Z) :
    Integrable (fun y : Y ↦ Ψ.1 (y, z)) μ :=
  TestFunction.integrable ⟨fun y : Y ↦ Ψ.1 (y, z),
    schwartzBruhat.comp Ψ.2 Prod.fst (fun _ ↦ rfl) (mapsTo_univ _ _) (by fun_prop) continuous_fst⟩ μ

/-- The characteristic function of `V`, as a test function, is `V.indicator 1`. -/
lemma TestFunction.setIndicator_apply {V : Set Y} (hV_open : IsOpen V) (hV_compact : IsCompact V)
    (y : Y) : (setIndicator hV_open hV_compact).1 y = V.indicator 1 y := rfl

end Space

section Extension

/-- In a locally compact non-archimedean group, a compact open set lies between any compact set and
any open set containing it. -/
lemma exists_isCompact_isOpen_superset_subset {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] {S U : Set G} (hS : IsCompact S)
    (hU : IsOpen U) (hSU : S ⊆ U) : ∃ V : Set G, IsOpen V ∧ IsCompact V ∧ S ⊆ V ∧ V ⊆ U := by
  -- Take `V = S M` for a small compact open subgroup `M`.
  obtain ⟨N, hN, hSN⟩ := compact_open_separated_mul_right hS hU hSU
  obtain ⟨N', hN'_compact, hN'⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨M, hM⟩ : ∃ M : OpenSubgroup G, (M : Set G) ⊆ N ∩ N' :=
    NonarchimedeanGroup.is_nonarchimedean (N ∩ N') (inter_mem hN hN')
  have hM_compact : IsCompact (M : Set G) :=
    hN'_compact.of_isClosed_subset M.isClosed (hM.trans inter_subset_right)
  exact ⟨S * (M : Set G), M.isOpen.mul_left, hS.mul hM_compact, subset_mul_left S M.one_mem,
    (mul_subset_mul_left (hM.trans inter_subset_left)).trans hSN⟩

/-- A compact open subset of a closed subset `C` of a locally compact Hausdorff non-archimedean
group is cut out by a compact open subset of the group. -/
lemma exists_isCompact_isOpen_preimage_eq {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [WeaklyLocallyCompactSpace G] {C : Set G} (hC : IsClosed C)
    {A : Set C} (hA_open : IsOpen A) (hA_compact : IsCompact A) :
    ∃ V : Set G, IsOpen V ∧ IsCompact V ∧ ∀ x : C, (x : G) ∈ V ↔ x ∈ A := by
  have h_rest : IsClosed (Subtype.val '' Aᶜ) := hC.isClosedMap_subtype_val _ hA_open.isClosed_compl
  have h_disjoint : Disjoint (Subtype.val '' A) (Subtype.val '' Aᶜ) :=
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  obtain ⟨V, hV_open, hV_compact, h_subset_V, hV_subset⟩ :=
    exists_isCompact_isOpen_superset_subset (hA_compact.image continuous_subtype_val)
      h_rest.isOpen_compl h_disjoint.subset_compl_right
  exact ⟨V, hV_open, hV_compact, fun x ↦
    ⟨fun hx ↦ by_contra fun h_notMem ↦ hV_subset hx ⟨x, h_notMem, rfl⟩,
      fun hx ↦ h_subset_V ⟨x, hx, rfl⟩⟩⟩

/-- A test function on a closed subset `C` of a locally compact Hausdorff non-archimedean group is
the restriction of a test function on the group. -/
theorem TestFunction.exists_extension {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [WeaklyLocallyCompactSpace G] {C : Set G} (hC : IsClosed C)
    (F : TestFunction C) : ∃ f : TestFunction G, ∀ x : C, f.1 x = F.1 x := by
  classical
  -- `F` takes finitely many values; extend its part on each level set and add up.
  obtain ⟨hF_const, hF_compact, -⟩ := F.2
  have h_part (c : ℂ) : ∃ a : TestFunction G, ∀ x : C, a.1 x = if F.1 x = c then c else 0 := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, fun x ↦ (ite_self 0).symm⟩
    have h_level : IsCompact {x : C | F.1 x = c} :=
      hF_compact.isCompact.of_isClosed_subset (hF_const.isClosed_fiber c) fun x hx ↦
        subset_tsupport _ (ne_of_eq_of_ne hx hc)
    obtain ⟨V, hV_open, hV_compact, hV⟩ :=
      exists_isCompact_isOpen_preimage_eq hC (hF_const.isOpen_fiber c) h_level
    exact ⟨c • setIndicator hV_open hV_compact, fun x ↦ by
      simp [setIndicator_apply, indicator_apply, hV x]⟩
  choose a ha using h_part
  obtain ⟨values, h_values⟩ := hF_compact.isCompact.elim_finite_subcover _ hF_const.isOpen_fiber
    fun x _ ↦ mem_iUnion.2 ⟨F.1 x, rfl⟩
  refine ⟨∑ c ∈ values, a c, fun x ↦ ?_⟩
  suffices F.1 x ∉ values → F.1 x = 0 by simpa [ha, ite_eq_left_iff, eq_comm]
  exact fun h_notMem ↦ image_eq_zero_of_notMem_tsupport fun hx ↦
    h_notMem (by simpa using h_values hx)

end Extension

/-! ### Invariant distributions -/
open _root_.GRHReadable.New.TestFunction

section Mean

variable {j : Γ →ₜ* G} {C : Set G} {I : TestFunction G →ₗ[ℂ] ℂ} [WeaklyLocallyCompactSpace G]
  {K L : Subgroup Γ} [CompactSpace K] [CompactSpace L]

/-- An invariant distribution `I` on `C`, for conjugation by `Γ` through `j`, takes the same value
at a test function and at the mean of its conjugates over a compact subgroup `L` of `Γ`. -/
lemma IsInvariantDistribution.map_compactMean [IsTopologicalGroup Γ]
    (hI : IsInvariantDistribution j C I)
    (f : TestFunction G) : I (compactMean (conjugate j) L f) = I f :=
  map_compactMean_of_const I fun l _ ↦ hI.map_conjugate l f

/-- Let `κ` be a finite family in `Γ` and `φ` a test function on `G`. Suppose that, for each `k` in
the compact subgroup `K`, the right translates of `φ` by the elements `j (κ i * k)` sum to zero.
Then the mean `ψ` of the conjugates of `φ` over `K` satisfies `∑ i, ψ (x * j (κ i)) = 0`. -/
lemma TestFunction.sum_compactMean_conjugate_eq_zero [IsTopologicalGroup Γ]
    {ι : Type} [Fintype ι] {κ : ι → Γ}
    {φ : TestFunction G} (h_sum : ∀ k ∈ K, ∑ i : ι, translate (1, j (κ i * k)) φ = 0) (x : G) :
    ∑ i : ι, (compactMean (conjugate j) K φ).1 (x * j (κ i)) = 0 := by
  -- The sum of the values at the points `x * j (κ i)` kills every conjugate of `φ` under `K`.
  have h_mean : (∑ i : ι, eval (x * j (κ i))) (compactMean (conjugate j) K φ) = 0 := by
    refine map_compactMean_of_const _ fun k hk ↦ ?_
    have h_eval : ∑ i : ι, eval ((j k)⁻¹ * x) (translate (1, j (κ i * k)) φ) = 0 := by
      rw [← map_sum, h_sum k hk, map_zero]
    rw [LinearMap.sum_apply, ← h_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eval_apply, conjugate_apply, translate_apply, inv_one, one_mul, map_mul, mul_assoc]
  simpa only [LinearMap.sum_apply, eval_apply] using h_mean

end Mean

/-! ### Uniqueness of Haar measure, with a parameter (for Step 2) -/

section Haar

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {Y : Type} [TopologicalSpace Y] [T2Space Y]

omit [T2Space Γ] [T2Space Y] in
/-- There is an open subgroup of `Γ` whose elements fix a given test function `Ψ` on `Γ × Y` under
right translation in the first variable. -/
lemma TestFunction.exists_isOpen_subgroup_forall_mul_right_eq (Ψ : TestFunction (Γ × Y)) :
    ∃ S : Subgroup Γ, IsOpen (S : Set Γ) ∧
      ∀ o ∈ S, ∀ (g : Γ) (y : Y), Ψ.1 (g * o, y) = Ψ.1 (g, y) := by
  let S : Subgroup Γ :=
    { carrier := {o : Γ | ∀ (g : Γ) (y : Y), Ψ.1 (g * o, y) = Ψ.1 (g, y)}
      one_mem' := fun g y ↦ by rw [mul_one]
      mul_mem' := fun ha hb g y ↦ by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g y ↦ by rw [← ha, inv_mul_cancel_right] }
  have h_const : IsLocallyConstant fun (o : Γ) (p : Γ × Y) ↦ Ψ.1 (p.1 * o, p.2) :=
    schwartzBruhat.isLocallyConstant_curry Ψ.2 (fun (o : Γ) (p : Γ × Y) ↦ (p.1 * o, p.2))
      (fun (o : Γ) (p : Γ × Y) ↦ (p.1 * o⁻¹, p.2)) (fun o p ↦ by rw [mul_inv_cancel_right])
  refine ⟨S, S.isOpen_of_mem_nhds (g := 1) ?_, fun o ho ↦ ho⟩
  filter_upwards [h_const.eventually_eq 1] with o ho g y using by simpa using congrFun ho (g, y)

/-- If `Γ` has a compact open subgroup `K`, every test function on `Γ × Y` is a finite sum of
products `(g, y) ↦ 1_{a O} g * ψ y`, for one compact open subgroup `O`, cosets `a O` and test
functions `ψ` on `Y`; here `tensor` is the product, `indicator _ _` is the characteristic function
of the compact open subgroup `O`, and `translate (a, 1) (indicator _ _)` is the characteristic
function of `a O`. -/
lemma TestFunction.exists_eq_sum_tensor {K : Subgroup Γ} (hK_open : IsOpen (K : Set Γ))
    (hK_compact : IsCompact (K : Set Γ)) (Ψ : TestFunction (Γ × Y)) :
    ∃ (O : Subgroup Γ) (hO_open : IsOpen (O : Set Γ)) (hO_compact : IsCompact (O : Set Γ))
      (cosets : Finset (Γ ⧸ O)) (ψ : Γ ⧸ O → TestFunction Y),
      Ψ = ∑ q ∈ cosets, tensor (translate (q.out, 1) (indicator hO_open hO_compact)) (ψ q) := by
  classical
  -- Let `O` be an open subgroup of `K` whose right translations fix `Ψ`. The support of `Ψ`
  -- meets finitely many cosets of `O`.
  obtain ⟨S, hS_open, hS_fixes⟩ := exists_isOpen_subgroup_forall_mul_right_eq Ψ
  let O : Subgroup Γ := K ⊓ S
  have hO_open : IsOpen (O : Set Γ) := hK_open.inter hS_open
  have hO_compact : IsCompact (O : Set Γ) :=
    hK_compact.inter_right (S.isClosed_of_isOpen hS_open)
  have : DiscreteTopology (Γ ⧸ O) := QuotientGroup.discreteTopology hO_open
  have h_finite : ((fun p : Γ × Y ↦ (p.1 : Γ ⧸ O)) '' tsupport Ψ.1).Finite :=
    ((hasCompactSupport Ψ).isCompact.image (by fun_prop)).finite_of_discrete
  let cosets : Finset (Γ ⧸ O) := h_finite.toFinset
  refine ⟨O, hO_open, hO_compact, cosets, fun q : Γ ⧸ O ↦ partialApply Ψ q.out, ?_⟩
  ext ⟨g, y⟩
  have h_out : Ψ.1 ((g : Γ ⧸ O).out, y) = Ψ.1 (g, y) := by
    obtain ⟨o, ho⟩ := QuotientGroup.mk_out_eq_mul O g
    rw [ho, hS_fixes o (Subgroup.mem_inf.1 o.2).2]
  have h_term (q : Γ ⧸ O) :
      (tensor (translate (q.out, 1) (indicator hO_open hO_compact)) (partialApply Ψ q.out)).1
        (g, y) = if (g : Γ ⧸ O) = q then Ψ.1 (q.out, y) else 0 := by
    rw [tensor_apply, translate_apply, mul_one]
    change (O : Set Γ).indicator 1 (q.out⁻¹ * g) * Ψ.1 (q.out, y) = _
    simp [indicator_apply, ← QuotientGroup.eq, eq_comm]
  suffices Ψ.1 (g, y) = if (g : Γ ⧸ O) ∈ cosets then Ψ.1 (g, y) else 0 by simpa [h_term, h_out]
  rw [eq_comm, ite_eq_left_iff]
  exact fun h_notMem ↦ (image_eq_zero_of_notMem_tsupport fun hp ↦
    h_notMem (h_finite.mem_toFinset.2 ⟨(g, y), hp, rfl⟩)).symm

/-- **Uniqueness of Haar measure, with a parameter.** Let the group `Γ` have a compact open subgroup
`K`, and let `Λ` be a linear form on the test functions (locally constant, of compact support) on
`Γ × Y` that is invariant under left translations in the first variable and kills the functions
that vanish on `Γ × X`. Then `Λ Ψ = 0` if the integral of `Ψ (·, y)` for a left Haar measure `μ`
vanishes for each `y ∈ X`. -/
theorem TestFunction.map_eq_zero_of_integral_eq_zero [MeasurableSpace Γ] [BorelSpace Γ]
    {K : Subgroup Γ} (hK_open : IsOpen (K : Set Γ)) (hK_compact : IsCompact (K : Set Γ))
    (μ : Measure Γ) [μ.IsHaarMeasure] {X : Set Y} {Λ : TestFunction (Γ × Y) →ₗ[ℂ] ℂ}
    (h_left : ∀ (a : Γ) (Ψ Ψ' : TestFunction (Γ × Y)),
      (∀ (g : Γ) (y : Y), Ψ'.1 (g, y) = Ψ.1 (a⁻¹ * g, y)) → Λ Ψ' = Λ Ψ)
    (h_zero : ∀ Ψ : TestFunction (Γ × Y), (∀ g : Γ, ∀ y ∈ X, Ψ.1 (g, y) = 0) → Λ Ψ = 0)
    {Ψ : TestFunction (Γ × Y)} (hΨ : ∀ y ∈ X, ∫ g : Γ, Ψ.1 (g, y) ∂μ = 0) : Λ Ψ = 0 := by
  -- Write `Ψ = ∑ 1_{a O} ⊗ ψ_a`. Then `Λ Ψ = Λ (∑ 1_O ⊗ ψ_a)`, and `vol O * ∑ ψ_a` is the
  -- integral of `Ψ` over `Γ`.
  obtain ⟨O, hO_open, hO_compact, cosets, ψ, rfl⟩ := exists_eq_sum_tensor hK_open hK_compact Ψ
  set e : TestFunction Γ := indicator hO_open hO_compact
  have h_integral (a : Γ) : ∫ g : Γ, (translate (a, 1) e).1 g ∂μ = μ.real O := by
    simp only [translate_apply, mul_one, integral_mul_left_eq_self e.1 a⁻¹]
    exact (integral_indicator_const (1 : ℂ) hO_open.measurableSet).trans (by simp)
  have h_vol : (μ.real O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 <| ENNReal.toReal_ne_zero.2
    ⟨hO_open.measure_ne_zero μ ⟨1, O.one_mem⟩, hO_compact.measure_ne_top⟩
  have h_sum (y : Y) (hy : y ∈ X) : ∑ q ∈ cosets, (ψ q).1 y = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left h_vol
    calc (μ.real O : ℂ) * ∑ q ∈ cosets, (ψ q).1 y
        = ∑ q ∈ cosets, ∫ g : Γ, (translate (q.out, 1) e).1 g * (ψ q).1 y ∂μ := by
          simp only [integral_mul_const, h_integral, Finset.mul_sum]
      _ = ∫ g : Γ, ∑ q ∈ cosets, (translate (q.out, 1) e).1 g * (ψ q).1 y ∂μ :=
          (integral_finsetSum _ fun q _ ↦ (TestFunction.integrable _ μ).mul_const _).symm
      _ = 0 := by simpa [tensor_apply] using hΨ y hy
  calc Λ (∑ q ∈ cosets, tensor (translate (q.out, 1) e) (ψ q))
      = Λ (∑ q ∈ cosets, tensor e (ψ q)) := by
        simp only [map_sum]
        exact Finset.sum_congr rfl fun q _ ↦ h_left q.out _ _ fun g y ↦ by
          simp [tensor_apply, translate_apply]
    _ = 0 := h_zero _ fun g y hy ↦ by simp [tensor_apply, ← Finset.mul_sum, h_sum y hy]

end Haar

/-! ### Step 1: slices and images -/

omit [IsTopologicalGroup G] [T2Space G] in
/-- The set `C` of the conjugates of the elements of a slice `X` is stable under conjugation by
`Γ`. -/
lemma IsSlice.conj_mem {j : Γ →ₜ* G} {H : Subgroup Γ} {C X : Set G} (hX : IsSlice j H C X) {x : G}
    (hx : x ∈ C) (a : Γ) : (j a)⁻¹ * x * j a ∈ C := by
  obtain ⟨g, hg⟩ := (hX.mem_iff x).1 hx
  exact (hX.mem_iff _).2 ⟨a⁻¹ * g, by simpa [mul_assoc] using hg⟩

variable {G Γ : Type} [Group G] [TopologicalSpace G]
  [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ]

variable {j : Γ →ₜ* G} {H : Subgroup Γ} {ν : Measure H} {C X : Set G}
  {Ψ Ψ' : TestFunction (Γ × G)} {f f' : TestFunction G} {I : TestFunction G →ₗ[ℂ] ℂ}

/-- The integral `fibreIntegral j ν Ψ g y` of a test function `Ψ` over the orbit
`{(g h, h⁻¹ y h) | h ∈ H}` is locally constant in `(g, y)`. -/
lemma isLocallyConstant_fibreIntegral [IsTopologicalGroup G] [IsTopologicalGroup Γ]
    (Ψ : TestFunction (Γ × G)) :
    IsLocallyConstant fun p : Γ × G ↦ fibreIntegral j ν Ψ p.1 p.2 := by
  -- The integrand, as a function of `h`, is itself locally constant in `(g, y)`.
  let orbit : Γ × G → Γ → Γ × G := fun p h ↦ (p.1 * h, (j h)⁻¹ * p.2 * j h)
  have h_const : IsLocallyConstant fun (p : Γ × G) (h : Γ) ↦ Ψ.1 (orbit p h) :=
    schwartzBruhat.isLocallyConstant_curry Ψ.2 (f := orbit) (g := fun (p q : Γ × G) ↦ p.1⁻¹ * q.1)
      (fun p h ↦ inv_mul_cancel_left p.1 h) (by fun_prop) (by fun_prop)
  exact h_const.comp fun u : Γ → ℂ ↦ ∫ h : H, u h ∂ν

/-- If the integral of `Ψ` over the orbit `{(g h, h⁻¹ y h) | h ∈ H}` is not zero, then `g y g⁻¹` is
`g' y' g'⁻¹` for a point `(g', y')` in the support of `Ψ`. -/
lemma mem_image_tsupport_of_fibreIntegral_ne_zero {g : Γ} {y : G}
    (h_ne : fibreIntegral j ν Ψ g y ≠ 0) :
    j g * y * (j g)⁻¹ ∈ (fun p : Γ × G ↦ j p.1 * p.2 * (j p.1)⁻¹) '' tsupport Ψ.1 := by
  obtain ⟨h, hΨ⟩ : ∃ h : H, Ψ.1 (g * h, (j h)⁻¹ * y * j h) ≠ 0 := by
    by_contra! h_all
    exact h_ne (by simp only [fibreIntegral, h_all, integral_zero])
  exact ⟨(g * h, (j h)⁻¹ * y * j h), subset_tsupport _ hΨ, by simp [mul_assoc]⟩

lemma IsImage.smul (hf : IsImage j ν X Ψ f) (c : ℂ) : IsImage j ν X (c • Ψ) (c • f) :=
  fun g y hy ↦ by simp [hf g y hy, fibreIntegral, integral_const_mul]

/-- Let `f` be an image of `Ψ` (its value at `g y g⁻¹`, for `y ∈ X`, is the integral of `Ψ` over the
`H`-orbit of `(g, y)`), and let `Ψ'` be the left translate of `Ψ` by `a` in the first variable. Then
the conjugate `x ↦ f (a⁻¹ x a)` is an image of `Ψ'`. -/
lemma IsImage.conjugate [IsTopologicalGroup G] [T2Space G] (hf : IsImage j ν X Ψ f) {a : Γ}
    (h_left : ∀ (g : Γ) (y : G), Ψ'.1 (g, y) = Ψ.1 (a⁻¹ * g, y)) :
    IsImage j ν X Ψ' (conjugate j a f) := by
  intro g y hy
  have h_conj : (j a)⁻¹ * (j g * y * (j g)⁻¹) * j a = j (a⁻¹ * g) * y * (j (a⁻¹ * g))⁻¹ := by
    simp [mul_assoc]
  calc (TestFunction.conjugate j a f).1 (j g * y * (j g)⁻¹)
      = f.1 (j (a⁻¹ * g) * y * (j (a⁻¹ * g))⁻¹) := by rw [conjugate_apply, h_conj]
    _ = fibreIntegral j ν Ψ (a⁻¹ * g) y := hf (a⁻¹ * g) y hy
    _ = fibreIntegral j ν Ψ' g y := by simp only [fibreIntegral, h_left, mul_assoc]

/-- Let `X` be a slice, so that `H` conjugates `X` into itself. If `Ψ` vanishes on `Γ × X`, then its
integrals over the `H`-orbits in `Γ × X` vanish, that is, `0` is an image of `Ψ`. -/
lemma IsSlice.isImage_zero (hX : IsSlice j H C X) (h_zero : ∀ g : Γ, ∀ y ∈ X, Ψ.1 (g, y) = 0) :
    IsImage j ν X Ψ 0 := by
  intro g y hy
  simp [fibreIntegral, fun h : H ↦ h_zero (g * h) _ ((hX.conj_mem_iff y hy h).2 h.2)]

/-- Let `X` be a slice of `C`, so that `C` consists of the conjugates of the elements of `X`. Two
images `f` and `f'` of `Ψ` agree on `C`, since both are given there by the integrals of `Ψ` over
`H`-orbits. Hence an invariant distribution `I` on `C`, a linear form that is invariant under
conjugation and depends only on the restriction to `C`, has the same value on them. -/
lemma IsInvariantDistribution.eq_of_isImage [IsTopologicalGroup G] [T2Space G]
    (hI : IsInvariantDistribution j C I)
    (hX : IsSlice j H C X) (hf : IsImage j ν X Ψ f) (hf' : IsImage j ν X Ψ f') : I f = I f' := by
  rw [← sub_eq_zero, ← map_sub]
  refine hI.eq_zero _ fun x hx ↦ ?_
  obtain ⟨g, hg⟩ := (hX.mem_iff x).1 hx
  have hx_conj : x = j g * ((j g)⁻¹ * x * j g) * (j g)⁻¹ := by group
  rw [Submodule.coe_sub, Pi.sub_apply, hx_conj, hf g _ hg, hf' g _ hg, sub_self]

variable [IsTopologicalGroup Γ] [BorelSpace Γ] [ν.IsHaarMeasure]

/-- For a left Haar measure `ν` on `H`, the integral of `Ψ` over the orbit
`{(g h, h⁻¹ y h) | h ∈ H}` does not change when `(g, y)` is replaced by another point
`(g a, a⁻¹ y a)` of the orbit. -/
lemma fibreIntegral_mul_conj (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) (a : H) :
    fibreIntegral j ν Ψ (g * a) ((j a)⁻¹ * y * j a) = fibreIntegral j ν Ψ g y := by
  simpa [fibreIntegral, mul_assoc] using
    integral_mul_left_eq_self (μ := ν) (fun h : H ↦ Ψ.1 (g * h, (j h)⁻¹ * y * j h)) a

/-- For a closed subgroup `H` and a Haar measure `ν` on it, a test function on `Γ × G` is integrable
along the orbit `h ↦ (g h, h⁻¹ y h)`. -/
lemma TestFunction.integrable_mul_conj [IsTopologicalGroup G] [T2Space G]
    [T2Space Γ] (hH : IsClosed (H : Set Γ)) (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) :
    Integrable (fun h : H ↦ Ψ.1 (g * h, (j h)⁻¹ * y * j h)) ν := by
  obtain ⟨h_const, h_compact, -⟩ :
      (fun h : Γ ↦ Ψ.1 (g * h, (j h)⁻¹ * y * j h)) ∈ TestFunction Γ :=
    schwartzBruhat.comp Ψ.2 (fun p : Γ × G ↦ g⁻¹ * p.1) (fun h ↦ inv_mul_cancel_left g h)
      (mapsTo_univ _ _) (by fun_prop) (by fun_prop)
  exact (h_const.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (h_compact.comp_isClosedEmbedding hH.isClosedEmbedding_subtypeVal)

/-- Let `H` be closed, and let `f` and `f'` be images of `Ψ` and `Ψ'` (their values at `g y g⁻¹`,
for `y ∈ X`, are the integrals over the `H`-orbit of `(g, y)`). Then `f + f'` is an image of
`Ψ + Ψ'`. -/
lemma IsImage.add [IsTopologicalGroup G] [T2Space G]
    [T2Space Γ] (hH : IsClosed (H : Set Γ)) (hf : IsImage j ν X Ψ f)
    (hf' : IsImage j ν X Ψ' f') : IsImage j ν X (Ψ + Ψ') (f + f') := by
  intro g y hy
  simp only [Submodule.coe_add, Pi.add_apply, hf g y hy, hf' g y hy, fibreIntegral]
  exact (integral_add (integrable_mul_conj hH Ψ g y) (integrable_mul_conj hH Ψ' g y)).symm

/-- Let `X` be a slice. The integral of `Ψ` over the `H`-orbit of `(g, g⁻¹ x g)` is the same for all
`g` that conjugate `x` into `X`, since two such `g` differ by an element of `H`. -/
lemma IsSlice.fibreIntegral_conj_eq (hX : IsSlice j H C X) (Ψ : TestFunction (Γ × G)) {x : G}
    {g g' : Γ} (hg : (j g)⁻¹ * x * j g ∈ X) (hg' : (j g')⁻¹ * x * j g' ∈ X) :
    fibreIntegral j ν Ψ g' ((j g')⁻¹ * x * j g') = fibreIntegral j ν Ψ g ((j g)⁻¹ * x * j g) := by
  have h_conj : (j (g⁻¹ * g'))⁻¹ * ((j g)⁻¹ * x * j g) * j (g⁻¹ * g') = (j g')⁻¹ * x * j g' := by
    simp [mul_assoc]
  have h_mem : g⁻¹ * g' ∈ H := (hX.conj_mem_iff _ hg (g⁻¹ * g')).1 (by rwa [h_conj])
  rw [← fibreIntegral_mul_conj Ψ g ((j g)⁻¹ * x * j g) ⟨g⁻¹ * g', h_mem⟩, h_conj,
    mul_inv_cancel_left]

/-- Let `X` be a slice of `C` (the conjugates of `X` make up `C`, and nearby points of `C` are
conjugated into `X` by elements near `1`), and for each `x ∈ C` let `g x` conjugate `x` into `X` (no
continuity of `g` is assumed). The integral of `Ψ` over the `H`-orbit of `(g x, (g x)⁻¹ x (g x))` is
a locally constant function of `x`. -/
lemma IsSlice.isLocallyConstant_fibreIntegral_conj [IsTopologicalGroup G] (hX : IsSlice j H C X)
    (Ψ : TestFunction (Γ × G)) {g : C → Γ} (hg : ∀ x : C, (j (g x))⁻¹ * x * j (g x) ∈ X) :
    IsLocallyConstant fun x : C ↦ fibreIntegral j ν Ψ (g x) ((j (g x))⁻¹ * x * j (g x)) := by
  -- A point `x` near `x₀` is conjugated into `X` by some `g x₀ * o` with `o` near `1`, and the
  -- integral over the orbit is locally constant in `(o, x)`.
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ ↦ ?_
  let Φ : Γ × C → ℂ := fun p ↦
    fibreIntegral j ν Ψ (g x₀ * p.1) ((j (g x₀ * p.1))⁻¹ * p.2 * j (g x₀ * p.1))
  have hΦ : IsLocallyConstant Φ :=
    (isLocallyConstant_fibreIntegral Ψ).comp_continuous
      (f := fun p : Γ × C ↦ (g x₀ * p.1, (j (g x₀ * p.1))⁻¹ * p.2 * j (g x₀ * p.1))) (by fun_prop)
  obtain ⟨O, hO, V, hV, hΦ_near⟩ :
      ∃ O ∈ 𝓝 (1 : Γ), ∃ V ∈ 𝓝 x₀, O ×ˢ V ⊆ {p : Γ × C | Φ p = Φ (1, x₀)} :=
    mem_nhds_prod_iff.1 (hΦ.eventually_eq (1, x₀))
  have h_tendsto : Tendsto (fun x : C ↦ (j (g x₀))⁻¹ * x * j (g x₀)) (𝓝 x₀)
      (𝓝[C] ((j (g x₀))⁻¹ * x₀ * j (g x₀))) :=
    tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto (by fun_prop) x₀,
      .of_forall fun x ↦ hX.conj_mem x.2 (g x₀)⟩
  have h_section : ∀ᶠ x : C in 𝓝 x₀, ∃ o ∈ O, (j o)⁻¹ * ((j (g x₀))⁻¹ * x * j (g x₀)) * j o ∈ X :=
    h_tendsto.eventually (hX.eventually_exists_conj_mem O hO _ (hg x₀))
  filter_upwards [hV, h_section] with x hx ⟨o, ho, hox⟩
  have h_mem : (j (g x₀ * o))⁻¹ * x * j (g x₀ * o) ∈ X := by simpa [mul_assoc] using hox
  calc fibreIntegral j ν Ψ (g x) ((j (g x))⁻¹ * x * j (g x))
      = Φ (o, x) := hX.fibreIntegral_conj_eq Ψ h_mem (hg x)
    _ = Φ (1, x₀) := hΦ_near (mk_mem_prod ho hx)
    _ = _ := by simp only [Φ, mul_one]

section Main

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ]
  {H : Subgroup Γ} [BorelSpace Γ]
  {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
  [WeaklyLocallyCompactSpace G] {j : Γ →ₜ* G} {C X : Set G}

/-- **Images.** Let `X` be a slice of `C` for conjugation by `Γ`: the map `(g, y) ↦ g y g⁻¹` from
`Γ × X` onto `C` is open, and its fibres are the orbits of the closed subgroup `H` of `Γ`. For a
Haar measure `ν` on `H`, every test function `Ψ` on `Γ × G` has an image: a test function `f` on `G`
whose value at `g y g⁻¹`, for `y ∈ X`, is the integral of `Ψ` over the orbit of `(g, y)`. -/
theorem IsSlice.exists_isImage (hX : IsSlice j H C X) (ν : Measure H) [ν.IsHaarMeasure]
    (Ψ : TestFunction (Γ × G)) : ∃ f : TestFunction G, IsImage j ν X Ψ f := by
  -- Choose `g x` conjugating `x ∈ C` into `X`, and integrate over the orbit of
  -- `(g x, (g x)⁻¹ x (g x))`.
  choose g hg using fun x : C ↦ (hX.mem_iff x).1 x.2
  let F : C → ℂ := fun x ↦ fibreIntegral j ν Ψ (g x) ((j (g x))⁻¹ * x * j (g x))
  have hF_compact : HasCompactSupport F := by
    let S : Set G := (fun p : Γ × G ↦ j p.1 * p.2 * (j p.1)⁻¹) '' tsupport Ψ.1
    have hS_compact : IsCompact S := (hasCompactSupport Ψ).isCompact.image (by fun_prop)
    have h_support (x : C) (h_ne : F x ≠ 0) : (x : G) ∈ S := by
      simpa [S, mul_assoc] using mem_image_tsupport_of_fibreIntegral_ne_zero h_ne
    exact HasCompactSupport.of_support_subset_isCompact
      (hX.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hS_compact) h_support
  let F' : TestFunction C :=
    ⟨F, hX.isLocallyConstant_fibreIntegral_conj Ψ hg, hF_compact, subset_univ _⟩
  obtain ⟨f, hf⟩ : ∃ f : TestFunction G, ∀ x : C, f.1 x = F x := exists_extension hX.isClosed F'
  refine ⟨f, fun a y hy ↦ ?_⟩
  have h_conj : (j a)⁻¹ * (j a * y * (j a)⁻¹) * j a = y := by group
  have h_mem : (j a)⁻¹ * (j a * y * (j a)⁻¹) * j a ∈ X := by rwa [h_conj]
  let x : C := ⟨j a * y * (j a)⁻¹, (hX.mem_iff _).2 ⟨a, h_mem⟩⟩
  calc f.1 x = F x := hf x
    _ = fibreIntegral j ν Ψ a ((j a)⁻¹ * x * j a) := hX.fibreIntegral_conj_eq Ψ h_mem (hg x)
    _ = fibreIntegral j ν Ψ a y := by rw [h_conj]

/-! ### Step 2: invariant distributions on images -/

/-- Let `X` be a slice of `C` and `I` an invariant distribution on `C` (a linear form on the test
functions on `G`, invariant under conjugation by `Γ` and depending only on the restriction to `C`).
There is a linear form `Λ` on the test functions on `Γ × G` such that `Λ Ψ = I f` for every image
`f` of `Ψ` under integration over the fibres of `Γ × X → C`. -/
lemma IsInvariantDistribution.exists_linearMap_eq_of_isImage [T2Space Γ]
    {I : TestFunction G →ₗ[ℂ] ℂ} (hI : IsInvariantDistribution j C I) (hX : IsSlice j H C X)
    (ν : Measure H) [ν.IsHaarMeasure] :
    ∃ Λ : TestFunction (Γ × G) →ₗ[ℂ] ℂ,
      ∀ (Ψ : TestFunction (Γ × G)) (f : TestFunction G), IsImage j ν X Ψ f → Λ Ψ = I f := by
  choose image h_image using hX.exists_isImage ν
  have h_eq {Ψ : TestFunction (Γ × G)} {f : TestFunction G} (hf : IsImage j ν X Ψ f) :
      I (image Ψ) = I f := hI.eq_of_isImage hX (h_image Ψ) hf
  have h_add (Ψ Ψ' : TestFunction (Γ × G)) : I (image (Ψ + Ψ')) = I (image Ψ) + I (image Ψ') := by
    rw [h_eq ((h_image Ψ).add hX.isClosed_subgroup (h_image Ψ')), map_add]
  have h_smul (c : ℂ) (Ψ : TestFunction (Γ × G)) : I (image (c • Ψ)) = c • I (image Ψ) := by
    rw [h_eq ((h_image Ψ).smul c), map_smul]
  exact ⟨{ toFun := fun Ψ ↦ I (image Ψ), map_add' := h_add, map_smul' := h_smul },
    fun Ψ f hf ↦ h_eq hf⟩

/-- **Descent to a slice.** Let `Γ` have a compact open subgroup `K` and let `μ` and `ν` be Haar
measures on `Γ` and on `H`. Let `X` be a slice of `C` with the fibres of `Γ × X → C` the orbits of
`H`, and let `I` be an invariant distribution on `C`: a linear form on the test functions on `G`
that is invariant under conjugation by `Γ` and depends only on the restriction to `C`. If the
integral of `Ψ (·, y)` over `Γ` vanishes for each `y ∈ X`, then `I f = 0` for every image `f` of
`Ψ`: a test function whose value at `g y g⁻¹`, for `g ∈ Γ` and `y ∈ X`, is the integral of `Ψ` over
the orbit of `(g, y)`. -/
theorem IsInvariantDistribution.eq_zero_of_isImage [T2Space Γ] {K : Subgroup Γ}
    {I : TestFunction G →ₗ[ℂ] ℂ} (hI : IsInvariantDistribution j C I) (hX : IsSlice j H C X)
    (hK_open : IsOpen (K : Set Γ)) (hK_compact : IsCompact (K : Set Γ))
    (μ : Measure Γ) [μ.IsHaarMeasure] {ν : Measure H} [ν.IsHaarMeasure]
    {Ψ : TestFunction (Γ × G)} (hΨ : ∀ y ∈ X, ∫ g : Γ, Ψ.1 (g, y) ∂μ = 0)
    {f : TestFunction G} (hf : IsImage j ν X Ψ f) : I f = 0 := by
  -- The value of `I` on the image is a linear form in `Ψ` that left translations do not change.
  obtain ⟨Λ, hΛ⟩ := hI.exists_linearMap_eq_of_isImage hX ν
  have h_left (a : Γ) (Φ Φ' : TestFunction (Γ × G))
      (h_translate : ∀ (g : Γ) (y : G), Φ'.1 (g, y) = Φ.1 (a⁻¹ * g, y)) : Λ Φ' = Λ Φ := by
    obtain ⟨φ, hφ⟩ := hX.exists_isImage ν Φ
    rw [hΛ Φ' (conjugate j a φ) (hφ.conjugate h_translate), hI.map_conjugate, hΛ Φ φ hφ]
  have h_zero (Φ : TestFunction (Γ × G)) (hΦ : ∀ g : Γ, ∀ y ∈ X, Φ.1 (g, y) = 0) : Λ Φ = 0 := by
    rw [hΛ Φ 0 (hX.isImage_zero hΦ), map_zero]
  rw [← hΛ Ψ f hf]
  exact map_eq_zero_of_integral_eq_zero hK_open hK_compact μ h_left h_zero hΨ

end Main

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.CoprimeFactors
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.TestFunction end GRHReadable.New.TestFunction
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coprime factors

Let `w` be a split place, `A, B` coprime non-units of `E_w[X]`, and `C` the set of elements of the
finite adelic group `Gf E n` with characteristic polynomial `A B` at `w`. An invariant distribution
`I` on `C` kills every test function `φ` that is cuspidal at `w` (`eq_zero_of_coprime_factors`).

Let `H` be the block diagonal subgroup of `GL_n(E_w)` with blocks of sizes `deg A` and `deg B`, `N`
the group of the unipotent matrices `1 + z` with `z` an upper right block, and `X ⊆ C` the set of
the `y` whose component `y_w` is block diagonal, with `A, B` as characteristic polynomials of the
blocks up to scalars. First `φ` is replaced by the mean of its conjugates under `GL_n(O_w)`.

* Step 1, images. The projection onto the kernel of `A(y_w)` along the kernel of `B(y_w)` is a fixed
  polynomial in `y_w` for `y ∈ C`. So `X` is a slice of `C` for `H` (`isSlice_blockLocus`), and test
  functions `Ψ` on `GL_n(E_w) × X` can be integrated over the fibres of `(g, y) ↦ g y g⁻¹`.
* Step 2. If the integrals of `Ψ (·, y)` vanish, then `I` kills the image of `Ψ`. This is
  `IsInvariantDistribution.eq_zero_of_isImage`, proved for any slice.
* Step 3, the choice of `Ψ`. Put `Ψ (g, y) = φ (g y g⁻¹)` for `g` in `U = GL_n(O_w) N` and `0`
  otherwise. This is the restriction to `GL_n(E_w) × X` of a test function on `GL_n(E_w) × Gf E n`
  (`exists_testFunction_eq_indicator`), its image is `φ` times the volume of `H ∩ GL_n(O_w)`
  (`isImage_blockLocus_smul`), and its integrals over `GL_n(E_w)` vanish because the conjugates of
  `y ∈ X` under `N` fill the coset `y N` (`integral_indicator_iwasawaSet_eq_zero`).

Notions from other files:
* `upperBlocks ε` is the set of the upper right blocks, the matrices `z` with `ε z = z` and
  `z ε = 0`.
* `radicalHom hε Y` is `1 + ε Y (1 - ε)`, an element of the unipotent radical that belongs to the
  idempotent `ε`; `coordProjector T` is the projector on the coordinates in `T`.
* `intGL n O` is `GL_n(O)`, and `localIntGL n w` is `GL_n(O_w)`. A `TestFunction` on a space is a
  locally constant function to `ℂ` with compact support; `φ.1` is the function itself.
* `IsSlice j H C X`, for a continuous homomorphism `j` of `Γ` into a group, says that
  `(g, y) ↦ j g * y * (j g)⁻¹` takes `Γ × X` onto the closed set `C`, has local sections, and has
  the orbits of `H` as fibres; `IsImage j ν X Ψ f` says that `f` is the integral of `Ψ` over the
  fibres.

## Relation to the literature

Part of a known result: in a simple trace formula with a cuspidal test function the terms that are
not elliptic vanish (Deligne and Kazhdan). The proof here is a descent of invariant distributions to
the block diagonal subgroup.
-/

open _root_.NumberField _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology _root_.Filter _root_.Pointwise _root_.Multiplicative _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

namespace New

/-! ### The block diagonal group and the radical of an idempotent -/

section Levi

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] {ε : Matrix n n k} {O : Subring k}

lemma mem_blockDiagonalGroup {h : GL n k} : h ∈ blockDiagonalGroup ε ↔ h.1 * ε = ε * h.1 := Iff.rfl

/-- The radical of the idempotent `ε` consists of the `u` for which `u - 1` is an upper right
block. -/
lemma mem_range_radicalHom (hε : IsIdempotentElem ε) {u : GL n k} :
    u ∈ (radicalHom hε).range ↔ u.1 - 1 ∈ upperBlocks ε := by
  refine ⟨?_, fun hu ↦ ⟨ofAdd (u.1 - 1), Units.ext ?_⟩⟩
  · rintro ⟨Y, rfl⟩
    simpa [coe_radicalHom] using mul_mul_one_sub_mem_upperBlocks hε Y.toAdd
  · rw [coe_radicalHom_of_mem hε hu, add_sub_cancel]

/-- The block diagonal group of an idempotent `ε` normalises the radical of `ε`. -/
lemma conj_mem_range_radicalHom (hε : IsIdempotentElem ε) {h u : GL n k}
    (hh : h ∈ blockDiagonalGroup ε) (hu : u ∈ (radicalHom hε).range) :
    h⁻¹ * u * h ∈ (radicalHom hε).range := by
  have h_keeps {g : GL n k} (hg : g ∈ blockDiagonalGroup ε) : ε * (g.1 * ε) = g.1 * ε := by
    rw [← mul_assoc, ← mem_blockDiagonalGroup.1 hg, mul_assoc, hε.eq]
  have h_eq : (h⁻¹ * u * h).1 - 1 = h⁻¹.1 * (u.1 - 1) * h.1 := by simp [mul_sub, sub_mul]
  rw [mem_range_radicalHom, h_eq]
  exact mul_mem_upperBlocks_right (h_keeps hh)
    (mul_mem_upperBlocks_left (h_keeps (inv_mem hh)) ((mem_range_radicalHom hε).1 hu))

/-- For `h` block diagonal and `u` in the radical of the idempotent `ε`, the two diagonal blocks of
`h u` add up to `h`. -/
lemma diagonal_blocks_mul_radical (hε : IsIdempotentElem ε) {h u : GL n k}
    (hh : h ∈ blockDiagonalGroup ε) (hu : u ∈ (radicalHom hε).range) :
    ε * (h * u).1 * ε + (1 - ε) * (h * u).1 * (1 - ε) = h.1 := by
  obtain ⟨h_left, h_right⟩ : ε * (u.1 - 1) = u.1 - 1 ∧ (u.1 - 1) * ε = 0 :=
    (mem_range_radicalHom hε).1 hu
  have h_comm : h.1 * ε = ε * h.1 := mem_blockDiagonalGroup.1 hh
  have h_fix : u.1 * ε = ε := by linear_combination (norm := noncomm_ring) h_right
  have h_first : ε * (h.1 * u.1) * ε = h.1 * ε := by
    rw [mul_assoc, mul_assoc, h_fix, h_comm, ← mul_assoc, hε.eq]
  have h_second : (1 - ε) * (h.1 * u.1) = h.1 * (1 - ε) := by
    linear_combination (norm := noncomm_ring) h_comm * u.1 - h.1 * h_left
  simp [h_first, h_second, mul_assoc h.1, hε.one_sub.eq, ← mul_add]

/-- Let the idempotent `ε` have entries in the subring `O`. If `h u` lies in `GL_n(O)`, with `h`
block diagonal and `u` in the radical, then `h` lies in `GL_n(O)`. -/
lemma mem_intGL_of_mul_radical (hε : IsIdempotentElem ε) (hε_int : ε ∈ O.matrix) {h u : GL n k}
    (hh : h ∈ blockDiagonalGroup ε) (hu : u ∈ (radicalHom hε).range)
    (h_int : h * u ∈ intGL n O) : h ∈ intGL n O := by
  have h_entries {g v : GL n k} (hg : g ∈ blockDiagonalGroup ε) (hv : v ∈ (radicalHom hε).range)
      (hgv : (g * v).1 ∈ O.matrix) : g.1 ∈ O.matrix := by
    have h_compl : 1 - ε ∈ O.matrix := sub_mem (one_mem _) hε_int
    rw [← diagonal_blocks_mul_radical hε hg hv]
    apply_rules [add_mem, mul_mem]
  have h_inv : (h * u)⁻¹ = h⁻¹ * (h⁻¹⁻¹ * u⁻¹ * h⁻¹) := by group
  obtain ⟨h_val, h_val_inv⟩ := mem_intGL.1 h_int
  rw [h_inv] at h_val_inv
  exact mem_intGL.2 ⟨h_entries hh hu h_val, h_entries (inv_mem hh)
    (conj_mem_range_radicalHom hε (inv_mem hh) (inv_mem hu)) h_val_inv⟩

/-- The set `GL_n(O) N` is invariant under right translation by the radical `N`. -/
lemma mul_radical_mem_iwasawaSet_iff (hε : IsIdempotentElem ε) {g m : GL n k}
    (hm : m ∈ (radicalHom hε).range) : g * m ∈ iwasawaSet hε O ↔ g ∈ iwasawaSet hε O := by
  constructor
  · rintro ⟨a, ha, u, hu, h_eq⟩
    exact ⟨a, ha, u * m⁻¹, mul_mem hu (inv_mem hm), by simp [← mul_assoc, h_eq]⟩
  · rintro ⟨a, ha, u, hu, rfl⟩
    exact ⟨a, ha, u * m, mul_mem hu hm, (mul_assoc a u m).symm⟩

/-- Let the idempotent `ε` have entries in `O`, and let `N` be its radical. For `g` in `GL_n(O) N`
and `h` block diagonal, `g h` lies in `GL_n(O) N` exactly if `h` lies in `GL_n(O)`. -/
lemma mul_mem_iwasawaSet_iff (hε : IsIdempotentElem ε) (hε_int : ε ∈ O.matrix) {g h : GL n k}
    (hg : g ∈ iwasawaSet hε O) (hh : h ∈ blockDiagonalGroup ε) :
    g * h ∈ iwasawaSet hε O ↔ h ∈ intGL n O := by
  obtain ⟨a, ha, u, hu, rfl⟩ := hg
  have hu_conj : h⁻¹ * u * h ∈ (radicalHom hε).range := conj_mem_range_radicalHom hε hh hu
  refine ⟨?_, fun h_int ↦ ⟨a * h, mul_mem ha h_int, h⁻¹ * u * h, hu_conj, by group⟩⟩
  rintro ⟨a', ha', u', hu', h_eq⟩
  have h_quot : h * (h⁻¹ * u * h * u'⁻¹) = a⁻¹ * a' := by
    rw [eq_mul_inv_of_mul_eq h_eq]
    group
  refine mem_intGL_of_mul_radical hε hε_int hh (mul_mem hu_conj (inv_mem hu')) ?_
  simpa only [h_quot] using mul_mem (inv_mem ha) ha'

/-- If `e` is a projection onto the image of the idempotent `ε`, then the element `1 + (ε - e)` of
the radical conjugates `ε` to `e`. -/
lemma semiconjBy_radicalHom_sub (hε : IsIdempotentElem ε) {e : Matrix n n k}
    (h_range : ε * e = e) (h_fix : e * ε = ε) :
    SemiconjBy (radicalHom hε (ofAdd (ε - e))).1 ε e := by
  have h_mem : ε - e ∈ upperBlocks ε :=
    ⟨by rw [mul_sub, hε.eq, h_range], by rw [sub_mul, hε.eq, h_fix, sub_self]⟩
  have h_idem : e * e = e := by rw [← h_range, mul_assoc, ← mul_assoc e, h_fix, ← mul_assoc, hε.eq]
  rw [SemiconjBy, coe_radicalHom_mul_idempotent, coe_radicalHom_of_mem hε h_mem, mul_add, mul_sub,
    h_fix,
    h_idem, mul_one, add_sub_cancel]

/-- An element `u` of the radical is recovered from the idempotent `e = u ε u⁻¹` as
`1 + (ε - e)`. -/
lemma radicalHom_sub_eq (hε : IsIdempotentElem ε) {u : GL n k} (hu : u ∈ (radicalHom hε).range)
    {e : Matrix n n k} (he : SemiconjBy u.1 ε e) : radicalHom hε (ofAdd (ε - e)) = u := by
  obtain ⟨h_left, h_right⟩ : ε * (u.1 - 1) = u.1 - 1 ∧ (u.1 - 1) * ε = 0 :=
    (mem_range_radicalHom hε).1 hu
  have h_fix : u.1 * ε = ε := by linear_combination (norm := noncomm_ring) h_right
  have h_sq : (u.1 - 1) * (u.1 - 1) = 0 := mul_eq_zero_of_mem_upperBlocks ⟨h_left, h_right⟩ h_left
  have h_sub : ε - e = u.1 - 1 := u.isUnit.mul_right_cancel <| by
    linear_combination (norm := noncomm_ring) he.eq - h_fix + h_left - h_sq
  exact Units.ext (by rw [h_sub, coe_radicalHom_of_mem hε ⟨h_left, h_right⟩, add_sub_cancel])

end Levi

/-! ### The Iwasawa decomposition and the projection of a coprime factorisation -/

section ColumnSpace

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] {a b : Matrix n n k}

/-- If `a u = g b` with `u` and `g` invertible, then `g` moves the image of `b` onto that of `a`. -/
lemma columnSpace_eq_smul (g u : GL n k) (h_eq : a * u.1 = g.1 * b) :
    columnSpace a = g • columnSpace b := by
  ext M
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨b * (u⁻¹.1 * N), Set.mem_range_self _, by simp [← mul_assoc, ← h_eq]⟩
  · rintro ⟨M', ⟨N, rfl⟩, rfl⟩
    exact ⟨u.1 * N, by simp [← mul_assoc, h_eq]⟩

/-- An idempotent fixes the columns of every matrix with the same image. -/
lemma mul_eq_of_columnSpace_eq (ha : IsIdempotentElem a) (h_col : columnSpace b = columnSpace a) :
    a * b = b := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix n n k, a * M = b := h_col.subset ⟨1, mul_one b⟩
  rw [← hM, ← mul_assoc, ha.eq]

/-- The permutation matrix of `σ` moves the coordinate subspace of `T` onto that of `σ T`. -/
lemma columnSpace_coordProjector_map (T : Finset n) (σ : Equiv.Perm n) :
    columnSpace (coordProjector (k := k) (T.map σ.toEmbedding)) =
      permGL (R := k) σ • columnSpace (coordProjector T) := by
  have h_comm : coordProjector (T.map σ.toEmbedding) * (permGL (R := k) σ).1 =
      (permGL (R := k) σ).1 * coordProjector T := by
    ext i j
    obtain rfl | hij := eq_or_ne (σ.symm i) j <;>
      simp [coordProjector, permMatrixHom, PEquiv.toMatrix_apply, Equiv.Perm.inv_def, *]
  exact columnSpace_eq_smul (permGL σ) (permGL σ) h_comm

end ColumnSpace

section Projector

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

/-- In characteristic zero an element of the radical of `ε` is conjugate to its square, by the
matrix `1 + ε`, which is `2` on the image of `ε` and `1` on its kernel. -/
lemma isConj_mul_self_of_mem_range_radicalHom [CharZero F] {ε : Matrix n n F}
    (hε : IsIdempotentElem ε) {m : GL n F} (hm : m ∈ (radicalHom hε).range) : IsConj m (m * m) := by
  have h_inv : (1 + ε) * (1 - (2⁻¹ : F) • ε) = 1 := by
    simp [mul_sub, add_mul, hε.eq, ← two_smul F, smul_smul]
  obtain ⟨h_left, h_right⟩ : ε * (m.1 - 1) = m.1 - 1 ∧ (m.1 - 1) * ε = 0 :=
    (mem_range_radicalHom hε).1 hm
  have h_sq : (m.1 - 1) * (m.1 - 1) = 0 := mul_eq_zero_of_mem_upperBlocks ⟨h_left, h_right⟩ h_left
  -- With `m = 1 + z`, both sides equal `1 + ε + 2 z`.
  have h_semiconj : (1 + ε) * m.1 = m.1 * m.1 * (1 + ε) := by
    linear_combination (norm := noncomm_ring) h_left - h_sq - (m.1 + 1) * h_right
  exact isConj_iff.2 ⟨⟨1 + ε, 1 - (2⁻¹ : F) • ε, h_inv, mul_eq_one_comm.1 h_inv⟩,
    mul_inv_eq_iff_eq_mul.2 (Units.ext h_semiconj)⟩

/-- The image of a diagonal matrix is the coordinate subspace of its non-zero entries. -/
lemma columnSpace_diagonal {d : n → F} {T : Finset n} (hT : ∀ i : n, i ∈ T ↔ d i ≠ 0) :
    columnSpace (diagonal d) = columnSpace (coordProjector T) := by
  classical
  let t : n → Fˣ := fun i ↦ if h : d i = 0 then 1 else Units.mk0 (d i) h
  have h_factor : coordProjector T * (diagGL t).1 = (1 : GL n F).1 * diagonal d := by
    rw [Units.val_one, one_mul, coordProjector, coe_diagGL, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [t, hT, hi]
  rw [columnSpace_eq_smul 1 (diagGL t) h_factor, one_smul]

/-- **Iwasawa decomposition, for subspaces.** Let `O` be a subring of `F` with `IsValuationPair O`
(of any two elements of `F` one is a multiple of the other by an element of `O`, for instance a
valuation subring), and let `T` be a set of coordinates with as many elements as the rank
of `e`. Then some element of `GL_n(O)`, the group `intGL n O`, moves the coordinate subspace of `T`,
the image of `coordProjector T`, onto the image of `e`, given by `columnSpace e`. -/
lemma exists_columnSpace_eq_smul_coordProjector {O : Subring F} (hO : IsValuationPair O)
    (e : Matrix n n F) {T : Finset n} (hT : T.card = e.rank) :
    ∃ a ∈ intGL n O, columnSpace e = a • columnSpace (coordProjector T) := by
  classical
  -- Write `e = a d b` in Smith normal form and permute `T` onto the support of `d`.
  obtain ⟨a, ha, b, -, d, h_smith⟩ := hO.smith_normal_form e
  have h_rank : T.card = (Finset.univ.filter fun i : n ↦ d i ≠ 0).card := by
    rw [hT, h_smith, rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units b),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units a), rank_diagonal,
      Fintype.card_subtype]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ h_rank
  refine ⟨a * permGL σ, mul_mem ha (permGL_mem_intGL σ), ?_⟩
  calc columnSpace e = a • columnSpace (diagonal d) :=
        columnSpace_eq_smul a b⁻¹ (by simp [h_smith])
    _ = a • columnSpace (coordProjector (T.map σ.toEmbedding)) := by
        rw [hσ, columnSpace_diagonal Finset.mem_filter_univ]
    _ = (a * permGL σ) • columnSpace (coordProjector T) := by
        rw [columnSpace_coordProjector_map, mul_smul]

lemma rank_coordProjector (T : Finset n) : (coordProjector T : Matrix n n F).rank = T.card := by
  classical
  simp [coordProjector, rank_diagonal]

/-- **Iwasawa decomposition, for idempotents.** Let `O` be a subring of `F` with `IsValuationPair O`
(for instance a valuation subring). An idempotent `e` of rank `|T|` is `g ε g⁻¹`, with `ε` the
coordinate projector of `T`, for some `g` in `GL_n(O) N`, where `N` is the radical of `ε`. -/
lemma exists_mem_iwasawaSet_semiconjBy {O : Subring F} (hO : IsValuationPair O) {e : Matrix n n F}
    (he : IsIdempotentElem e) {T : Finset n} (hT : T.card = e.rank) :
    ∃ g ∈ iwasawaSet (isIdempotentElem_coordProjector T) O,
      SemiconjBy g.1 (coordProjector T) e := by
  -- An integral `a` matches the images; then `a⁻¹ e a` projects onto the coordinate subspace.
  obtain ⟨a, ha, h_col⟩ := exists_columnSpace_eq_smul_coordProjector hO e hT
  set e' : Matrix n n F := a⁻¹.1 * e * a.1 with he'
  have h_semiconj : SemiconjBy a.1 e' e := by simp [SemiconjBy, he', mul_assoc]
  have h_idem : IsIdempotentElem e' := by
    simp [IsIdempotentElem, he', mul_assoc, ← mul_assoc e, he.eq]
  have h_col' : columnSpace e' = columnSpace (coordProjector T) := by
    rw [columnSpace_eq_smul a⁻¹ a⁻¹ h_semiconj.units_inv_symm_left.eq.symm, h_col, inv_smul_smul]
  refine ⟨a * radicalHom (isIdempotentElem_coordProjector T) (ofAdd (coordProjector T - e')),
    Set.mul_mem_mul ha ⟨_, rfl⟩, h_semiconj.mul_left ?_⟩
  exact semiconjBy_radicalHom_sub _ (mul_eq_of_columnSpace_eq (isIdempotentElem_coordProjector T)
    h_col')
    (mul_eq_of_columnSpace_eq h_idem h_col'.symm)

/-- **Iwasawa decomposition.** Let `O` be a subring of `F` with `IsValuationPair O` (for instance a
valuation subring). Every invertible matrix lies in `GL_n(O) N H`, with `N` the radical and `H` the
block diagonal group of the coordinate projector of `T`. -/
lemma exists_mul_mem_iwasawaSet {O : Subring F} (hO : IsValuationPair O) (T : Finset n)
    (g : GL n F) : ∃ h ∈ blockDiagonalGroup (coordProjector T),
      g * h ∈ iwasawaSet (isIdempotentElem_coordProjector T) O := by
  set e : Matrix n n F := g.1 * coordProjector T * g⁻¹.1 with he
  have h_semiconj : SemiconjBy g.1 (coordProjector T) e := by simp [SemiconjBy, he]
  have h_idem : IsIdempotentElem e := by
    simp [IsIdempotentElem, he, mul_assoc, ← mul_assoc (coordProjector T),
      (isIdempotentElem_coordProjector T).eq]
  have h_rank : T.card = e.rank := by
    rw [he, rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units g⁻¹),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units g), rank_coordProjector]
  obtain ⟨u, hu, hu_semiconj⟩ := exists_mem_iwasawaSet_semiconjBy hO h_idem h_rank
  exact ⟨g⁻¹ * u, h_semiconj.units_inv_symm_left.mul_left hu_semiconj, by simpa using hu⟩

/-- Over an algebraically closed field the trace of `p(y)` is the sum of `p` over the roots of the
characteristic polynomial of `y`, with multiplicity. -/
lemma trace_aeval_eq_sum_roots [IsAlgClosed F] (y : Matrix n n F) (p : F[X]) :
    (aeval y p).trace = (y.charpoly.roots.map p.eval).sum := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Multiset.sum_map_add]
  | monomial m c =>
    simp [aeval_monomial, ← Algebra.smul_def, trace_pow_eq_sum_roots, Multiset.sum_map_mul_left]

variable {A B u v : F[X]} {y : Matrix n n F}

/-- If `u A + v B = 1` and `y` has characteristic polynomial `A B`, then `(v B)(y)` is
idempotent (it is the projection onto the kernel of `A(y)` along the kernel of `B(y)`). -/
lemma isIdempotentElem_aeval_of_charpoly_eq (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    IsIdempotentElem (aeval y (v * B)) := by
  have h_poly : v * B * (v * B) = v * B - u * v * y.charpoly := by
    linear_combination (v * B) * huv + u * v * hy
  simp only [IsIdempotentElem, ← map_mul, h_poly]
  simp [aeval_self_charpoly]

/-- If `u A + v B = 1` and `y` has characteristic polynomial `A B`, then the projection `(v B)(y)`
onto the kernel of `A(y)` has trace `deg A`. -/
lemma trace_aeval_eq_natDegree (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    (aeval y (v * B)).trace = A.natDegree := by
  -- Over an algebraic closure, `v B` is `1` at the roots of `A` and `0` at the roots of `B`.
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  have hAB : A.map f * B.map f ≠ 0 := by simpa [hy] using (y.charpoly_monic.map f).ne_zero
  have hA (x : AlgebraicClosure F) (hx : x ∈ (A.map f).roots) : ((v * B).map f).eval x = 1 := by
    simp [eq_sub_of_add_eq' huv, (isRoot_of_mem_roots hx).eq_zero, -eval_map_algebraMap]
  have hB (x : AlgebraicClosure F) (hx : x ∈ (B.map f).roots) : ((v * B).map f).eval x = 0 := by
    simp [(isRoot_of_mem_roots hx).eq_zero]
  apply f.injective
  calc f (aeval y (v * B)).trace
      = ((A.map f * B.map f).roots.map ((v * B).map f).eval).sum := by
        rw [AddMonoidHom.map_trace, map_aeval_matrix, trace_aeval_eq_sum_roots, charpoly_map, hy,
          Polynomial.map_mul (p := A)]
    _ = ((A.map f).roots.map fun _ ↦ 1).sum + ((B.map f).roots.map fun _ ↦ 0).sum := by
        rw [roots_mul hAB, Multiset.map_add, Multiset.sum_add, Multiset.map_congr rfl hA,
          Multiset.map_congr rfl hB]
    _ = f A.natDegree := by simp [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]

/-- In characteristic zero, if `u A + v B = 1` and `y` has characteristic polynomial `A B`, then the
projection `(v B)(y)` onto the kernel of `A(y)` has rank `deg A`. -/
lemma rank_aeval_eq_natDegree [CharZero F] (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    (aeval y (v * B)).rank = A.natDegree := by
  rw [← Nat.cast_inj (R := F), ← trace_eq_rank_of_isIdempotentElem
    (isIdempotentElem_aeval_of_charpoly_eq huv hy), trace_aeval_eq_natDegree huv hy]

/-- If `A B` is a characteristic polynomial and neither factor is a unit, some proper non-empty set
of coordinates has `deg A` elements. -/
lemma exists_finset_card_eq_natDegree (hA : ¬IsUnit A) (hB : ¬IsUnit B) (hy : y.charpoly = A * B) :
    ∃ T : Finset n, T ≠ ∅ ∧ T ≠ Finset.univ ∧ T.card = A.natDegree := by
  obtain ⟨hA_ne, hB_ne⟩ : A ≠ 0 ∧ B ≠ 0 := by simpa [hy] using y.charpoly_monic.ne_zero
  have hA_pos : 0 < A.natDegree := natDegree_pos_iff_degree_pos.2 <|
    degree_pos_of_ne_zero_of_nonunit hA_ne hA
  have hB_pos : 0 < B.natDegree := natDegree_pos_iff_degree_pos.2 <|
    degree_pos_of_ne_zero_of_nonunit hB_ne hB
  have h_sum : A.natDegree + B.natDegree = (Finset.univ : Finset n).card := by
    rw [← natDegree_mul hA_ne hB_ne, ← hy, charpoly_natDegree_eq_dim, Finset.card_univ]
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (Nat.le.intro h_sum)
  exact ⟨T, by grind, by grind, hT⟩

end Projector

/-! ### Step 1: the block diagonal elements form a slice -/

section Topology

variable {n F : Type} [Fintype n] [DecidableEq n]

/-- Over a Hausdorff topological ring the matrices with a given characteristic polynomial form a
closed set. -/
lemma isClosed_setOf_charpoly_eq [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    (P : F[X]) : IsClosed {M : Matrix n n F | M.charpoly = P} := by
  -- Each coefficient of the characteristic polynomial is a polynomial in the entries.
  have h_eval (i : ℕ) (M : Matrix n n F) :
      MvPolynomial.eval (fun p : n × n ↦ M p.1 p.2) ((charpoly.univ F n).coeff i) =
        M.charpoly.coeff i :=
    charpoly.univ_coeff_eval₂Hom n (RingHom.id F) (fun p : n × n ↦ M p.1 p.2) i
  have h_coeff (i : ℕ) : Continuous fun M : Matrix n n F ↦ M.charpoly.coeff i :=
    ((MvPolynomial.continuous_eval _).comp (by fun_prop)).congr (h_eval i)
  simp only [Polynomial.ext_iff, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_eq (h_coeff i) continuous_const

variable [NormedField F]

open scoped _root_.Matrix.Norms.Operator in
/-- Over a complete normed field `GL_n` is open in the space of matrices. -/
lemma isOpenEmbedding_coe_generalLinearGroup [CompleteSpace F] :
    IsOpenEmbedding fun g : GL n F ↦ g.1 := by
  -- `Units.isOpenEmbedding_val` asks for completeness in the uniform structure of the norm.
  let _ : UniformSpace (Matrix n n F) := PseudoMetricSpace.toUniformSpace
  have : CompleteSpace (Matrix n n F) := Pi.complete _
  exact Units.isOpenEmbedding_val

/-- Over a complete normed field, let the idempotent matrices `e y` tend to the idempotent `e₀`
along a filter, and let `O` be a neighbourhood of `1` in `GL_n(F)`. Then eventually `e y` is
`g e₀ g⁻¹` for some `g ∈ O`. -/
lemma eventually_exists_semiconjBy_of_isIdempotentElem [CompleteSpace F] {Y : Type} {l : Filter Y}
    {e : Y → Matrix n n F} {e₀ : Matrix n n F} (h_lim : Tendsto e l (𝓝 e₀))
    (h_idem₀ : IsIdempotentElem e₀) (h_idem : ∀ᶠ y : Y in l, IsIdempotentElem (e y))
    {O : Set (GL n F)} (hO : O ∈ 𝓝 (1 : GL n F)) :
    ∀ᶠ y : Y in l, ∃ g ∈ O, SemiconjBy g.1 e₀ (e y) := by
  -- The matrix `e e₀ + (1 - e) (1 - e₀)` intertwines `e₀` and `e`, and tends to `1` as `e → e₀`.
  have h_tendsto : Tendsto (fun y : Y ↦ e y * e₀ + (1 - e y) * (1 - e₀)) l (𝓝 (1 : GL n F).1) := by
    simpa [h_idem₀.eq, h_idem₀.one_sub.eq] using
      (h_lim.mul_const e₀).add ((h_lim.const_sub 1).mul_const (1 - e₀))
  filter_upwards [h_idem, h_tendsto.eventually
    (isOpenEmbedding_coe_generalLinearGroup.image_mem_nhds.2 hO)] with y hy ⟨g, hg, hg_val⟩
  refine ⟨g, hg, ?_⟩
  calc g.1 * e₀ = e y * e₀ := by
        simp [hg_val, add_mul, mul_assoc, h_idem₀.eq, h_idem₀.one_sub_mul_self]
    _ = e y * g.1 := by simp [hg_val, mul_add, ← mul_assoc, hy.eq, hy.mul_one_sub_self]

end Topology

section Place

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E} (hw : w.IsSplit)

open _root_.GRHReadable.New.TestFunction

lemma atSplitContinuous_apply (g : GL n (LocField w)) :
  atSplitContinuous hw g = ofSplitPlace hw g := rfl

/-- Let `y_w` be the component of `y` at the split place `w`. If `a⁻¹ y_w a = y_w b` in
`GL_n(E_w)`, then `a⁻¹ y a = y b` with `a` and `b` embedded at `w` (by `ofSplitPlace`). -/
lemma ofSplitPlace_conj_eq_mul {y : Gf E n} {a b : GL n (LocField w)}
    (h_semiconj : SemiconjBy a (y.atPlace w * b) (y.atPlace w)) :
    (ofSplitPlace hw a)⁻¹ * y * ofSplitPlace hw a = y * ofSplitPlace hw b := by
  set g : GL n (LocField w) := y.atPlace w with hg
  set c : Gf E n := y * (ofSplitPlace hw g)⁻¹ with hc
  have hc_trivial : c ∈ Gf.trivialOn n {w} :=
    Gf.mem_trivialOn.2 <| by simp [hc, hg, atPlace_ofSplitPlace]
  have h_comm : Commute (ofSplitPlace hw a⁻¹) c :=
    Gf.commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn hw a⁻¹) hc_trivial
  have hy : y = c * ofSplitPlace hw g := (inv_mul_cancel_right y _).symm
  calc (ofSplitPlace hw a)⁻¹ * y * ofSplitPlace hw a = c * ofSplitPlace hw (a⁻¹ * (g * a)) := by
        rw [hy, ← map_inv, ← mul_assoc, h_comm.eq, map_mul, map_mul, mul_assoc, mul_assoc]
    _ = y * ofSplitPlace hw b := by
        rw [← h_semiconj.eq, inv_mul_cancel_left, map_mul, ← mul_assoc, ← hy]

/-- An element lies in `charpolyLocus n P` exactly if its component at `w` has the characteristic
polynomial `P`. -/
lemma mem_charpolyLocus {P : (LocField w)[X]} {y : Gf E n} :
    y ∈ charpolyLocus n P ↔ (y.atPlace w : Matrix n n (LocField w)).charpoly = P :=
  Iff.rfl

/-- For `g` embedded at `w` and a polynomial `p`, the matrix `g` conjugates `p((g⁻¹ x g)_w)` to
`p(x_w)`. -/
lemma semiconjBy_aeval_atPlace_conj (g : GL n (LocField w)) (x : Gf E n) (p : (LocField w)[X]) :
    SemiconjBy g.1 (aeval (((ofSplitPlace hw g)⁻¹ * x * ofSplitPlace hw g).atPlace w).1 p)
      (aeval (x.atPlace w).1 p) :=
  aeval_semiconj (by simp [atPlace_ofSplitPlace, ← mul_assoc]) p

/-- The conjugate `g⁻¹ x g` has characteristic polynomial `P` and `p`-value `ε` at `w` exactly if
`x` has characteristic polynomial `P` at `w` and `p(x_w) = g ε g⁻¹`. -/
lemma conj_mem_blockLocus_iff {P p : (LocField w)[X]} {ε : Matrix n n (LocField w)}
    {g : GL n (LocField w)} {x : Gf E n} :
    (ofSplitPlace hw g)⁻¹ * x * ofSplitPlace hw g ∈ blockLocus n P p ε ↔
      x ∈ charpolyLocus n P ∧ SemiconjBy g.1 ε (aeval (x.atPlace w).1 p) := by
  refine and_congr ?_ ?_
  · simp [mem_charpolyLocus, atPlace_ofSplitPlace, charpoly_units_conj']
  · rw [SemiconjBy, ← (semiconjBy_aeval_atPlace_conj hw g x p).eq, Units.mul_right_inj, eq_comm]

lemma continuous_aeval_atPlace (p : (LocField w)[X]) :
    Continuous fun y : Gf E n ↦ aeval (y.atPlace w).1 p :=
  p.continuous_aeval.comp (Units.continuous_val.comp (Gf.continuous_atPlace w))

variable {A B u v : (LocField w)[X]}

/-- Let `u A + v B = 1` and `|T| = deg A`. The projection onto the kernel of `A(y_w)` is the fixed
polynomial `v B` in `y_w`, so the block diagonal elements form a slice of the set of elements with
characteristic polynomial `A B`, for the block diagonal group. -/
lemma isSlice_blockLocus (huv : u * A + v * B = 1) {T : Finset n} (hT : T.card = A.natDegree) :
    IsSlice (atSplitContinuous hw) (blockDiagonalGroup (coordProjector T)) (charpolyLocus n (A * B))
      (blockLocus n (A * B) (v * B) (coordProjector T)) where
  isClosed_subgroup := isClosed_eq (by fun_prop) (by fun_prop)
  isClosed := (isClosed_setOf_charpoly_eq (A * B)).preimage
    (Units.continuous_val.comp (Gf.continuous_atPlace w))
  mem_iff x := by
    refine ⟨fun hx ↦ ?_, fun ⟨g, hg⟩ ↦ ((conj_mem_blockLocus_iff hw).1 hg).1⟩
    obtain ⟨g, -, hg⟩ := exists_mem_iwasawaSet_semiconjBy
      (isValuationPair_valuationSubring (LocInt w)) (isIdempotentElem_aeval_of_charpoly_eq huv hx)
      (hT.trans (rank_aeval_eq_natDegree huv hx).symm)
    exact ⟨g, (conj_mem_blockLocus_iff hw).2 ⟨hx, hg⟩⟩
  conj_mem_iff y hy g := by
    rw [atSplitContinuous_apply, conj_mem_blockLocus_iff, hy.2, and_iff_right hy.1,
      mem_blockDiagonalGroup, SemiconjBy]
  eventually_exists_conj_mem O hO y hy := by
    have h_lim : Tendsto (fun x : Gf E n ↦ aeval (x.atPlace w).1 (v * B))
        (𝓝[charpolyLocus n (A * B)] y) (𝓝 (coordProjector T)) :=
      (continuous_aeval_atPlace (v * B)).continuousWithinAt.tendsto.mono_right (by rw [hy.2])
    have h_idem : ∀ᶠ x : Gf E n in 𝓝[charpolyLocus n (A * B)] y,
        IsIdempotentElem (aeval (x.atPlace w).1 (v * B)) :=
      eventually_mem_nhdsWithin.mono fun x hx ↦ isIdempotentElem_aeval_of_charpoly_eq huv hx
    filter_upwards [eventually_mem_nhdsWithin, eventually_exists_semiconjBy_of_isIdempotentElem
      h_lim (isIdempotentElem_coordProjector T) h_idem hO] with x hx ⟨g, hg, hg_semiconj⟩
    exact ⟨g, hg, (conj_mem_blockLocus_iff hw).2 ⟨hx, hg_semiconj⟩⟩

/-! ### Step 3: the choice of the function `Ψ` -/

/-- For a compact open subset `V` of `GL_n(E_w)`, the function `(g, y) ↦ φ (g y g⁻¹)` on
`V × Gf E n`, extended by zero, is a test function. -/
lemma exists_testFunction_eq_indicator_of_isCompact {V : Set (GL n (LocField w))}
    (hV_open : IsOpen V) (hV_compact : IsCompact V) (φ : TestFunction (Gf E n)) :
    ∃ Ψ : TestFunction (GL n (LocField w) × Gf E n), ∀ (g : GL n (LocField w)) (y : Gf E n),
      Ψ.1 (g, y) = V.indicator 1 g * φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹) := by
  obtain ⟨hφ_const, hφ_compact, -⟩ := φ.2
  have h_cont : Continuous (ofSplitPlace (n := n) hw) := continuous_ofSplitPlace hw
  have hV_const : IsLocallyConstant (V.indicator (1 : GL n (LocField w) → ℂ)) :=
    (LocallyConstant.indicator 1 ⟨hV_compact.isClosed, hV_open⟩).isLocallyConstant
  have h_shear : Continuous fun z : GL n (LocField w) × Gf E n ↦
      (z.1, (ofSplitPlace hw z.1)⁻¹ * z.2 * ofSplitPlace hw z.1) := by fun_prop
  refine ⟨⟨fun z ↦ V.indicator 1 z.1 * φ.1 (ofSplitPlace hw z.1 * z.2 * (ofSplitPlace hw z.1)⁻¹),
    (hV_const.comp_continuous continuous_fst).mul (hφ_const.comp_continuous (by fun_prop)),
    .of_support_subset_isCompact ((hV_compact.prod hφ_compact).image h_shear) fun z hz ↦ ?_,
    Set.subset_univ _⟩, fun _ _ ↦ rfl⟩
  exact ⟨(z.1, ofSplitPlace hw z.1 * z.2 * (ofSplitPlace hw z.1)⁻¹),
    ⟨Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩, by simp [mul_assoc]⟩

/-- Let `w` be a split finite place of the CM field `E`, let `ε` be an idempotent matrix over `E_w`,
and let `iwasawaSet hε O_w` be the set `GL_n(O_w) N`, with `N` the unipotent radical of the
parabolic subgroup of `GL_n(E_w)` attached to `ε`. Suppose the test function `φ` on `G_f` is
invariant under conjugation by the images `ofSplitPlace hw k` of all `k ∈ GL_n(O_w)`. Then there is
a test function `Ψ` on `GL_n(E_w) × G_f` such that, for every `y` whose component `y_w` satisfies
`p(y_w) = ε`, `Ψ (g, y) = φ (g y g⁻¹)` when `g ∈ GL_n(O_w) N` and `Ψ (g, y) = 0` otherwise (with `g`
acting through `ofSplitPlace hw`). -/
lemma exists_testFunction_eq_indicator {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε)
    (p : (LocField w)[X]) {φ : TestFunction (Gf E n)}
    (h_inv : ∀ k ∈ localIntGL n w, ∀ x : Gf E n,
      φ.1 (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = φ.1 x) :
    ∃ Ψ : TestFunction (GL n (LocField w) × Gf E n), ∀ y : Gf E n, aeval (y.atPlace w).1 p = ε →
      ∀ g : GL n (LocField w), Ψ.1 (g, y) = (iwasawaSet hε (LocInt w).toSubring).indicator
        (fun g : GL n (LocField w) ↦ φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) g := by
  -- If `g = k r` with `r ∈ N` and `x = r y r⁻¹` lies in the support of `φ`, then `r = ρ x` for a
  -- continuous `ρ`, so `g` lies in a fixed compact open set `V`.
  let ρ (x : Gf E n) : GL n (LocField w) := radicalHom hε (ofAdd (ε - aeval (x.atPlace w).1 p))
  have hρ : Continuous ρ := (continuous_radicalHom hε).comp
    (continuous_ofAdd.comp (continuous_const.sub (continuous_aeval_atPlace p)))
  obtain ⟨-, hφ_compact, -⟩ := φ.2
  let V : Set (GL n (LocField w)) := (localIntGL n w : Set (GL n (LocField w))) * ρ '' tsupport φ.1
  obtain ⟨Ψ, hΨ⟩ := exists_testFunction_eq_indicator_of_isCompact hw (V := V)
    (isOpen_localIntGL w).mul_right ((isCompact_localIntGL w).mul (hφ_compact.isCompact.image hρ)) φ
  refine ⟨Ψ, fun y hy g ↦ ?_⟩
  rw [hΨ]
  by_cases h_zero : φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹) = 0
  · rw [h_zero, mul_zero, Set.indicator_apply_eq_zero.2]
    exact fun _ ↦ h_zero
  by_cases hg : g ∈ iwasawaSet hε (LocInt w).toSubring
  · obtain ⟨k, hk, r, hr, rfl⟩ := hg
    set x : Gf E n := ofSplitPlace hw r * y * (ofSplitPlace hw r)⁻¹ with hx
    have hx_supp : φ.1 x ≠ 0 := by
      rw [← h_inv k hk x]
      simpa [hx, mul_assoc] using h_zero
    have h_semiconj : SemiconjBy r.1 ε (aeval (x.atPlace w).1 p) := by
      simpa [hx, mul_assoc, hy] using semiconjBy_aeval_atPlace_conj hw r x p
    have h_mem : k * r ∈ V :=
      Set.mul_mem_mul hk ⟨x, subset_tsupport _ hx_supp, radicalHom_sub_eq hε hr h_semiconj⟩
    rw [Set.indicator_of_mem h_mem, Set.indicator_of_mem (s := iwasawaSet hε _)
      (Set.mul_mem_mul hk hr), Pi.one_apply, one_mul]
  · have h_subset : V ⊆ iwasawaSet hε (LocInt w).toSubring :=
      Set.mul_subset_mul_left (Set.image_subset_iff.2 fun x _ ↦ ⟨_, rfl⟩)
    simp [hg, Set.notMem_subset h_subset hg]

omit [IsCMField E] in
/-- For every `g`, the set of the block diagonal `h` with `g h` in `GL_n(O_w) N` is a coset of the
integral block diagonal group, so the integral over `h` of a constant `c` on this set is the volume
of the integral block diagonal group times `c`. -/
lemma integral_indicator_iwasawaSet_mul (T : Finset n)
    (ν : Measure (blockDiagonalGroup (coordProjector T : Matrix n n (LocField w))))
    [ν.IsMulLeftInvariant] (g : GL n (LocField w)) (c : ℂ) :
    ∫ h : blockDiagonalGroup (coordProjector T : Matrix n n (LocField w)),
        (iwasawaSet (isIdempotentElem_coordProjector T) (LocInt w).toSubring).indicator (fun _ ↦ c)
          (g * h) ∂ν =
      ν.real ((localIntGL n w).subgroupOf (blockDiagonalGroup (coordProjector T))) • c := by
  obtain ⟨h₀, hh₀, hg⟩ :=
    exists_mul_mem_iwasawaSet (isValuationPair_valuationSubring (LocInt w)) T g
  have h_int : (coordProjector T : Matrix n n (LocField w)) ∈ (LocInt w).toSubring.matrix :=
    fun i j ↦ by by_cases h : i = j <;> simp [coordProjector, h, apply_ite]
  rw [← integral_mul_left_eq_self _ (⟨h₀, hh₀⟩ : blockDiagonalGroup (coordProjector T)),
    ← integral_indicator_const c (Subgroup.subgroupOf_isOpen _ _
      (isOpen_localIntGL w)).measurableSet]
  classical
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simp [Set.indicator_apply, ← mul_assoc, mul_mem_iwasawaSet_iff _ h_int hg h.2,
    Subgroup.mem_subgroupOf]

/-- Let `Ψ (g, y)` be `φ (g y g⁻¹)` for `g` in `GL_n(O_w) N` and `0` otherwise, for all `y` with
`p(y_w)` the coordinate projector of `T`. Then `φ` times the volume of the integral block diagonal
group is an image of `Ψ`, the integral of `Ψ` over the orbits of the block diagonal group. -/
lemma isImage_blockLocus_smul {T : Finset n} {P p : (LocField w)[X]}
    (ν : Measure (blockDiagonalGroup (coordProjector T : Matrix n n (LocField w))))
    [ν.IsMulLeftInvariant] {φ : TestFunction (Gf E n)}
    {Ψ : TestFunction (GL n (LocField w) × Gf E n)}
    (hΨ : ∀ y : Gf E n, aeval (y.atPlace w).1 p = coordProjector T → ∀ g : GL n (LocField w),
      Ψ.1 (g, y) = (iwasawaSet (isIdempotentElem_coordProjector T) (LocInt w).toSubring).indicator
        (fun g : GL n (LocField w) ↦ φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) g) :
    IsImage (atSplitContinuous hw) ν (blockLocus n P p (coordProjector T)) Ψ
      ((ν.real ((localIntGL n w).subgroupOf (blockDiagonalGroup (coordProjector T))) : ℂ) • φ) := by
  intro g y hy
  rw [Submodule.coe_smul, Pi.smul_apply, Complex.coe_smul,
    ← integral_indicator_iwasawaSet_mul T ν g]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  have h_mem : (ofSplitPlace hw h)⁻¹ * y * ofSplitPlace hw h ∈ blockLocus n P p
    (coordProjector T) := by
    rw [conj_mem_blockLocus_iff, hy.2]
    exact ⟨hy.1, h.2⟩
  classical
  simp only [atSplitContinuous_apply, hΨ _ h_mem.2]
  simp [Set.indicator_apply, mul_assoc]

omit [IsCMField E] in
/-- The integral points of a closed subgroup of `GL_n(E_w)` have finite non-zero Haar measure. -/
lemma measureReal_subgroupOf_localIntGL_ne_zero {H : Subgroup (GL n (LocField w))}
    (hH : IsClosed (H : Set (GL n (LocField w)))) (ν : Measure H) [ν.IsHaarMeasure] :
    ν.real ((localIntGL n w).subgroupOf H) ≠ 0 := by
  have h_compact : IsCompact ((localIntGL n w).subgroupOf H : Set H) :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_localIntGL w)
  rw [measureReal_ne_zero_iff h_compact.measure_ne_top]
  exact (Subgroup.subgroupOf_isOpen _ _ (isOpen_localIntGL w)).measure_ne_zero ν ⟨1, one_mem _⟩

omit [IsCMField E] in
/-- Haar measure on `GL_n(E_w)` is invariant under right translation by the radical of an
idempotent. -/
lemma map_mul_right_eq_self_of_mem_range_radicalHom (μ : Measure (GL n (LocField w)))
    [μ.IsHaarMeasure] [μ.InnerRegular]
    {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε) {m : GL n (LocField w)}
    (hm : m ∈ (radicalHom hε).range) : μ.map (· * m) = μ := by
  -- As `m` is conjugate to `m ^ 2`, the value `Δ` of the modular character has `Δ = Δ ^ 2`.
  have h_sq : Measure.modularCharacter m =
      Measure.modularCharacter m * Measure.modularCharacter m := by
    simpa using Measure.modularCharacter.map_isConj (isConj_mul_self_of_mem_range_radicalHom hε hm)
  have h_one : Measure.modularCharacterFun m = 1 :=
    (left_eq_mul₀ (Measure.modularCharacterFun_pos m).ne').1 h_sq
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul, h_one, one_smul]

/-- If `p(y_w)` is the idempotent `ε`, the conjugates of `y` under the radical `N` of `ε` fill the
coset `y N`. -/
lemma exists_conj_eq_mul_radicalHom {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε)
    {p : (LocField w)[X]} {y : Gf E n} (hy : aeval (y.atPlace w).1 p = ε)
    (Z : Multiplicative (Matrix n n (LocField w))) :
    ∃ m ∈ (radicalHom hε).range,
      ofSplitPlace hw m * y * (ofSplitPlace hw m)⁻¹ = y * ofSplitPlace hw (radicalHom hε Z) := by
  set x : GL n (LocField w) := y.atPlace w * radicalHom hε Z with hx
  have h_semiconj : SemiconjBy
      (radicalHom hε (ofAdd (aeval x.1 p - aeval (y.atPlace w).1 p))) x (y.atPlace w) :=
    semiconjBy_radicalHom_aeval_sub hε (by rw [hy, hε.eq]) (by rw [hy, hε.eq]) 1 Z (by simp [hx])
  exact ⟨_, inv_mem ⟨_, rfl⟩, by rw [map_inv, inv_inv, ofSplitPlace_conj_eq_mul hw h_semiconj]⟩

/-- Let `φ` be invariant under conjugation by `GL_n(O_w)`, let its right translates by the elements
`radicalHom hε (κ i)` of the radical `N` of `ε`, embedded at `w`, have sum zero, and let `m i ∈ N`
conjugate `y` to the translate of `y` by the same element. Then the right translates by the `m i` of
the function `g ↦ φ (g y g⁻¹)` on `GL_n(O_w) N`, extended by zero, have sum zero. -/
lemma sum_indicator_iwasawaSet_mul_eq_zero {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε)
    {ι : Type} [Fintype ι] {κ : ι → Multiplicative (Matrix n n (LocField w))} {φ : Gf E n → ℂ}
    (h_inv : ∀ k ∈ localIntGL n w, ∀ x : Gf E n,
      φ (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = φ x)
    (h_sum : ∀ x : Gf E n, ∑ i : ι, φ (x * ofSplitPlace hw (radicalHom hε (κ i))) = 0)
    {y : Gf E n} {m : ι → GL n (LocField w)} (hm : ∀ i : ι, m i ∈ (radicalHom hε).range)
    (h_conj : ∀ i : ι,
      ofSplitPlace hw (m i) * y * (ofSplitPlace hw (m i))⁻¹ = y * ofSplitPlace hw
        (radicalHom hε (κ i)))
    (g : GL n (LocField w)) :
    ∑ i : ι, (iwasawaSet hε (LocInt w).toSubring).indicator
      (fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) (g * m i) =
        0 := by
  by_cases hg : g ∈ iwasawaSet hε (LocInt w).toSubring
  · -- For `g = k u`, put `ν i = radicalHom hε (κ i)`. The value at `g * m i` is `φ (u y u⁻¹ ν i)`,
    -- since `N` is commutative.
    simp only [Set.indicator_of_mem ((mul_radical_mem_iwasawaSet_iff hε (hm _)).2 hg)]
    obtain ⟨k, hk, _, ⟨Y, rfl⟩, rfl⟩ := hg
    set u : GL n (LocField w) := radicalHom hε Y
    rw [← h_sum (ofSplitPlace hw u * y * (ofSplitPlace hw u)⁻¹)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_comm : Commute (ofSplitPlace hw (radicalHom hε (κ i))) (ofSplitPlace hw u)⁻¹ :=
      (((Commute.all (κ i) Y).map (radicalHom hε)).map (ofSplitPlace hw)).inv_right
    calc φ (ofSplitPlace hw (k * u * m i) * y * (ofSplitPlace hw (k * u * m i))⁻¹)
        = φ (ofSplitPlace hw k * (ofSplitPlace hw u *
          (ofSplitPlace hw (m i) * y * (ofSplitPlace hw (m i))⁻¹) *
            (ofSplitPlace hw u)⁻¹) * (ofSplitPlace hw k)⁻¹) := by
          simp only [map_mul, _root_.mul_inv_rev, mul_assoc]
      _ = φ (ofSplitPlace hw u * (y * ofSplitPlace hw (radicalHom hε (κ i))) *
        (ofSplitPlace hw u)⁻¹) := by
          rw [h_inv k hk, h_conj]
      _ = φ (ofSplitPlace hw u * y * (ofSplitPlace hw u)⁻¹ * ofSplitPlace hw
        (radicalHom hε (κ i))) := by
          simp only [mul_assoc, h_comm.eq]
  · simp [mul_radical_mem_iwasawaSet_iff hε (hm _), hg]

/-- Let `φ` be invariant under conjugation by `GL_n(O_w)`, let its right translates by a non-empty
finite family in the radical `N` of `ε` have sum zero, and let `p(y_w) = ε`. Then the integral of
`φ (g y g⁻¹)` over `g ∈ GL_n(O_w) N` vanishes, if it converges. -/
lemma integral_indicator_iwasawaSet_eq_zero (μ : Measure (GL n (LocField w))) [μ.IsHaarMeasure]
    [μ.InnerRegular] {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε) {p : (LocField w)[X]}
    {ι : Type} [Fintype ι] [Nonempty ι] {κ : ι → Multiplicative (Matrix n n (LocField w))}
    {φ : Gf E n → ℂ}
    (h_inv : ∀ k ∈ localIntGL n w, ∀ x : Gf E n,
      φ (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = φ x)
    (h_sum : ∀ x : Gf E n, ∑ i : ι, φ (x * ofSplitPlace hw (radicalHom hε (κ i))) = 0)
    {y : Gf E n} (hy : aeval (y.atPlace w).1 p = ε)
    (h_int : Integrable ((iwasawaSet hε (LocInt w).toSubring).indicator
      fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) μ) :
    ∫ g : GL n (LocField w), (iwasawaSet hε (LocInt w).toSubring).indicator
      (fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) g ∂μ = 0 := by
  -- Right translates of the integrand `F` by elements `m i` of `N` add up to zero, and each of them
  -- has the integral of `F`.
  have h_fill (i : ι) : ∃ m ∈ (radicalHom hε).range,
      ofSplitPlace hw m * y * (ofSplitPlace hw m)⁻¹ = y * ofSplitPlace hw (radicalHom hε (κ i)) :=
    exists_conj_eq_mul_radicalHom hw hε hy (κ i)
  choose m hm h_conj using h_fill
  set F : GL n (LocField w) → ℂ := (iwasawaSet hε (LocInt w).toSubring).indicator
    fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)
  have h_translate (g : GL n (LocField w)) : ∑ i : ι, F (g * m i) = 0 :=
    sum_indicator_iwasawaSet_mul_eq_zero hw hε h_inv h_sum hm h_conj g
  have h_preserving (i : ι) : MeasurePreserving (fun g : GL n (LocField w) ↦ g * m i) μ μ :=
    ⟨measurable_mul_const _, map_mul_right_eq_self_of_mem_range_radicalHom μ hε (hm i)⟩
  have h_integral (i : ι) : ∫ g, F (g * m i) ∂μ = ∫ g, F g ∂μ :=
    (h_preserving i).integral_comp (measurableEmbedding_mulRight (m i)) F
  have h_card : (Fintype.card ι : ℂ) * ∫ g, F g ∂μ = 0 :=
    calc _ = ∑ i : ι, ∫ g, F (g * m i) ∂μ := by simp [h_integral]
      _ = ∫ g, ∑ i : ι, F (g * m i) ∂μ :=
        (integral_finsetSum _ fun i _ ↦ (h_preserving i).integrable_comp_of_integrable h_int).symm
      _ = 0 := by simp [h_translate]
  simpa using h_card

/-! ### The three steps together -/

/-- **Coprime factors.** Let `A, B` be coprime non-units of `E_w[X]` for a split place `w`, and let
`I` be a linear form on the test functions on the finite adelic group `Gf E n` that is invariant
under conjugation (`translate (g, g) f` is `x ↦ f (g⁻¹ x g)`) and depends only on the restriction to
the set of elements with characteristic polynomial `A B` at `w`. Then `I` kills every `φ` that is
cuspidal at `w`, that is, whose sums of translates over the unipotent radicals of the proper
coordinate parabolic subgroups over the residue field at `w` vanish. -/
theorem eq_zero_of_coprime_factors (hAB : IsCoprime A B) (hA : ¬IsUnit A) (hB : ¬IsUnit B)
    (I : TestFunction (Gf E n) →ₗ[ℂ] ℂ)
    (h_conj : ∀ (g : Gf E n) (f : TestFunction (Gf E n)), I (translate (g, g) f) = I f)
    (h_supp : ∀ f : TestFunction (Gf E n),
      (∀ y : Gf E n, (y.atPlace w).1.charpoly = A * B → f.1 y = 0) → I f = 0)
    {φ : TestFunction (Gf E n)} (hφ : IsCuspidalAt hw φ) : I φ = 0 := by
  obtain ⟨u, v, huv⟩ := hAB
  have hI : IsInvariantDistribution (atSplitContinuous hw) (charpolyLocus n (A * B)) I :=
    { map_conjugate := fun g ↦ h_conj (ofSplitPlace hw g), eq_zero := h_supp }
  obtain h_empty | ⟨y₀, hy₀⟩ := (charpolyLocus n (A * B)).eq_empty_or_nonempty
  · exact hI.eq_zero φ (by simp [h_empty])
  obtain ⟨T, hT_empty, hT_univ, hT_card⟩ := exists_finset_card_eq_natDegree hA hB hy₀
  obtain ⟨ι, _, _, κ, hκ⟩ := hφ.exists_sum_translate_eq_zero hT_empty hT_univ
  -- Replace `φ` by the mean `ψ` of its conjugates under `GL_n(O_w)`.
  set ψ : TestFunction (Gf E n) := compactMean (conjugate (atSplitContinuous hw)) (localIntGL n w) φ
  have h_inv (k : GL n (LocField w)) (hk : k ∈ localIntGL n w) (x : Gf E n) :
      ψ.1 (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = ψ.1 x := by
    have h_fixed : conjugate (atSplitContinuous hw) k⁻¹ ψ = ψ := apply_compactMean (inv_mem hk) φ
    simpa [conjugate_apply, atSplitContinuous_apply] using congrFun (congrArg Subtype.val h_fixed) x
  have h_sum (x : Gf E n) :
      ∑ i : ι, ψ.1 (x * ofSplitPlace hw (radicalHom (isIdempotentElem_coordProjector T) (κ i))) =
        0 :=
    sum_compactMean_conjugate_eq_zero (j := atSplitContinuous hw) hκ x
  -- Step 1: the block diagonal elements `X` form a slice for the block diagonal group `H`.
  let H : Subgroup (GL n (LocField w)) := blockDiagonalGroup (coordProjector T)
  let X : Set (Gf E n) := blockLocus n (A * B) (v * B) (coordProjector T)
  have h_slice : IsSlice (atSplitContinuous hw) H (charpolyLocus n (A * B)) X :=
    isSlice_blockLocus hw huv hT_card
  have : LocallyCompactSpace H := h_slice.isClosed_subgroup.locallyCompactSpace
  -- Step 3: a non-zero multiple of `ψ` is the image of a function `Ψ`, equal to `ψ (g y g⁻¹)` on
  -- `GL_n(O_w) N × X` and to `0` on the rest of `GL_n(E_w) × X`, whose integrals over `g` vanish.
  obtain ⟨Ψ, hΨ⟩ := exists_testFunction_eq_indicator hw (isIdempotentElem_coordProjector T) (v * B)
    h_inv
  let vol : ℝ := (Measure.haar : Measure H).real ((localIntGL n w).subgroupOf H)
  have h_vol : vol ≠ 0 := measureReal_subgroupOf_localIntGL_ne_zero h_slice.isClosed_subgroup _
  have h_image : IsImage (atSplitContinuous hw) (Measure.haar : Measure H) X Ψ ((vol : ℂ) • ψ) :=
    isImage_blockLocus_smul hw Measure.haar hΨ
  have h_integral (y : Gf E n) (hy : y ∈ X) :
      ∫ g : GL n (LocField w), Ψ.1 (g, y) ∂Measure.haar = 0 := by
    simp only [hΨ y hy.2]
    exact integral_indicator_iwasawaSet_eq_zero hw _ _ h_inv h_sum hy.2
      (by simpa only [hΨ y hy.2] using integrable_prodMk_left Ψ Measure.haar y)
  -- Step 2: `I` kills the image of `Ψ`.
  have h_zero : I ((vol : ℂ) • ψ) = 0 :=
    hI.eq_zero_of_isImage h_slice (isOpen_localIntGL w) (isCompact_localIntGL w) Measure.haar
      h_integral h_image
  rw [map_smul, hI.map_compactMean] at h_zero
  simpa [h_vol] using h_zero

end Place

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.ReduciblePolynomials
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The geometric side, polynomial by polynomial

The geometric side of the trace formula is the integral over `x ∈ [G]` of the sum of the values
of `k ⊗ φ` at `x⁻¹ γ x`, over the rational points `γ`. For a cusp kernel `k` of large enough order
it is the sum of the parts given by the characteristic polynomials `R` of the `γ`. If moreover `φ`
is cuspidal at one split place and, on its support, `0` is a simple root of the characteristic
polynomial modulo a place `w'`, then the part of an `R` that is not irreducible is `0`.

Notions from other files:
* `Space E n s`: a hermitian space `V` over `E`, with a matrix `V.J` and an adelic point;
  `U V.J` is its group of rational points and `V.ratEmbed` maps that group into `G E s`.
* `G E s`: the adelic unitary group, with factors `GInf E s` at the infinite places and `Gf E n`
  at the finite ones; `V.Γ` is the image of `U V.J` in it and `V.quotMeasure` computes integrals
  over the quotient `[G] = V.Γ \ G E s`.
* `V.polyTerm k φ S γ x`: the value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of
  `γ` lies in `S`, and `0` otherwise.
* `IsCuspKernel B k`: the kernel `k` on `GInf E s` is a minimal idempotent for convolution that is
  reproduced by a compactly supported function and decays to order `B`.
* `IsCuspidalAt hw φ`: at the split place `w` the sums of the translates of `φ` over the unipotent
  radicals of the proper parabolic subgroups over the residue field vanish.

Part of a known result: Comparison of simple trace formulas for unitary groups that differ only at
real places. See `Lib.Adelic.TraceFormula.TraceComparison`.
-/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Filter _root_.Topology

noncomputable section

namespace New

/-- A monic polynomial that is neither irreducible nor a proper power is a product of two coprime
polynomials of positive degree. -/
lemma exists_isCoprime_mul_of_not_irreducible {F : Type} [Field F] {R : F[X]} (h_monic : R.Monic)
    (h_red : ¬Irreducible R) (h_pow : ∀ (Q : F[X]) (j : ℕ), 1 < j → R ≠ Q ^ j) :
    ∃ A B : F[X], IsCoprime A B ∧ ¬IsUnit A ∧ ¬IsUnit B ∧ R = A * B := by
  have h_not_unit : ¬IsUnit R := fun h_unit ↦
    h_pow 1 2 one_lt_two (by simp [h_monic.isUnit_iff.1 h_unit])
  -- Split off the largest power of a monic irreducible factor `Q`.
  obtain ⟨Q, hQ_monic, hQ_irred, hQ_dvd⟩ := R.exists_monic_irreducible_factor h_not_unit
  obtain ⟨i, A, h_not_dvd, rfl⟩ : ∃ (i : ℕ) (A : F[X]), ¬Q ∣ A ∧ R = Q ^ i * A :=
    WfDvdMonoid.max_power_factor h_monic.ne_zero hQ_irred
  have hi : i ≠ 0 := fun hi ↦ h_not_dvd (by simpa [hi] using hQ_dvd)
  refine ⟨Q ^ i, A, (hQ_irred.coprime_iff_not_dvd.2 h_not_dvd).pow_left,
    mt (isUnit_pow_iff hi).1 hQ_irred.not_isUnit, fun h_unit ↦ ?_, rfl⟩
  obtain rfl : A = 1 := ((hQ_monic.pow i).of_mul_monic_left h_monic).isUnit_iff.1 h_unit
  obtain rfl | hi_gt : i = 1 ∨ 1 < i := by omega
  · exact h_red (by simpa using hQ_irred)
  · exact h_pow Q i hi_gt (mul_one _)

namespace Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s) {B : ℕ} {k : GInf E s → ℂ}

/-- Let `γ` be a rational point of the space `V`, embedded by `V.ratEmbed` in the adelic group, and
`x` an adelic point. At a finite place `w`, the characteristic polynomial of the component of
`x⁻¹ γ x` is the image over the completion `LocField w` of the characteristic polynomial of `γ`. -/
lemma charpoly_atPlace_conj_ratEmbed (w : FinPlace E) (γ : U V.J) (x : G E s) :
    ((x⁻¹ * V.ratEmbed γ * x).2.atPlace w).1.charpoly
      = (γ : Matrix n n E).charpoly.map (algebraMap E (LocField w)) := by
  set y : Gf E n := (x⁻¹ * V.ratEmbed γ * x).2
  -- Over the finite adeles, `y` is conjugate to the image of `γ`.
  set z : GL n (𝔸f E) := V.xFin * x.2
  have h_conj : (y : GL n (𝔸f E)) =
      z⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ.1 * z := by
    change (x.2 : GL n (𝔸f E))⁻¹ * V.embFin γ * x.2 = _
    simp [z, coe_embFin, mul_assoc]
  calc _ = (y : Matrix n n (𝔸f E)).charpoly.map (evalAt w) := charpoly_map _ _
    _ = ((γ : Matrix n n E).map (algebraMap E (𝔸f E))).charpoly.map (evalAt w) := by
      rw [h_conj, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj']
      rfl
    _ = (γ : Matrix n n E).charpoly.map (algebraMap E (LocField w)) := by
      rw [charpoly_map, Polynomial.map_map]
      rfl

/-- For a set `S` of polynomials, the sum of `V.polyTerm k φ S γ x` over the rational points `γ`,
that is, of the values of `k ⊗ φ` at `x⁻¹ γ x` for the `γ` with characteristic polynomial in `S`,
does not change when `x` is multiplied on the left by a rational point `δ`. -/
lemma tsum_polyTerm_ratEmbed_mul (φ : Gf E n → ℂ) (S : Set E[X]) (δ : U V.J) (x : G E s) :
    ∑' γ : U V.J, V.polyTerm k φ S γ (V.ratEmbed δ * x) = ∑' γ : U V.J, V.polyTerm k φ S γ x := by
  rw [← (MulAut.conj δ).toEquiv.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  have h_charpoly : ((δ * γ * δ⁻¹ : U V.J) : Matrix n n E).charpoly =
      (γ : Matrix n n E).charpoly := by
    simp
  have h_point : (V.ratEmbed δ * x)⁻¹ * V.ratEmbed (δ * γ * δ⁻¹) * (V.ratEmbed δ * x)
      = x⁻¹ * V.ratEmbed γ * x := by simp [mul_assoc]
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, kernelTerm,
    h_charpoly, h_point]

variable [Nonempty n]

/-- The value of the linear form `geometricSide` at `φ`, as an integral over `[G]`. -/
lemma geometricSide_apply (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (S : Set E[X]) (φ : TestFunction (Gf E n)) : V.geometricSide hB he S φ =
      ∫ x : G E s, ∑' γ : U V.J, V.polyTerm k φ S γ x ∂V.quotMeasure := rfl

/-- Let `k` be a cusp kernel of order `B ≥ 13 * card n ^ 3` and `φ` a test function. For a finite
set `F` of polynomials, the part `geometricSide F` of the geometric side, which is the integral
over `[G]` of the sum of the values of `k ⊗ φ` at `x⁻¹ γ x` over the rational points `γ` with
characteristic polynomial in `F`, is the sum of the parts given by the elements of `F`. -/
lemma geometricSide_coe_finset (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (F : Finset E[X]) (φ : TestFunction (Gf E n)) :
    V.geometricSide hB he F φ = ∑ R ∈ F, V.geometricSide hB he {R} φ := by
  classical
  simp only [geometricSide_apply]
  rw [← integral_finsetSum F fun R _ ↦ V.integrable_tsum_polyTerm hB he φ {R}]
  congr with x
  change ∑' γ : U V.J, V.polyTerm k φ F γ x = ∑ R ∈ F, ∑' γ : U V.J, V.polyTerm k φ {R} γ x
  rw [← Summable.tsum_finsetSum fun R _ ↦ V.summable_polyTerm hB φ he.decay {R} x]
  exact tsum_congr fun γ ↦ by simp [kernelTerm, Set.indicator_apply]

/-- Let `V` be a hermitian space with a point over the CM field `E`, and let `φ` be a test function
on `G_f`. Let `k` be a cusp kernel of order `B ≥ 13 * card n ^ 3` on `G_∞`: a minimal idempotent for
which `‖x‖^(B+1) k(x)` is integrable, `‖x‖^B k(x)` is bounded, and `α ∗ k = k` for some continuous
compactly supported `α`. The geometric side, which is the integral over `[G]` of the sum of the
values of `k ⊗ φ` at `x⁻¹ γ x` over all rational points `γ`, is the convergent sum over the
polynomials `R` of its parts given by the `γ` with characteristic polynomial `R`. -/
theorem hasSum_geometricSide (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (φ : TestFunction (Gf E n)) :
    HasSum (fun R : E[X] ↦ V.geometricSide hB he {R} φ) (V.geometricSide hB he .univ φ) := by
  classical
  -- Let `F` increase through the finite sets of polynomials. The sums over the `γ` with
  -- polynomial in `F` converge at each point and are uniformly bounded.
  have : Countable E[X] := (AddMonoidAlgebra.coeff_injective.comp toFinsupp_injective).countable
  have h_pointwise (x : G E s) :
      Tendsto (fun F : Finset E[X] ↦ ∑' γ : U V.J, V.polyTerm k φ F γ x) atTop
        (𝓝 (∑' γ : U V.J, V.polyTerm k φ .univ γ x)) := by
    refine tendsto_tsum_of_dominated_convergence (V.summable_polyTerm hB φ he.decay .univ x).norm
      (fun γ ↦ tendsto_const_nhds.congr' ?_) (.of_forall fun F γ ↦ ?_)
    · filter_upwards [eventually_finset_mem_atTop (γ : Matrix n n E).charpoly] with F hF
      simp [kernelTerm, hF]
    · -- Each term is dominated by the term for the set of all polynomials.
      simp only [polyTerm, kernelTerm, norm_mul]
      gcongr
      exact norm_indicator_le_of_subset (Set.subset_univ _) 1 _
  obtain ⟨D, hD⟩ := V.exists_norm_tsum_polyTerm_le hB φ he
  have h_limit : Tendsto (fun F : Finset E[X] ↦ V.geometricSide hB he F φ) atTop
      (𝓝 (V.geometricSide hB he .univ φ)) :=
    tendsto_integral_filter_of_norm_le_const
      (.of_forall fun F ↦ (V.integrable_tsum_polyTerm hB he φ F).aestronglyMeasurable)
      ⟨D, .of_forall fun F ↦ .of_forall fun x ↦ hD x F⟩ (.of_forall h_pointwise)
  exact h_limit.congr fun F ↦ V.geometricSide_coe_finset hB he F φ

/-- Let `k` be a cusp kernel of order `B ≥ 13 * card n ^ 3`. Each part `geometricSide S` of the
geometric side, an integral over the quotient of the adelic group by the image `V.Γ` of the rational
points, is invariant under the conjugation `TestFunction.translate (g, g)` of the test function,
`y ↦ φ(g⁻¹ y g)`, by a finite adelic point `g`. The proof is the substitution `x ↦ x * (1, g)`. -/
lemma geometricSide_translate (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (S : Set E[X]) (g : Gf E n) (φ : TestFunction (Gf E n)) :
    V.geometricSide hB he S (TestFunction.translate (g, g) φ) = V.geometricSide hB he S φ := by
  have h_term (γ : U V.J) (x : G E s) :
      V.polyTerm k (TestFunction.translate (g, g) φ) S γ x = V.polyTerm k φ S γ (x * (1, g)) := by
    simp [kernelTerm, TestFunction.translate_apply, mul_assoc]
  have : IsScalarTower V.Γ (G E s) (G E s) := ⟨fun δ x y ↦ mul_assoc δ.1 x y⟩
  have h_inv : ∀ (δ : V.Γ) (x : G E s),
      ∑' γ : U V.J, V.polyTerm k φ S γ (δ • x) = ∑' γ : U V.J, V.polyTerm k φ S γ x := by
    rintro ⟨_, δ₀, rfl⟩ x
    exact V.tsum_polyTerm_ratEmbed_mul φ S δ₀ x
  simp only [geometricSide_apply, h_term]
  exact (identDistrib_orbitMeasure_mul_right (X := G E s) (1, g) h_inv
    (V.measurable_tsum_polyTerm he.continuous.measurable φ S)).integral_eq

/-- For a cusp kernel `k` of order `B ≥ 13 * card n ^ 3`, the part of the geometric side given by
the polynomial `R` (the integral of the sum over the rational points with characteristic polynomial
`R`) is `0` if the test function `φ`, with underlying function `φ.1`, vanishes at all finite adelic
points whose component at the finite place `w` has as characteristic polynomial the image of `R`
over the completion `LocField w`. -/
lemma geometricSide_singleton_eq_zero_of_forall (hB : 13 * Fintype.card n ^ 3 ≤ B)
    (he : IsCuspKernel B k) (w : FinPlace E) {R : E[X]}
    {φ : TestFunction (Gf E n)} (h_zero : ∀ y : Gf E n,
      (y.atPlace w).1.charpoly = R.map (algebraMap E (LocField w)) → φ.1 y = 0) :
    V.geometricSide hB he {R} φ = 0 := by
  have h_term (γ : U V.J) (x : G E s) : V.polyTerm k φ {R} γ x = 0 := by
    by_cases hγ : (γ : Matrix n n E).charpoly = R
    · rw [polyTerm, kernelTerm, h_zero _ (by rw [charpoly_atPlace_conj_ratEmbed, hγ])]
      simp
    · simp [kernelTerm, hγ]
  simp [geometricSide_apply, h_term]

/-- Let `k` be a cusp kernel of order `B ≥ 13 * card n ^ 3`. Let the test function `φ` be cuspidal
at the split place `w` (the sums of its translates over the unipotent radicals of the proper
parabolic subgroups over the residue field vanish), and let each point of the support of `φ` be
integral at `w'` with `0` a simple root of its characteristic polynomial modulo `w'`
(`HasSimpleZero`). If the polynomial `R` is not irreducible, then the part of the geometric side
given by `R`, the integral of the sum over the rational points with characteristic polynomial `R`,
is `0`. -/
theorem geometricSide_singleton_eq_zero (hB : 13 * Fintype.card n ^ 3 ≤ B)
    (hk : IsCuspKernel B k) {w w' : FinPlace E} {hw : w.IsSplit} {φ : TestFunction (Gf E n)}
    (h_cusp : IsCuspidalAt hw φ)
    (h_supp : ∀ g : Gf E n, φ.1 g ≠ 0 → HasSimpleZero (g.atPlace w')) {R : E[X]}
    (hR : ¬Irreducible R) : V.geometricSide hB hk {R} φ = 0 := by
  by_contra h_ne
  -- Some point of the support has the image of `R` as its polynomial at `w'`.
  -- Hence `R` is not a proper power.
  obtain ⟨y, hy_charpoly, hy_ne⟩ : ∃ y : Gf E n,
      (y.atPlace w').1.charpoly = R.map (algebraMap E (LocField w')) ∧ φ.1 y ≠ 0 := by
    by_contra! h_zero
    exact h_ne (V.geometricSide_singleton_eq_zero_of_forall hB hk w' h_zero)
  have h_monic : R.Monic := monic_map_iff.1 <| by
    simpa only [hy_charpoly] using charpoly_monic (y.atPlace w' : Matrix n n (LocField w'))
  have h_pow (Q : E[X]) (j : ℕ) (hj : 1 < j) : R ≠ Q ^ j := fun hQ ↦
    (h_supp y hy_ne).charpoly_ne_pow (Q.map (algebraMap E _)) hj (by simp [hy_charpoly, hQ])
  obtain ⟨A, C, h_coprime, hA, hC, rfl⟩ :=
    exists_isCoprime_mul_of_not_irreducible h_monic hR h_pow
  -- The part of `R = A * C` is an invariant linear form that only sees the fibre of `R` at `w`.
  set f : E →+* LocField w := algebraMap E (LocField w)
  have h_fibre (ψ : TestFunction (Gf E n))
      (h_zero : ∀ y : Gf E n, (y.atPlace w).1.charpoly = A.map f * C.map f → ψ.1 y = 0) :
      V.geometricSide hB hk {A * C} ψ = 0 :=
    V.geometricSide_singleton_eq_zero_of_forall hB hk w (by rwa [Polynomial.map_mul])
  exact h_ne (eq_zero_of_coprime_factors hw (h_coprime.map (mapRingHom f))
    (mt (isUnit_map f).1 hA) (mt (isUnit_map f).1 hC) _ (V.geometricSide_translate hB hk _)
    h_fibre h_cusp)

end Space

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.OrbitalUnfolding
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kernels of levels as forms, and unfolding of orbital integrals

This file shows that the conjugate of the kernel of a level `K` is a form of type `e`. It expands
the kernel of `e ⊗ (a ⋆ 1_K)` in an orthonormal basis of forms. It writes `vol K` times the trace
on forms as the integral over `[G] = Γ \ G` of the kernel on the diagonal. It introduces classes
of pairs (finite frame, rational matrix) and orbital integrals, and it unfolds the term of an
irreducible characteristic polynomial into orbital integrals. It ends with triple kernels, the
rotation of triples and the trace property of this rotation.

## Main definitions and results

* `New.Space.exists_kernel_form`, `New.Space.partialKernel_convIndicator_eq_sum`: the conjugate of
  the kernel of a level `K` is a form, and the kernel of `e ⊗ (a ⋆ 1_K)`, for `a` in the group
  algebra of `G_f`, expands in an orthonormal basis.
* `New.Space.volume_mul_trace_eq`: the volume of the level times the trace on forms is the integral
  over `Γ \ G` of the kernel on the diagonal.
* `New.frameClass`, `New.Space.orbitalIntegral_unfold`: classes of pairs (finite frame, rational
  matrix) index the conjugacy classes of all spaces at once, and for irreducible `R` the term of `R`
  unfolds into orbital integrals.

Notions from other files:
* `New.Space E n s`: a hermitian form `J` over `E` with an adelic frame `x` in which it is `diag s`
  at infinity and `1` at the finite places. `V.ratEmbed` embeds `U(J)(E)` in `G = G_∞ × G_f` with
  image `Γ = V.Γ`, and `V.quotMeasure` integrates over `[G] = Γ \ G`.
* `New.IsCuspKernel B e`: `e` is a minimal convolution idempotent on `G_∞` with moment of order
  `B + 1` and decay of order `B`.
* `V.polyTerm k φ S γ x`: the value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of `γ`
  lies in `S`, and `0` otherwise.
* `V.formRep e`: the action of `G_f` on the forms of type `e`, which are the bounded automorphic
  functions on `G` fixed by `e`; a level `K` is an open subgroup of the standard compact subgroup.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

noncomputable section

/-! ## The kernel of a level is a form -/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype

/-- Let `e` be a cusp kernel of order `B > 8 n ^ 2` on the real group of a space `V` and `K` a
level, that is, an open subgroup of the standard compact subgroup of `G_f`. For fixed `x` there is a
form of type `e` (a bounded automorphic function fixed by `e`) of level `K` whose conjugate is the
kernel `g ↦ ∑_γ (e ⊗ 1_K)(x γ g)`, the sum over the rational points. -/
theorem New.Space.exists_kernel_form {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Nonempty n] {s : n → ℤˣ} (V : Space E n s) {e : GInf E s → ℂ} {B : ℕ} (hB : 8 * card n ^ 2 < B)
    (he : IsCuspKernel B e) (x : G E s) (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    ∃ k : levelSpace (V.formRep e) K, ∀ g : G E s, starRingEnd ℂ (k.val g) =
      ∑' γ : V.Γ, e (x * γ * g).1 * Set.indicator K 1 (x * γ * g).2 := by
  classical
  -- The conjugate is `F g = ∑_γ (e ⊗ 1_K)(g⁻¹ γ x⁻¹)`. The moduli of its terms have a bounded sum,
  -- each term is fixed by `e`, and `F` is left invariant under `V.Γ` and of level `K`.
  let φ : TestFunction (Gf E n) := TestFunction.indicator hK.isOpen hK.isCompact
  let F (g : G E s) : ℂ := V.partialKernel e φ .univ g x⁻¹
  obtain ⟨C, hC, h_bound⟩ := V.exists_tsum_enorm_kernelTerm_le_height hB φ he.decay
  have h_height : 0 < V.height x⁻¹ := V.height_pos x⁻¹
  have he_meas : Measurable e := he.continuous.measurable
  have hF_bdd : IsBoundedMeasurable F :=
    ⟨Measurable.stronglyMeasurable (by fun_prop [partialKernel]), _, fun g ↦
      norm_tsum_le_of_tsum_enorm_le (by positivity) (h_bound .univ g x⁻¹)⟩
  have hF_fix : realConv e F = F :=
    V.realConv_partialKernel φ he.toIsIdempotentKernel fun g ↦ h_bound .univ g x⁻¹
  have hF_rat : V.Γ.FixesLeft F := by
    rintro _ ⟨ν, rfl⟩ g
    exact V.partialKernel_ratEmbed_mul φ (fun _ ↦ .rfl) g x⁻¹
  have hF_level : HasLevel F K := V.hasLevel_partialKernel
    (fun u hu y ↦ by simp [φ, TestFunction.indicator, Set.indicator,
      K.mul_mem_cancel_left (inv_mem hu)]) .univ x⁻¹
  obtain ⟨k, hk⟩ : ∃ k : levelSpace (V.formRep e) K, k.val.val = realConv e F :=
    exists_form_eq_realConv ⟨K, hK.isOpen⟩ hF_bdd hF_rat hF_level he.toIsIdempotentKernel
  refine ⟨k, fun g ↦ ?_⟩
  -- Conjugate term by term and replace `γ` by `γ⁻¹`, using `e y⁻¹ = conj (e y)`.
  have hφ_inv (y : Gf E n) : starRingEnd ℂ (φ.1 y⁻¹) = Set.indicator K 1 y := by
    simp [φ, TestFunction.indicator, Set.indicator, apply_ite (starRingEnd ℂ)]
  have h_term (γ : U V.J) :
      starRingEnd ℂ (V.kernelTerm e φ (Set.univ.indicator 1) g γ⁻¹ x⁻¹) =
        e (x * V.ratEmbed γ * g).1 * Set.indicator K 1 (x * V.ratEmbed γ * g).2 := by
    rw [kernelTerm, show g⁻¹ * V.ratEmbed γ⁻¹ * x⁻¹ = (x * V.ratEmbed γ * g)⁻¹ by simp [mul_assoc],
      Prod.fst_inv, Prod.snd_inv, he.apply_inv, map_mul, map_mul, hφ_inv, Complex.conj_conj,
      Set.indicator_univ, Pi.one_apply, map_one, one_mul]
  let i : U V.J ≃ V.Γ := (MonoidHom.ofInjective V.ratEmbed_injective).toEquiv
  calc starRingEnd ℂ (k.val g) = starRingEnd ℂ (F g) := by rw [← hF_fix, ← hk]
    _ = starRingEnd ℂ (∑' γ : U V.J, V.kernelTerm e φ (Set.univ.indicator 1) g γ⁻¹ x⁻¹) :=
        congrArg _ ((Equiv.inv (U V.J)).tsum_eq fun γ ↦ V.kernelTerm e φ _ g γ x⁻¹).symm
    _ = ∑' γ : V.Γ, e (x * γ * g).1 * Set.indicator K 1 (x * γ * g).2 := by
        rw [Complex.conj_tsum, ← i.tsum_eq]
        exact tsum_congr h_term

/-! ## Orbital integrals and the comparison of traces -/

open _root_.NumberField _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Module _root_.Matrix.Module _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Complex _root_.MulAction _root_.GRHReadable.New.Variety _root_.GRHReadable.Finset _root_.Finset _root_.Equiv _root_.Real _root_.ConjAct _root_.ENNReal
open scoped _root_.Matrix.Norms.L2Operator _root_.InnerProductSpace _root_.ComplexOrder

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Two pairs of a finite adelic frame and a rational matrix have the same class if and only if a
rational matrix `z` carries the coset `x' G_f` to `x G_f` and conjugates `y'` to `y`; here `G_f` is
the unitary group of the identity over the finite adeles. -/
lemma frameClass_eq_iff {x x' : GL n (𝔸f E)} {y y' : GL n E} :
    frameClass (x, y) = frameClass (x', y') ↔
      ∃ z : GL n E, x⁻¹ * toFinGL z * x' ∈ U 1 ∧ z * y' * z⁻¹ = y := by
  refine Quotient.eq.trans (exists_congr fun z ↦ ?_)
  -- Write out the action of `z` on a marked triple and compare the components.
  change ((⟦toFinGL z * x'⟧, z * y' * z⁻¹, ()) :
    (GL n (𝔸f E) ⧸ U (1 : Matrix n n (𝔸f E))) × GL n E × Unit) = (⟦x⟧, y, ()) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, eq_comm]
  simp [← QuotientGroup.eq, mul_assoc]

namespace Space

variable {s : n → ℤˣ} (V : Space E n s) {B : ℕ} {k e : GInf E s → ℂ}

/-- Let `y` be a finite adelic orthonormal frame of the form `β` and `V` a space with form `J` and
finite frame `V.xFin`. A rational matrix `z` carries `y` into the coset `V.xFin G_f` if and only if
`zᴴ J z = β`. -/
lemma mem_U_one_iff_gram_eq {y : GL n (𝔸f E)} {z : GL n E} {β : Matrix n n E}
    (hy : (y : Matrix n n (𝔸f E))ᴴ * β.map (algebraMap E (𝔸f E)) * y = 1) :
    V.xFin⁻¹ * toFinGL z * y ∈ U 1 ↔ (z : Matrix n n E)ᴴ * V.J * z = β := by
  -- `V.xFin` is a frame of `V.J` and `y` is a frame of `β`; compose the changes of basis.
  have h_map : (z.1ᴴ * V.J * z.1).map (algebraMap E (𝔸f E)) =
      (toFinGL z).1ᴴ * V.J.map (algebraMap E (𝔸f E)) * (toFinGL z).1 :=
    map_conjTranspose_mul_mul _ (by simp) _ _
  refine ⟨fun hz ↦ map_injective (algebraMap E (𝔸f E)).injective (h_map.trans ?_), fun hz ↦ ?_⟩
  · -- The three factors of `toFinGL z = V.xFin * (V.xFin⁻¹ * toFinGL z * y) * y⁻¹` carry `V.J` to
    -- `1`, `1` to `1`, and `1` to `β`.
    simpa [mul_assoc] using
      gram_mul_of_gram_eq (gram_mul_of_gram_eq V.gram_xFin hz) (gram_inv_of_gram_eq hy)
  · -- The factors of `V.xFin⁻¹ * toFinGL z * y` carry `1` to `V.J`, to `β`, then to `1`.
    exact gram_mul_of_gram_eq
      (gram_mul_of_gram_eq (gram_inv_of_gram_eq V.gram_xFin) (by rw [← h_map, hz])) hy

/-- For a space `V = (J, x)`, let `V.xFin` be the finite part of `x`. Pairs of a finite adelic frame
and a rational matrix are identified under `(x, y) ~ (z x, z y z⁻¹)` for rational `z`, with frames
taken up to the unitary group on the right. Two rational points `γ`, `δ` of `U(J)`, each paired with
the frame `V.xFin`, give the same class exactly if they are conjugate in `U(J)(E)`. -/
lemma frameClass_eq_iff_mem_orbit (γ δ : U V.J) :
    frameClass (V.xFin, (δ : GL n E)) = frameClass (V.xFin, (γ : GL n E)) ↔
      γ ∈ orbit (ConjAct (U V.J)) δ := by
  refine frameClass_eq_iff.trans ?_
  simp only [V.mem_U_one_iff_gram_eq gram_xFin, mem_orbit_conjAct, isConj_iff, Subtype.ext_iff,
    Subgroup.coe_mul, Subgroup.coe_inv, Subtype.exists, mem_U, exists_prop]

/-- The component of a rational point `γ` at an infinite place `w` is the image of the matrix `γ`
under the embedding at `w`, read in the frame `V.x` of the space. -/
lemma coe_ratEmbed_fst (γ : U V.J) (w : InfinitePlace E) :
    ((V.ratEmbed γ).1 w : Matrix n n ℂ) =
      ((V.x.map (evalInf w))⁻¹ : GL n ℂ) * (γ : Matrix n n E).map (Φ w) *
        (V.x.map (evalInf w) : GL n ℂ) := by
  have h_comp : evalInf w ∘ toAdele = (Φ w : E → ℂ) := rfl
  change (V.ratEmbed γ).adeleMatrix.map (evalInf w) = _
  rw [adeleMatrix_ratEmbed, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, h_comp, ← map_inv]
  rfl

/-- The term of a rational point `γ` for its own characteristic polynomial is the integrand of the
orbital integral of `γ`. -/
lemma polyTerm_charpoly (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) :
    V.polyTerm k φ {(γ : Matrix n n E).charpoly} γ = V.orbitalIntegrand k φ γ := by
  funext x
  simp [kernelTerm, orbitalIntegrand]

/-- Translating `x` on the left by a rational point `t` that commutes with `γ` does not change
`x⁻¹ γ x`. -/
lemma conj_ratEmbed_mul {γ t : U V.J} (ht : Commute γ t) (x : G E s) :
    (V.ratEmbed t * x)⁻¹ * V.ratEmbed γ * (V.ratEmbed t * x) = x⁻¹ * V.ratEmbed γ * x := by
  simp only [_root_.mul_inv_rev, mul_assoc, (ht.map V.ratEmbed).left_comm, inv_mul_cancel_left]

/-- The integrand of the orbital integral of `γ` is left invariant under the image in `G` of the
rational centraliser of `γ`. -/
lemma fixesLeft_orbitalIntegrand (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) :
    ((centralizer {γ}).map V.ratEmbed).FixesLeft (V.orbitalIntegrand k φ γ) := by
  rintro _ ⟨t, ht, rfl⟩ x
  rw [orbitalIntegrand, V.conj_ratEmbed_mul (ht γ rfl), orbitalIntegrand]

/-- For a hermitian space `V = (J, x)` over the CM field `E`, let `V.xFin` be the finite part of
`x`. If the contribution `V.classIntegral k φ R c` of the class `c` to the terms with polynomial `R`
is not zero, then `c` is the class of `(V.xFin, γ)` for some rational isometry `γ` of `J`
(`γ : U V.J`) with characteristic polynomial `R`. -/
lemma exists_frameClass_eq_of_classIntegral_ne_zero {φ : Gf E n → ℂ} {R : E[X]} {c : FrameClass E n}
    (hc : V.classIntegral k φ R c ≠ 0) :
    ∃ γ : U V.J, (γ : Matrix n n E).charpoly = R ∧ frameClass (V.xFin, (γ : GL n E)) = c := by
  by_contra h_none
  refine hc ((tsum_congr fun γ ↦ ?_).trans tsum_zero)
  have h_ne : γ.1.1.1.charpoly ∉ ({R} : Set E[X]) := fun h ↦ h_none ⟨γ.1, h, γ.2⟩
  simp only [kernelTerm, Set.indicator_of_notMem h_ne, zero_mul, integral_zero]

/-! ### The kernel -/

/-- Let `e` be a cusp kernel, `K` a level, and `F` the form of type `e` and level `K` whose
conjugate is the kernel of `e ⊗ 1_K` at `g`. The inner product of `F` with a form `v` of this type
and level is `vol K` times the value of `v` at `g`. -/
lemma inner_kernel_form {K : Subgroup (Gf E n)} [hK : IsLevel K] (he : IsCuspKernel B e)
    {g : G E s} {F : levelSpace (V.formRep e) K}
    (hF : ∀ g' : G E s, starRingEnd ℂ ((F : V.Form e).1 g') =
      ∑' γ : V.Γ, e (g⁻¹ * γ * g').1 * Set.indicator K 1 (g⁻¹ * γ * g').2)
    (v : levelSpace (V.formRep e) K) :
    ⟪F, v⟫_ℂ = volume.real (K : Set (Gf E n)) * (v : V.Form e).1 g := by
  classical
  -- Unfold the sum over `V.Γ`, and use that `K` and `e` fix `v`.
  let χ : Gf E n → ℂ := Set.indicator K 1
  have hχ : ∫ y, χ y = volume.real (K : Set (Gf E n)) := by
    simp [χ, Pi.one_def, integral_indicator_const, hK.isOpen.measurableSet]
  have hχ_int : Integrable χ :=
    .of_integral_ne_zero (hχ.trans_ne (ofReal_ne_zero.2 (measureReal_pos_of_isLevel K).ne'))
  have h_int : Integrable fun y : G E s ↦ e (g⁻¹ * y).1 * χ (g⁻¹ * y).2 * v.1.1 y :=
    v.1.2.isBoundedMeasurable.integrable_mul_comp
      (.comp_mul_left (μ := volume) (he.integrable.mul_prod hχ_int) g⁻¹) id measurable_id
  calc ⟪F, v⟫_ℂ
      = ∫ y : G E s, e (g⁻¹ * y).1 * χ (g⁻¹ * y).2 * v.1.1 y := by
        rw [← (integral_quotMeasure_tsum V.Γ h_int).2]
        have h_rat (γ : V.Γ) (y : G E s) : v.1.1 (γ * y) = v.1.1 y := v.1.2.rat_mul γ γ.2 y
        -- Insert the kernel for the conjugate of `F` in the Petersson product.
        simp [χ, inner_eq_petersson, petersson, hF, h_rat, mul_assoc, ← tsum_mul_right]
    _ = ∫ y : G E s, e y.1 * v.1.1 (g * (y.1, 1)) * χ y.2 := by
        rw [← integral_mul_left_eq_self _ g]
        congr with y
        -- Where `χ` is not `0`, right translation by the finite part fixes `v`, of level `K`.
        have h_level (hy : y.2 ∈ K) : v.1.1 (g * y) = v.1.1 (g * (y.1, 1)) := by
          simpa [Prod.mul_def] using mem_levelSpace_formRep_iff.1 v.2 y.2 hy (g.1 * y.1, g.2)
        simp +contextual [χ, Set.indicator, h_level]
    _ = realConv e v.1.1 g * ∫ y, χ y := integral_prod_mul (fun y ↦ e y * v.1.1 (g * (y, 1))) _
    _ = volume.real (K : Set (Gf E n)) * v.1.1 g := by
        rw [v.1.2.realConv_eq he.integrable, hχ, mul_comm]

/-- The kernel for the characteristic function of the level: if `e` is a cusp kernel of order
`B ≥ 13 n ^ 3`, `K` a level and `b` an orthonormal basis of the forms of type `e` and level `K`,
then `∑_γ (e ⊗ 1_K)(g⁻¹ γ g') = vol K ∑_i b_i(g) conj(b_i(g'))`. -/
theorem tsum_kernel_eq_sum {K : Subgroup (Gf E n)} [hK : IsLevel K] [Nonempty n]
    (hB : 13 * card n ^ 3 ≤ B) (he : IsCuspKernel B e) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (levelSpace (V.formRep e) K)) (g g' : G E s) :
    ∑' γ : V.Γ, e (g⁻¹ * γ * g').1 * Set.indicator K 1 (g⁻¹ * γ * g').2 =
      volume.real (K : Set (Gf E n)) *
        ∑ i : ι, (b i : V.Form e).1 g * starRingEnd ℂ ((b i : V.Form e).1 g') := by
  -- The conjugate of the left side is a form `F` in `g'`; expand it in the basis.
  obtain ⟨F, hF⟩ : ∃ F : levelSpace (V.formRep e) K, ∀ g' : G E s, starRingEnd ℂ (F.1.1 g') =
      ∑' γ : V.Γ, e (g⁻¹ * γ * g').1 * Set.indicator K 1 (g⁻¹ * γ * g').2 :=
    V.exists_kernel_form (eight_mul_sq_lt_of_thirteen_mul_cube_le card_pos hB) he g⁻¹ K
  let ev : levelSpace (V.formRep e) K →ₗ[ℂ] ℂ :=
    { toFun v := v.1.1 g', map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have h_expand : ev F = ∑ i : ι, ⟪b i, F⟫_ℂ * ev (b i) := by
    simpa only [_root_.map_sum, map_smul, smul_eq_mul] using congrArg ev (b.sum_repr' F).symm
  calc _ = starRingEnd ℂ (ev F) := (hF g').symm
    _ = ∑ i : ι, ⟪F, b i⟫_ℂ * starRingEnd ℂ (ev (b i)) := by
        simp only [h_expand, _root_.map_sum, map_mul, inner_conj_symm]
    _ = volume.real (K : Set (Gf E n)) * ∑ i : ι, (b i).1.1 g * starRingEnd ℂ (ev (b i)) := by
        simp only [V.inner_kernel_form he hF, Finset.mul_sum, mul_assoc]

/-- The kernel: let `e` be a cusp kernel of order `B ≥ 13 n ^ 3`, `K` a level, `b` an orthonormal
basis of the forms of type `e` and level `K`, and `a` an element of the group algebra of `G_f`. Then
the kernel `∑_γ (e ⊗ (a ⋆ 1_K))(g⁻¹ γ g')`, the sum over all rational points, is
`vol K ∑_i (a b_i)(g) conj(b_i(g'))`. Here `convIndicator` forms `a ⋆ 1_K`. -/
theorem partialKernel_convIndicator_eq_sum {K : Subgroup (Gf E n)} [hK : IsLevel K] [Nonempty n]
    (hB : 13 * card n ^ 3 ≤ B) (he : IsCuspKernel B e) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (levelSpace (V.formRep e) K)) (a : MonoidAlgebra ℂ (Gf E n))
    (g g' : G E s) :
    V.partialKernel e (convIndicator hK.isOpen hK.isCompact a) .univ g g' =
      volume.real (K : Set (Gf E n)) * ∑ i : ι,
        ((V.formRep e).asAlgebraHom a (b i)).1 g * starRingEnd ℂ ((b i : V.Form e).1 g') := by
  classical
  -- Both sides are linear in `a`, and for a group element `h` this is the case of `1_K` at `g h`.
  have h_add (y y' : V.Form e) : (y + y').1 g = y.1 g + y'.1 g := rfl
  have h_smul (c : ℂ) (y : V.Form e) : (c • y).1 g = c * y.1 g := rfl
  induction a using MonoidAlgebra.induction_on with
  | of h =>
    simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one, formRep_apply]
    rw [← V.tsum_kernel_eq_sum hB he b (g * (1, h)) g']
    let i : U V.J ≃ V.Γ := (MonoidHom.ofInjective V.ratEmbed_injective).toEquiv
    have hi (γ : U V.J) : (i γ : G E s) = V.ratEmbed γ := rfl
    rw [← i.tsum_eq]
    refine tsum_congr fun γ ↦ ?_
    simp [kernelTerm, convIndicator_single, Set.indicator, hi, mul_assoc]
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, h_add, add_mul, sum_add_distrib, mul_add]
    rw [← ha, ← ha', partialKernel, partialKernel, partialKernel,
      ← (V.summable_kernelTerm hB _ he.decay .univ g g').tsum_add
        (V.summable_kernelTerm hB _ he.decay .univ g g')]
    simp [kernelTerm, mul_add]
  | smul c a ha =>
    simp only [map_smul, LinearMap.smul_apply, h_smul, mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm, ← ha, partialKernel, partialKernel, ← tsum_mul_left]
    simp [kernelTerm, mul_left_comm _ c]

/-- Let `e` be a cusp kernel of order `B ≥ 13 n ^ 3`, `K` a level, and `T` an operator that acts as
the element `a` of the group algebra on the forms of type `e` and level `K`. Then `vol K` times the
trace of `T` is `V.geometricSide` of all polynomials at `a ⋆ 1_K`, that is, the integral over `[G]`
of the kernel of `e ⊗ (a ⋆ 1_K)` on the diagonal. -/
theorem volume_mul_trace_eq {K : Subgroup (Gf E n)} [hK : IsLevel K] [Nonempty n]
    (hB : 13 * card n ^ 3 ≤ B) (he : IsCuspKernel B e) {a : MonoidAlgebra ℂ (Gf E n)}
    {T : End ℂ (levelSpace (V.formRep e) K)}
    (hT : ∀ y : levelSpace (V.formRep e) K, (T y : V.Form e) = (V.formRep e).asAlgebraHom a y) :
    volume.real (K : Set (Gf E n)) * LinearMap.trace ℂ (levelSpace (V.formRep e) K) T =
      V.geometricSide hB he .univ (convIndicator hK.isOpen hK.isCompact a) := by
  have : Module.Finite ℂ (levelSpace (V.formRep e) K) := V.finite_levelSpace he ⟨K, hK.isOpen⟩
  let b := stdOrthonormalBasis ℂ (levelSpace (V.formRep e) K)
  -- Put `g' = g` in the expansion of the kernel and integrate.
  have h_diag (x : G E s) :
      ∑' γ : U V.J, V.polyTerm e (convIndicator hK.isOpen hK.isCompact a) .univ γ x =
        volume.real (K : Set (Gf E n)) * ∑ i, (T (b i)).1.1 x * starRingEnd ℂ ((b i).1.1 x) := by
    simp [hT, ← V.partialKernel_convIndicator_eq_sum hB he b a x x, partialKernel, kernelTerm]
  have h_int (v : levelSpace (V.formRep e) K) :
      Integrable (fun x ↦ (T v).1.1 x * starRingEnd ℂ (v.1.1 x)) V.quotMeasure :=
    (T v).1.2.memLp.integrable_mul v.1.2.memLp.star
  simp only [geometricSide_apply, h_diag]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ h_int (b i),
    LinearMap.trace_eq_sum_inner T b]
  simp only [Submodule.coe_inner, inner_eq_petersson, petersson, mul_comm]

/-! ### Unfolding -/

/-- For a test function `φ` and a function `k` on the real group of a space `V` with decay of order
`B ≥ 13 n ^ 3`, the terms with an irreducible polynomial `R` converge absolutely in sum and
integral over `[G]`. -/
lemma lintegral_tsum_polyTerm_lt_top [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖(g w : Matrix n n ℂ)‖) ^ B ≤ C)
    {R : E[X]} (hR : Irreducible R) :
    ∫⁻ x : G E s, ∑' γ : U V.J, ‖V.polyTerm k φ {R} γ x‖ₑ ∂V.quotMeasure < ∞ := by
  -- The sum over the `γ` with irreducible polynomial is bounded, and `[G]` has finite volume.
  obtain ⟨C, hC⟩ := V.exists_tsum_enorm_irreducibleTerm_le hB φ hk
  have h_le (γ : U V.J) (x : G E s) :
      ‖V.polyTerm k φ {R} γ x‖ₑ ≤ ‖V.irreducibleTerm k φ γ x‖ₑ := by
    by_cases hγ : (γ : Matrix n n E).charpoly = R
    · simp [kernelTerm, hγ, hR]
    · simp [kernelTerm, hγ]
  calc _ ≤ ∫⁻ _ : G E s, ENNReal.ofReal C ∂V.quotMeasure :=
        lintegral_mono fun x ↦ (ENNReal.tsum_le_tsum fun γ ↦ h_le γ x).trans (hC x)
    _ < ∞ := lintegral_const_lt_top ofReal_ne_top

/-- Let `φ` be a test function on `G_f`, let `k` be measurable on `G_∞` with
`‖k g‖ (∏_w ‖g_w‖) ^ B` bounded, where `B ≥ 13 n ^ 3`, and let `R` be irreducible. The integral over
`[G]` of the sum of the terms `(k ⊗ φ)(x⁻¹ γ x)`, over the rational points `γ` with characteristic
polynomial `R`, is the sum over all classes `c` of their contributions `V.classIntegral k φ R c`. -/
theorem hasSum_classIntegral [Nonempty n] (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖(g w : Matrix n n ℂ)‖) ^ B ≤ C)
    (hk_meas : Measurable k) {R : E[X]} (hR : Irreducible R) :
    HasSum (V.classIntegral k φ R)
      (∫ x : G E s, ∑' γ : U V.J, V.polyTerm k φ {R} γ x ∂V.quotMeasure) := by
  -- Integrate term by term, and group the terms by the class of the rational point.
  have h_terms : HasSum (fun γ : U V.J ↦ ∫ x : G E s, V.polyTerm k φ {R} γ x ∂V.quotMeasure)
      (∫ x : G E s, ∑' γ : U V.J, V.polyTerm k φ {R} γ x ∂V.quotMeasure) :=
    hasSum_integral_of_lintegral_tsum_lt_top (V.lintegral_tsum_polyTerm_lt_top hB φ hk hR)
      fun γ ↦ Measurable.aestronglyMeasurable (by fun_prop)
  exact h_terms.tsum_fiberwise fun γ : U V.J ↦ frameClass (V.xFin, (γ : GL n E))

/-- Unfolding: let `φ` be a test function on `G_f` and `k` a measurable function on the real group
with `‖k g‖ (∏_w ‖g_w‖) ^ B` bounded, where `B ≥ 13 n ^ 3`. If the rational isometry `γ` has an
irreducible characteristic polynomial, then its term `(k ⊗ φ)(x⁻¹ γ x)` is integrable over `G`
modulo the rational centraliser. Moreover, its orbital integral equals the sum of the integrals over
`Γ \ G` of the terms of the rational points `γ'` whose pair `(V.xFin, γ')` lies in the class of
`(V.xFin, γ)`. Here `V.xFin` is the finite part of the frame of `V`. -/
theorem orbitalIntegral_unfold [Nonempty n] (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖(g w : Matrix n n ℂ)‖) ^ B ≤ C)
    (hk_meas : Measurable k) {γ : U V.J} (hγ : Irreducible (γ : Matrix n n E).charpoly) :
    Integrable (V.orbitalIntegrand k φ γ) ((centralizer {γ}).map V.ratEmbed).quotMeasure ∧
    V.classIntegral k φ (γ : Matrix n n E).charpoly (frameClass (V.xFin, (γ : GL n E))) =
      V.orbitalIntegral k φ γ := by
  -- The fibre of `frameClass` through `γ` is its conjugacy class, an orbit of `ConjAct`.
  have h_equivariant (t : ConjAct (U V.J)) (δ : U V.J) (x : G E s) :
      V.polyTerm k φ {γ.1.1.charpoly} (t • δ) (V.ratEmbed (ofConjAct t) * x) =
        V.polyTerm k φ {γ.1.1.charpoly} δ x := by
    simp [kernelTerm, ConjAct.smul_def, mul_assoc, charpoly_mul_comm _ (_ * _⁻¹)]
  obtain ⟨h_int, -, h_sum⟩ := integral_tsum_orbit_of_lt_top_or_integrable
    (i := V.ratEmbed.comp ofConjAct.toMonoidHom)
    (Γ := V.Γ) (μ := volume) (S := (centralizer {γ}).map V.ratEmbed)
    (D := {δ : U V.J | frameClass (V.xFin, δ.1) = frameClass (V.xFin, γ.1)})
    (k := V.polyTerm k φ {γ.1.1.charpoly}) V.ratEmbed_injective rfl (by fun_prop) h_equivariant
    (congrArg _ (stabilizer_eq_centralizer γ)) (V.frameClass_eq_iff_mem_orbit γ)
    (.inl (V.lintegral_tsum_polyTerm_lt_top hB φ hk hγ))
  rw [polyTerm_charpoly] at h_int
  refine ⟨h_int, ?_⟩
  rw [classIntegral, orbitalIntegral, ← polyTerm_charpoly]
  -- `h_sum` says this, with the fibre of `frameClass` written as a set of rational points.
  exact h_sum

/-! ### Two lemmas on matrices, and triple kernels -/

/-- If the invertible matrix `k` conjugates `A` to a diagonal matrix with distinct entries `d`, then
a matrix `t` that commutes with `A` multiplies the `i`-th row of `k` by a scalar, the `i`-th
diagonal entry of `k t k⁻¹`. -/
lemma row_mul_eq_smul_of_commute {A t : Matrix n n ℂ} {k : (Matrix n n ℂ)ˣ} {d : n ↪ ℂ}
    (hk : SemiconjBy (k : Matrix n n ℂ) A (diagonal d)) (ht : Commute t A) (i : n) :
    diagonal (Pi.single i 1) * (k : Matrix n n ℂ) * t =
      (k * t * (k⁻¹ : (Matrix n n ℂ)ˣ)) i i •
        (diagonal (Pi.single i 1) * (k : Matrix n n ℂ)) := by
  -- `k t k⁻¹` commutes with `diagonal d`, so its `i`-th row vanishes off the diagonal.
  let M : Matrix n n ℂ := k * t * k⁻¹.1
  have h_comm : diagonal d * M = M * diagonal d := by
    simpa only [M, mul_assoc] using ((hk.mul_left ht).mul_left hk.units_inv_symm_left).eq.symm
  have h_off (b : n) (hb : b ≠ i) : M i b = 0 := by
    have h_entry : d i * M i b = M i b * d b := by simpa using congrFun₂ h_comm i b
    simpa [mul_comm (d i), d.injective.eq_iff, hb.symm] using h_entry
  have h_row : diagonal (Pi.single i 1) * M = M i i • diagonal (Pi.single i 1) := by
    ext a b
    obtain rfl | ha := eq_or_ne a i
    · obtain rfl | hb := eq_or_ne b a <;> simp [*, Ne.symm]
    · simp [ha, diagonal_apply]
  calc diagonal (Pi.single i 1) * k.1 * t = diagonal (Pi.single i 1) * M * k.1 := by
        simp only [M, mul_assoc, Units.inv_mul, mul_one]
    _ = M i i • (diagonal (Pi.single i 1) * k.1) := by rw [h_row, smul_mul_assoc]

omit [CMType E] in
/-- For a nonzero matrix `Q` and points `a`, `b` of the real group, multiplying `a` by `b` on the
right moves `log ‖Q a_w‖` by at most `‖b_w‖`, in the operator norm. -/
lemma abs_log_norm_mul_sub_le [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q ≠ 0) (w : InfinitePlace E)
    (a b : GInf E s) :
    |‖Q * ((a * b) w : Matrix n n ℂ)‖.log - ‖Q * (a w : Matrix n n ℂ)‖.log| ≤
      ‖(b w : Matrix n n ℂ)‖ := by
  -- One side follows from `log r ≤ r`; the other too, as `b⁻¹` has the same norm as `b`.
  have h_le (a b : GInf E s) :
      ‖Q * ((a * b) w).1.1‖.log - ‖Q * (a w).1.1‖.log ≤ ‖(b w).1.1‖ := by
    have h_pos (c : GInf E s) : 0 < ‖Q * (c w).1.1‖ :=
      norm_pos_iff.2 ((c w).1.isUnit.mul_left_eq_zero.ne.2 hQ)
    calc _ = (‖Q * ((a * b) w).1.1‖ / ‖Q * (a w).1.1‖).log :=
          (log_div (h_pos _).ne' (h_pos _).ne').symm
      _ ≤ ‖Q * ((a * b) w).1.1‖ / ‖Q * (a w).1.1‖ := log_le_self (by positivity)
      _ ≤ ‖(b w).1.1‖ := by
          rw [div_le_iff₀' (h_pos a)]
          simpa [mul_assoc] using norm_mul_le (Q * (a w).1.1) (b w).1.1
  refine abs_sub_le_iff.2 ⟨h_le a b, .trans_eq ?_ (U.norm_inv (b w))⟩
  simpa using h_le (a * b) b⁻¹

/-- The triple kernel is invariant under the rotation of triples. -/
lemma tripleKernel_tripleRotate (φ : Gf E n → ℂ) (γ : U V.J) (p : G E s × GInf E s × GInf E s) :
    V.tripleKernel e φ γ (V.tripleRotate γ p) = V.tripleKernel e φ γ p := by
  simp [tripleKernel, tripleRotate, mul_assoc]
  ring

/-- The triple kernel of `γ` is left invariant in `x` under the rational points commuting with
`γ`. -/
lemma tripleKernel_ratEmbed_mul (φ : Gf E n → ℂ) {γ t : U V.J} (ht : Commute γ t) (x : G E s)
    (q : GInf E s × GInf E s) :
    V.tripleKernel e φ γ (V.ratEmbed t * x, q) = V.tripleKernel e φ γ (x, q) := by
  simp only [tripleKernel, V.conj_ratEmbed_mul ht]

/-- The trace property: for a rational point `γ`, composing with the rotation `V.tripleRotate γ` of
triples does not change the integral for `V.tripleMeasure γ` of a measurable integrable function
`f`, integrable also after the rotation, that is left invariant in `x` under the rational
centraliser of `γ`. Here `V.tripleMeasure γ` lives on triples `(x, y, u)` in `G × G_∞ × G_∞`, with
`x` taken modulo that centraliser, and `V.tripleRotate γ` sends the points `x, x y, x y u` to
`x y, x y u, x ((x⁻¹ γ x)_∞, 1)`. -/
lemma integral_comp_tripleRotate {γ : U V.J} {f : G E s × GInf E s × GInf E s → ℂ}
    (hf_meas : Measurable f) (hf : Integrable f (V.tripleMeasure γ))
    (hf_rotate : Integrable (fun p : G E s × GInf E s × GInf E s ↦ f (V.tripleRotate γ p))
      (V.tripleMeasure γ))
    (hf_inv : ∀ t : U V.J, Commute γ t → ∀ (x : G E s) (q : GInf E s × GInf E s),
      f (V.ratEmbed t * x, q) = f (x, q)) :
    ∫ p : G E s × GInf E s × GInf E s, f (V.tripleRotate γ p) ∂V.tripleMeasure γ =
      ∫ p : G E s × GInf E s × GInf E s, f p ∂V.tripleMeasure γ := by
  -- The rotation translates `x` by `y` and then, at the translated point `x'`, applies to `(y, u)`
  -- a substitution `T x'` that preserves Haar measure.
  let ν : Measure (G E s) := ((centralizer {γ}).map V.ratEmbed).quotMeasure
  let μ : Measure (GInf E s × GInf E s) := volume.prod volume
  let T (x : G E s) (q : GInf E s × GInf E s) : GInf E s × GInf E s :=
    (q.2, q.2⁻¹ * ((x⁻¹ * V.ratEmbed γ * x).1 / q.1))
  have hT (x : G E s) : μ.map (T x) = μ := ((measurePreserving_prod_inv_mul_swap volume volume).comp
    ((measurePreserving_div_left volume _).prod (.id volume))).map_eq
  have h_rotate (x : G E s) (q : GInf E s × GInf E s) :
      V.tripleRotate γ (x, q) = (x * (q.1, 1), T (x * (q.1, 1)) q) := by
    simp [tripleRotate, T, div_eq_mul_inv, mul_assoc]
  have h_fix (q : GInf E s × GInf E s) (t : (centralizer {γ}).map V.ratEmbed) (x : G E s) :
      f (t • x, T (t • x) q) = f (x, T x q) := by
    obtain ⟨_, τ, hτ, rfl⟩ := t
    simp only [T, Subgroup.smul_def, smul_eq_mul, V.conj_ratEmbed_mul (hτ γ rfl),
      hf_inv τ (hτ γ rfl)]
  calc ∫ p, f (V.tripleRotate γ p) ∂V.tripleMeasure γ
      = ∫ q, ∫ x, f (x * (q.1, 1), T (x * (q.1, 1)) q) ∂ν ∂μ := by
        simpa only [h_rotate] using integral_prod_symm _ hf_rotate
    _ = ∫ q, ∫ x, f (x, T x q) ∂ν ∂μ := by
        congr with q
        exact (identDistrib_orbitMeasure_mul_right (F := fun x ↦ f (x, T x q)) (q.1, 1)
          (h_fix q) (by fun_prop)).integral_eq
    _ = ∫ x, ∫ q, f (x, q) ∂μ ∂ν := integral_integral_skew_product hT hf (by fun_prop)
    _ = ∫ p, f p ∂V.tripleMeasure γ := (integral_prod _ hf).symm

/-- Let `e` be a cusp kernel of order `B ≥ 13 (card n)^3`, `φ` a test function on `G_f`, and `γ` a
rational point of `U V.J` with irreducible characteristic polynomial. Let `a` be a measurable weight
on triples `(x, y, u)` (`x` in `G`; `y`, `u` in the real group) with `|a (x, y, u)| ≤ ‖y‖ ‖u‖`, each
norm being the product over the infinite places of the operator norms. Then `a` times
`V.tripleKernel e φ γ` is integrable for `V.tripleMeasure γ` (the measure on such triples with `x`
taken modulo the rational centraliser of `γ`). Here `V.tripleKernel e φ γ` is the integrand of `I_γ`
with `e` written as a triple convolution; its factor at infinity is
`p(x, x y) p(x y, x y u) p(x y u, γ x)` for `p(a, b) = e(a⁻¹ b)`. -/
lemma integrable_mul_tripleKernel [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e) {γ : U V.J}
    (hγ : Irreducible (γ : Matrix n n E).charpoly) {a : G E s × GInf E s × GInf E s → ℝ}
    (ha_meas : Measurable a)
    (ha : ∀ (x : G E s) (y u : GInf E s), |a (x, y, u)| ≤
      (∏ w : InfinitePlace E, ‖(y w : Matrix n n ℂ)‖) *
        ∏ w : InfinitePlace E, ‖(u w : Matrix n n ℂ)‖) :
    Integrable (fun p : G E s × GInf E s × GInf E s ↦ a p * V.tripleKernel e φ γ p)
      (V.tripleMeasure γ) := by
  -- Compare with the integrand of `I_γ` for the kernel `‖·‖ ^ (-B)`, times the moments of order
  -- `B + 1` of `e` in `y` and in `u`.
  let N (y : GInf E s) : ℝ := ∏ w : InfinitePlace E, ‖(y w : Matrix n n ℂ)‖
  obtain ⟨C, h_decay⟩ : ∃ C : ℝ, ∀ x : GInf E s, ‖e x‖ * N x ^ B ≤ C := he.decay
  have h_meas : Measurable e := he.continuous.measurable
  have hN_pos (y : GInf E s) : 0 < N y := one_pos.trans_le (le_prod_opNorm y).1
  have hN_mul (a b : GInf E s) : N (a * b) ≤ N a * N b := (prod_le_prod₀
    (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ norm_mul_le _ _).trans_eq prod_mul_distrib
  -- The kernel `‖·‖ ^ (-B)` has decay of order `B`, so its orbital integral converges.
  have h_inv_decay (y : GInf E s) : ‖((N y : ℂ) ^ B)⁻¹‖ * N y ^ B ≤ 1 := by
    simp [N, inv_mul_le_one]
  have h_orb : Integrable (V.orbitalIntegrand (fun y ↦ ((N y : ℂ) ^ B)⁻¹) φ γ)
      ((centralizer {γ}).map V.ratEmbed).quotMeasure :=
    (V.orbitalIntegral_unfold hB φ ⟨1, h_inv_decay⟩ (by fun_prop) hγ).1
  have h_moment : Integrable fun y : GInf E s ↦ ‖e y‖ * N y ^ (B + 1) := he.integrable_moment
  refine .mono' ((h_orb.norm.mul_prod (h_moment.mul_prod h_moment)).const_mul C) (by fun_prop)
    (.of_forall fun ⟨x, y, u⟩ ↦ ?_)
  let c : G E s := x⁻¹ * V.ratEmbed γ * x
  let z : GInf E s := u⁻¹ * (y⁻¹ * c.1)
  have hc : N c.1 ≤ N y * N u * N z := calc
    N c.1 = N (y * u * z) := by simp only [z, mul_assoc, mul_inv_cancel_left]
    _ ≤ N y * N u * N z := by grw [hN_mul, hN_mul]
  have hz : ‖e z‖ ≤ C * (N y * N u) ^ B / N c.1 ^ B := by
    rw [le_div_iff₀ (pow_pos (hN_pos _) B)]
    calc ‖e z‖ * N c.1 ^ B ≤ ‖e z‖ * (N y * N u * N z) ^ B := by gcongr
      _ = ‖e z‖ * N z ^ B * (N y * N u) ^ B := by ring
      _ ≤ C * (N y * N u) ^ B := by grw [h_decay z]
  calc ‖a (x, y, u) * V.tripleKernel e φ γ (x, y, u)‖
      = |a (x, y, u)| * (‖e y‖ * (‖e u‖ * ‖e z‖) * ‖φ.1 c.2‖) := by
        simp only [tripleKernel, norm_mul, norm_real, Real.norm_eq_abs, c, z]
    _ ≤ N y * N u * (‖e y‖ * (‖e u‖ * (C * (N y * N u) ^ B / N c.1 ^ B)) * ‖φ.1 c.2‖) := by
        gcongr
        exact ha x y u
    _ = C * (‖((N c.1 : ℂ) ^ B)⁻¹ * φ.1 c.2‖ *
          (‖e y‖ * N y ^ (B + 1) * (‖e u‖ * N u ^ (B + 1)))) := by
        rw [norm_mul, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg (hN_pos _).le]
        ring

/-- Fubini's theorem for an integrable function of triples `(x, y, u)`, after a substitution `S` in
`(y, u)` that preserves measure. -/
lemma integral_tripleMeasure {γ : U V.J} {f : G E s × GInf E s × GInf E s → ℂ}
    (hf : Integrable f (V.tripleMeasure γ)) {S : GInf E s × GInf E s → GInf E s × GInf E s}
    (hS : MeasurePreserving S (volume.prod volume) (volume.prod volume)) :
    ∫ p : G E s × GInf E s × GInf E s, f p ∂V.tripleMeasure γ =
      ∫ x : G E s, ∫ y : GInf E s, ∫ u : GInf E s, f (x, S (y, u)) ∂volume ∂volume
        ∂((centralizer {γ}).map V.ratEmbed).quotMeasure := by
  obtain ⟨h_int, h_eq⟩ := ((MeasurePreserving.id _).prod hS).fubini hf
  rw [← h_eq]
  exact integral_congr_ae (h_int.prod_right_ae.mono fun x ↦ integral_prod _)

/-- Let `e` be a cusp kernel, `φ` a test function, and `b` a weight such that both integrands below
are integrable. As `e ⋆ e = e`, the weight may be read at `y u` or at `y` against the triple kernel
of `γ`: both integrals reduce to that of `b(x, y) p(x, x y) p(x y, γ x)` times the factor of `φ`,
where `p(g, h) = e(g⁻¹ h)` on the real group. -/
lemma integral_mul_tripleKernel_mul (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e)
    {γ : U V.J} {b : G E s → GInf E s → ℝ}
    (h_mul : Integrable (fun p : G E s × GInf E s × GInf E s ↦
      b p.1 (p.2.1 * p.2.2) * V.tripleKernel e φ γ p) (V.tripleMeasure γ))
    (h_fst : Integrable (fun p : G E s × GInf E s × GInf E s ↦
      b p.1 p.2.1 * V.tripleKernel e φ γ p) (V.tripleMeasure γ)) :
    ∫ p : G E s × GInf E s × GInf E s, b p.1 (p.2.1 * p.2.2) * V.tripleKernel e φ γ p
        ∂V.tripleMeasure γ =
      ∫ p : G E s × GInf E s × GInf E s, b p.1 p.2.1 * V.tripleKernel e φ γ p
        ∂V.tripleMeasure γ := by
  -- On the left substitute `(y, u) ↦ (u, u⁻¹ y)`; then integrate over `u` on both sides.
  rw [V.integral_tripleMeasure h_mul (measurePreserving_prod_inv_mul_swap volume volume),
    V.integral_tripleMeasure h_fst (.id _)]
  congr with x
  congr with y
  -- On each side the factors that depend on `u` form a convolution `e ⋆ e = e`.
  let c : G E s := x⁻¹ * V.ratEmbed γ * x
  calc _ = ∫ u, b x y * (e u * e (u⁻¹ * y) * e (y⁻¹ * c.1) * φ.1 c.2) := by
        simp [tripleKernel, c, mul_assoc]
    _ = b x y * (e y * e (y⁻¹ * c.1) * φ.1 c.2) := by
        simp only [integral_const_mul, integral_mul_const, he.convolution_self]
    _ = ∫ u, b x y * V.tripleKernel e φ γ (x, y, u) := by
        simp only [tripleKernel, c, integral_const_mul, integral_mul_const, he.convolution_self]

end Space

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.TraceComparison
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Comparison of traces of operators on forms for different spaces and signs

A simple trace formula for the unitary group of a hermitian space `V`, with terms sorted by the
characteristic polynomials `R` of rational points. The test function is `e ⊗ φ`, with `e` a cusp
kernel on the real group and `φ` locally constant of compact support on the finite adelic group.

This file proves the Selberg principle: orbital integrals of an irreducible `R` with a root off
the unit circle vanish. For `R` with all roots on the unit circle, it splits orbital integrals into
real and finite factors and matches the classes of different signs. It concludes that the trace on
forms depends neither on the space nor on its signs.

## Main definitions and results

* `New.Space.orbitalIntegral_eq_zero`: the orbital integral is `0` if `R` is irreducible with a root
  off the unit circle.
* `New.Space.exists_geometricSide_singleton_eq`: if `R` is irreducible with all roots on the unit
  circle, `E` contains the 5040th roots of unity and has an even number of infinite places, and the
  parameter has a large gap, its term is a product of characters of the compact unitary group times
  a number that depends only on `R` and `φ`.
* `New.trace_comparison`: let `E` contain the 5040th roots of unity and have an even number of
  infinite places, let `n ≥ 2`, and let the parameter have a large gap. If `φ` is cuspidal at a
  split place and, at a place `w'`, the elements of its support are integral with `0` a simple root
  of the characteristic polynomial modulo `w'`, the reducible `R` contribute nothing, so the trace
  depends neither on the space nor on its signs.

Notions from other files:
* `New.Space E n s`: a hermitian form `J` over `E` with an adelic frame `x` in which it is `diag s`
  at infinity and `1` at the finite places. `V.ratEmbed` embeds `U(J)(E)` in `G = G_∞ × G_f` with
  image `Γ = V.Γ`, and `V.quotMeasure` integrates over `[G] = Γ \ G`.
* `New.IsCuspKernel B e`: `e` is a minimal convolution idempotent on `G_∞` with moment of order
  `B + 1` and decay of order `B`, and `α ⋆ e = e` for some continuous compactly supported `α`.
* `V.polyTerm k φ S γ x`: the value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of `γ`
  lies in `S`, and `0` otherwise.
* `V.formRep e`: the action of `G_f` on the forms of type `e`, which for integrable `e` are the
  bounded automorphic functions on `G` fixed by right convolution with `e`; a level `K` is an open
  subgroup of the standard compact subgroup.
* `New.Space.orbitalIntegral` (in `Lib.Adelic.TraceFormula.OrbitalUnfolding`): the orbital integral
  `I_γ`, the integral of the term of `γ` over `G` modulo the rational centraliser of `γ`.

## Relation to the literature

Comparison of simple trace formulas for unitary groups that differ only at real places. Here
integrable idempotent kernels of very regular discrete series replace pseudo-coefficients, and the
CM field contains the 5040th roots of unity and has an even number of infinite places. There is no
truncation and no endoscopy. Source: Labesse, Changement de base CM et séries discrètes (2011),
Thms 5.4, 5.5 and their proofs; Arthur and Clozel (1989), ch. 1, Lemmas 2.4-2.6; integrable test
functions as in Knightly and Li, Traces of Hecke operators (2006); for the simple trace formula
with a cuspidal component, Flicker and Kazhdan (1988) and Harris and Labesse (2004), Prop. 1.10.5.

Selberg principle that orbital integrals of an idempotent vanish off the elliptic set. Here the
idempotent is a minimal convolution idempotent with polynomial decay on a product of groups
U(p,q), placed inside the adelic orbital integral of a rational point with irreducible
characteristic polynomial. If some eigenvalue has absolute value other than 1, this integral is
zero. Source: Harish-Chandra, Discrete series II, Acta Math. 116 (1966), Thm 11; Blanc and
Brylinski, Cyclic homology and the Selberg principle, J. Funct. Anal. 109 (1992); Hochs and Wang,
Orbital integrals and K-theory classes (2019), Cor 4.8.
-/

noncomputable section

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype

open _root_.NumberField _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Module _root_.Matrix.Module _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Complex _root_.MulAction _root_.GRHReadable.New.Variety _root_.GRHReadable.Finset _root_.Finset _root_.Equiv _root_.Real _root_.ConjAct _root_.ENNReal

open scoped _root_.Matrix.Norms.L2Operator _root_.InnerProductSpace _root_.ComplexOrder

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

namespace Space

variable {s : n → ℤˣ} (V : Space E n s) {B : ℕ} {k e : GInf E s → ℂ}

/-! ### The Selberg principle -/

/-- The trace property for the triple kernel of `e ⊗ φ` at the rational point `γ`. Let `a` be a
weight on triples that is invariant under left translation by the rational centraliser of `γ`, and
let `b` be `a` composed with the rotation of triples. Then the kernel has the same integral against
`a` and against `b`, if both converge. -/
lemma integral_mul_tripleKernel_tripleRotate (φ : TestFunction (Gf E n)) (he : Measurable e)
    {γ : U V.J} {a b : G E s × GInf E s × GInf E s → ℝ} (ha_meas : Measurable a)
    (ha : Integrable (fun p : G E s × GInf E s × GInf E s ↦ a p * V.tripleKernel e φ γ p)
      (V.tripleMeasure γ))
    (hb : Integrable (fun p : G E s × GInf E s × GInf E s ↦ b p * V.tripleKernel e φ γ p)
      (V.tripleMeasure γ))
    (hab : ∀ p : G E s × GInf E s × GInf E s, a (V.tripleRotate γ p) = b p)
    (ha_inv : ∀ t : U V.J, Commute γ t → ∀ (x : G E s) (q : GInf E s × GInf E s),
      a (V.ratEmbed t * x, q) = a (x, q)) :
    ∫ p : G E s × GInf E s × GInf E s, b p * V.tripleKernel e φ γ p ∂V.tripleMeasure γ =
      ∫ p : G E s × GInf E s × GInf E s, a p * V.tripleKernel e φ γ p ∂V.tripleMeasure γ := by
  let f (p : G E s × GInf E s × GInf E s) : ℂ := a p * V.tripleKernel e φ γ p
  have h_comp (p : G E s × GInf E s × GInf E s) :
      f (V.tripleRotate γ p) = b p * V.tripleKernel e φ γ p := by
    simp only [f, hab, V.tripleKernel_tripleRotate]
  simpa only [h_comp] using V.integral_comp_tripleRotate (f := f) (by fun_prop) ha
    (by simpa only [h_comp] using hb)
    fun t ht x q ↦ by simp only [f, ha_inv t ht, V.tripleKernel_ratEmbed_mul φ ht]

/-- Let `V` be a hermitian space with a frame, and let `e` be a cusp kernel of order `B ≥ 13 n ^ 3`:
a minimal idempotent with `‖x‖^(B+1) e(x)` integrable, `‖x‖^B e(x)` bounded, and `α ⋆ e = e` for
some continuous compactly supported `α`. Let the rational point `γ` have an irreducible
characteristic polynomial, and let `H` be a measurable function on the real group that moves by at
most `∏_w ‖b_w‖` under right multiplication by `b`. If the real part of `γ` shifts `H` by `ℓ` on the
left and every rational point that commutes with `γ` shifts it by a constant, then `ℓ` times the
orbital integral of `e ⊗ φ` at `γ` (over `G` modulo the rational centraliser of `γ`) vanishes. -/
lemma mul_orbitalIntegral_eq_zero [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e) {γ : U V.J}
    (hγ : Irreducible (γ : GL n E).val.charpoly) {H : GInf E s → ℝ} {ℓ : ℝ} (hH : Measurable H)
    (h_lip : ∀ a b : GInf E s, |H (a * b) - H a| ≤ ∏ w : InfinitePlace E, ‖(b w : Matrix n n ℂ)‖)
    (h_shift : ∀ y : GInf E s, H ((V.ratEmbed γ).1 * y) = ℓ + H y)
    (h_cent : ∀ t : U V.J, Commute γ t →
      ∃ r : ℝ, ∀ y : GInf E s, H ((V.ratEmbed t).1 * y) = r + H y) :
    ℓ * V.orbitalIntegral e φ γ = 0 := by
  -- Write `I_γ = tr (p p p γ)` for the projection `p(a, b) = e(a⁻¹ b)`; let `∂` multiply a kernel
  -- by `H b - H a`. On triples `(x, y, u)` the weights `a₁`, `a₂`, `a₃` are the increments of `H`
  -- along `x, x y, x y u, γ x`; they give `∂p p p`, `p ∂p p` and `p p ∂p`.
  have h_meas : Measurable e := he.continuous.measurable
  let P : G E s × GInf E s × GInf E s → ℂ := V.tripleKernel e φ γ
  let m : Measure (G E s × GInf E s × GInf E s) := V.tripleMeasure γ
  let a₁ (p : G E s × GInf E s × GInf E s) : ℝ := H (p.1.1 * p.2.1) - H p.1.1
  let a₂ (p : G E s × GInf E s × GInf E s) : ℝ := H (p.1.1 * p.2.1 * p.2.2) - H (p.1.1 * p.2.1)
  let a₃ (p : G E s × GInf E s × GInf E s) : ℝ := ℓ + H p.1.1 - H (p.1.1 * p.2.1 * p.2.2)
  have h_sum (p : G E s × GInf E s × GInf E s) :
      ℓ * P p = a₁ p * P p + a₂ p * P p + a₃ p * P p := by
    simp [a₁, a₂, a₃, ← add_mul]
  have one_le (y : GInf E s) : 1 ≤ ∏ w, ‖(y w).1.1‖ := (le_prod_opNorm y).1
  have h₀ : Integrable P m := by
    simpa using V.integrable_mul_tripleKernel hB φ he hγ (a := 1) measurable_one
      fun _ y u ↦ abs_one.trans_le (one_le_mul_of_one_le_of_one_le (one_le y) (one_le u))
  have h₁ : Integrable (fun p ↦ a₁ p * P p) m :=
    V.integrable_mul_tripleKernel hB φ he hγ (by fun_prop) fun x y u ↦
      (h_lip x.1 y).trans (le_mul_of_one_le_right (by positivity) (one_le u))
  have h₂ : Integrable (fun p ↦ a₂ p * P p) m :=
    V.integrable_mul_tripleKernel hB φ he hγ (by fun_prop) fun x y u ↦
      (h_lip (x.1 * y) u).trans (le_mul_of_one_le_left (by positivity) (one_le y))
  have h₁₂ : Integrable (fun p ↦ a₁ p * P p + a₂ p * P p) m := h₁.add h₂
  have h₃ : Integrable (fun p ↦ a₃ p * P p) m :=
    ((h₀.const_mul ℓ).sub h₁₂).congr (.of_forall fun p ↦ sub_eq_of_eq_add' (h_sum p))
  -- As `e ⋆ e = e`, the integral of `P` is `I_γ`, and that of `(a₁ + a₂) P` is that of `a₁ P`.
  have h_orb : ∫ p, P p ∂m = V.orbitalIntegral e φ γ := by
    rw [V.integral_tripleMeasure h₀ (.id _)]
    simp only [P, tripleKernel, id, integral_const_mul, integral_mul_const, he.convolution_self,
      orbitalIntegral, orbitalIntegrand]
  have h_add (p : G E s × GInf E s × GInf E s) : a₁ p * P p + a₂ p * P p =
      (H (p.1.1 * (p.2.1 * p.2.2)) - H p.1.1 : ℝ) * P p := by
    simp [a₁, a₂, mul_assoc, ← add_mul]
  have h_zero : ∫ p, a₂ p * P p ∂m = 0 := by
    rw [← add_eq_left (a := ∫ p, a₁ p * P p ∂m), ← integral_add h₁ h₂]
    simp only [h_add] at h₁₂ ⊢
    exact V.integral_mul_tripleKernel_mul φ he (b := fun x y ↦ H (x.1 * y) - H x.1) h₁₂ h₁
  -- The rotation carries `a₁` to `a₂` and `a₂` to `a₃`, so the three integrals agree.
  have h_incr {t : U V.J} (ht : Commute γ t) (a b : GInf E s) :
      H ((V.ratEmbed t).1 * a) - H ((V.ratEmbed t).1 * b) = H a - H b := by
    obtain ⟨r, hr⟩ := h_cent t ht
    simp [hr]
  have h₂₁ : ∫ p, a₂ p * P p ∂m = ∫ p, a₁ p * P p ∂m :=
    V.integral_mul_tripleKernel_tripleRotate φ h_meas (by fun_prop) h₁ h₂ (fun p ↦ rfl)
      fun t ht x q ↦ by simp only [a₁, Prod.fst_mul, mul_assoc, h_incr ht]
  have h₃₂ : ∫ p, a₃ p * P p ∂m = ∫ p, a₂ p * P p ∂m :=
    V.integral_mul_tripleKernel_tripleRotate φ h_meas (by fun_prop) h₂ h₃
      (fun p ↦ by simp [a₂, a₃, tripleRotate, mul_assoc, h_shift])
      fun t ht x q ↦ by simp only [a₂, Prod.fst_mul, mul_assoc, h_incr ht]
  calc ℓ * V.orbitalIntegral e φ γ
      = ∫ p, a₁ p * P p + a₂ p * P p + a₃ p * P p ∂m := by
        simp only [← h_orb, ← integral_const_mul, h_sum]
    _ = 0 := by rw [integral_add h₁₂ h₃, integral_add h₁ h₂, h₃₂, ← h₂₁, h_zero, add_zero, add_zero]

/-- The Selberg principle: let `e` be a cusp kernel of order `B ≥ 13 n ^ 3`. If the characteristic
polynomial of the rational point `γ` is irreducible and its `i`-th complex root (`numberedRoots`)
under the embedding `Φ w` at the infinite place `w` lies off the unit circle, then the orbital
integral of `e ⊗ φ` at `γ` is zero. -/
theorem orbitalIntegral_eq_zero [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e) {γ : U V.J}
    (hγ : Irreducible (γ : GL n E).val.charpoly) {w : InfinitePlace E} {i : n}
    (h_root : ‖numberedRoots (Φ w) (γ : GL n E).val.charpoly i‖ ≠ 1) :
    V.orbitalIntegral e φ γ = 0 := by
  -- Let `ℓ ≠ 0` be the logarithm of the modulus of the root, and `H y` the logarithm of the norm
  -- of the `i`-th row of `k y`, with `k` diagonalising `γ` at `w`. Then `H (γ y) = ℓ + H y`.
  let A : Matrix n n ℂ := ((V.ratEmbed γ).1 w).1.1
  let d : n ↪ ℂ := numberedRoots (Φ w) γ.1.1.charpoly
  obtain ⟨k, hk⟩ : ∃ k : (Matrix n n ℂ)ˣ, SemiconjBy k.1 A (diagonal d) := by
    refine IsConj.symm (isConj_diagonal_of_isRoot_charpoly fun j ↦ ?_)
    have hA : A = (V.x.map (evalInf w))⁻¹.1 * γ.1.1.map (Φ w) * (V.x.map (evalInf w)).1 :=
      V.coe_ratEmbed_fst γ w
    rw [hA, charpoly_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
    exact isRoot_numberedRoots hγ.separable (Φ w) j
  let Q : Matrix n n ℂ := diagonal (Pi.single i 1) * k.1
  have hQ_ne : Q ≠ 0 := by simp [Q]
  let H (y : GInf E s) : ℝ := ‖Q * (y w).1.1‖.log
  have hQ_mul (y : GInf E s) : Q * (y w).1.1 ≠ 0 := (y w).1.isUnit.mul_left_eq_zero.ne.2 hQ_ne
  -- An element that multiplies `Q` by a scalar `m` shifts `H` by `log ‖m‖`.
  have h_ne {t : GInf E s} {m : ℂ} (ht : Q * (t w).1.1 = m • Q) : m ≠ 0 :=
    fun h ↦ hQ_mul t (by rw [ht, h, zero_smul])
  have hH {t : GInf E s} {m : ℂ} (ht : Q * (t w).1.1 = m • Q) (y : GInf E s) :
      H (t * y) = ‖m‖.log + H y := by
    have h_mul : Q * ((t * y) w).1.1 = m • (Q * (y w).1.1) := by
      simp [← smul_mul_assoc, ← ht, mul_assoc]
    simp only [H, h_mul, norm_smul]
    exact Real.log_mul (norm_ne_zero_iff.2 (h_ne ht)) (norm_ne_zero_iff.2 (hQ_mul y))
  have hQ {t : Matrix n n ℂ} (ht : Commute t A) : Q * t = (k * t * k⁻¹.1) i i • Q :=
    row_mul_eq_smul_of_commute hk ht i
  have hQA : Q * A = d i • Q := by simpa [hk.eq] using hQ (.refl A)
  have hℓ : (‖d i‖.log : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.2 (h_ne hQA)) h_root)
  have h_lip (a b : GInf E s) : |H (a * b) - H a| ≤ ∏ v, ‖(b v).1.1‖ :=
    (abs_log_norm_mul_sub_le hQ_ne w a b).trans ((le_prod_opNorm b).2 w)
  have h_cent (t : U V.J) (ht : Commute γ t) :
      ∃ r : ℝ, ∀ y, H ((V.ratEmbed t).1 * y) = r + H y := by
    have h_comm : Commute ((V.ratEmbed t).1 w).1.1 A :=
      congrArg (fun g : G E s ↦ (g.1 w).1.1) (ht.map V.ratEmbed).symm.eq
    exact ⟨_, hH (hQ h_comm)⟩
  have h_mul_zero : (‖d i‖.log : ℂ) * V.orbitalIntegral e φ γ = 0 :=
    V.mul_orbitalIntegral_eq_zero hB φ he hγ (by fun_prop) h_lip (hH hQA) h_cent
  exact (mul_eq_zero.1 h_mul_zero).resolve_left hℓ

/-- An irreducible polynomial `R` whose `i`-th complex root at the infinite place `w` lies off the
unit circle does not contribute to the geometric side for `e ⊗ φ` (the integral over `Γ \ G` of the
terms of the rational points with characteristic polynomial `R` is zero). Here `e` is a cusp kernel
of order `B ≥ 13 n ^ 3`. -/
theorem geometricSide_singleton_eq_zero_of_norm_ne_one [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e) {R : E[X]} (hR : Irreducible R)
    {w : InfinitePlace E} {i : n} (h_root : ‖numberedRoots (Φ w) R i‖ ≠ 1) :
    V.geometricSide hB he {R} φ = 0 := by
  have h_class (c : FrameClass E n) : V.classIntegral e φ R c = 0 := by
    by_contra hc
    obtain ⟨γ, rfl, rfl⟩ := V.exists_frameClass_eq_of_classIntegral_ne_zero hc
    rw [(V.orbitalIntegral_unfold hB φ he.decay he.continuous.measurable hR).2] at hc
    exact hc (V.orbitalIntegral_eq_zero hB φ he hR h_root)
  refine (V.hasSum_classIntegral hB φ he.decay he.continuous.measurable hR).unique ?_
  rw [_root_.funext h_class]
  exact hasSum_zero

/-! ### All roots on the unit circle -/

/-- A rational point `γ` is an elliptic similitude of `V.J` with multiplier `1` if its
characteristic polynomial is irreducible with all complex roots on the unit circle. -/
lemma isEllipticSimilitude_of_norm_eq_one {γ : U V.J} (hγ : Irreducible (γ : GL n E).val.charpoly)
    (h_norm : ∀ (w : InfinitePlace E) (i : n),
      ‖numberedRoots (Φ w) (γ : GL n E).val.charpoly i‖ = 1) :
    IsEllipticSimilitude 1 γ V.J := by
  refine ⟨hγ, one_ne_zero, by simp [← mem_U], fun w r hr ↦ ?_⟩
  rw [roots_eq_map_numberedRoots hγ.separable] at hr
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hr
  simp [mul_conj', h_norm]

/-- Splitting of an orbital integral into real and finite factors, for the product
`typeKernel l s` of the discrete series kernels of parameters `l w`. Let the rational point `γ` be
conjugate by `g` to `(t, y)`, and let `β` be a function on `G_f` such that `x ↦ β (g⁻¹ x)_f` is a
cutoff (a weight of sum one on each orbit) for the rational centraliser of `γ`. Then `I_γ` is the
product of the real orbital integrals at the `t w` and the finite orbital integral at `y`, which is
written with `β`. -/
theorem orbitalIntegral_eq_prod_mul (φ : TestFunction (Gf E n)) {l : InfinitePlace E → n → ℤ}
    (hl : Measurable (typeKernel l s)) {γ : U V.J} {g : G E s} {t : GInf E s} {y : Gf E n}
    (hγ : V.ratEmbed γ = g * (t, y) * g⁻¹) {β : Gf E n → ℝ≥0∞}
    (hβ : IsCutoff (Measure.count : Measure ((centralizer {γ}).map V.ratEmbed))
      fun x : G E s ↦ β (g⁻¹ * x).2) :
    V.orbitalIntegral (typeKernel l s) φ γ =
      (∏ w : InfinitePlace E, ∫ h : USign s, (toHCParam s (l w)).dsKernel (h⁻¹ * t w * h)) *
        ∫ v : Gf E n, (β v).toReal • (φ : Gf E n → ℂ) (v⁻¹ * y * v) := by
  -- Insert the cutoff, translate by `g`, and split `G` into its real and finite parts.
  rw [orbitalIntegral,
    hβ.integral_orbitMeasure (fun u ↦ V.fixesLeft_orbitalIntegrand (typeKernel l s) φ γ _ u.2)
      (V.measurable_orbitalIntegrand hl φ γ),
    ← integral_fintype_prod_eq_prod, ← integral_prod_mul, ← integral_mul_left_eq_self _ g]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [typeKernel, orbitalIntegrand, hγ, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left,
    Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply,
    mul_smul_comm]

/-- Let `y` be an elliptic isometry (multiplier `1`) of a form with Gram matrix `1` in the finite
frame `x` and the sign `s i` on the eigenline of the root `z w (σ w i)`. Then there is a space of
signs `s` with finite frame `x` in which `y` is an isometry, with real component
`diag(z w ∘ σ w)` at each place `w`. -/
lemma exists_ratEmbed_eq_diagTorus {x : GL n (𝔸f E)} {y : GL n E} {σ : InfinitePlace E → Perm n}
    (hx : HasSignType (fun w : InfinitePlace E ↦ s ∘ (σ w).symm) 1 y {1} x)
    {z : InfinitePlace E → n ↪ Circle}
    (hz : ∀ (w : InfinitePlace E) (i : n), (z w i : ℂ) = numberedRoots (Φ w) y.val.charpoly i) :
    ∃ W : Space E n s, W.xFin = x ∧
      ∃ hy : y ∈ U W.J, ∀ w : InfinitePlace E,
        (W.ratEmbed ⟨y, hy⟩).1 w = diagTorus s (z w ∘ σ w) := by
  obtain ⟨β, h_ell, h_frame, h_pos⟩ := hx
  -- At each infinite place an eigenbasis of `y`, in the order `σ w`, has Gram matrix
  -- `signMatrix s`.
  have h_basis (w : InfinitePlace E) : ∃ k : GL n ℂ, k.1ᴴ * β.map (Φ w) * k = signMatrix s ∧
      k⁻¹.1 * y.1.map (Φ w) * k = diagonal fun i ↦ numberedRoots (Φ w) y.1.charpoly (σ w i) := by
    obtain ⟨k, d, -, h_pos_iff, h_signs⟩ := exists_eigenbasis_diag_form h_ell w (σ w)
    have h_sign (i : n) : 0 < d i * s i := by
      simpa only [eval_interpolate_univ_node, Function.comp_apply, symm_apply_apply]
        using (h_pos_iff _).1 (h_pos w) i
    exact h_signs s h_sign
  choose k h_gram h_eigen using h_basis
  let W : Space E n s :=
    { J := β
      x := mkAdelicGL (k, x)
      gram_point := gram_mkAdelicGL h_gram h_frame }
  have hy : y ∈ U β := by simpa [mem_U] using h_ell.conjTranspose_mul_mul
  refine ⟨W, rfl, hy, fun w ↦ ?_⟩
  have h_point : W.x.map (evalInf w) = k w := rfl
  have h_torus : (diagTorus s (z w ∘ σ w)).1.1 =
      diagonal fun i ↦ numberedRoots (Φ w) y.1.charpoly (σ w i) := by
    simp only [← hz]
    rfl
  ext : 2
  rw [h_torus, coe_ratEmbed_fst, h_point, h_eigen w]

/-- If the finite frames of two spaces conjugate the rational centraliser of `y` in the same way,
then the image in `G_f` of the centraliser of `y` in the first unitary group lies in that for the
second. -/
lemma map_embFin_centralizer_le {s' : n → ℤˣ} (W : Space E n s') {y : GL n E} (hy : y ∈ U V.J)
    (hy' : y ∈ U W.J) (h_conj : ∀ a : GL n E, Commute y a →
      V.xFin⁻¹ * toFinGL a * V.xFin = W.xFin⁻¹ * toFinGL a * W.xFin) :
    (centralizer {⟨y, hy⟩}).map V.embFin ≤ (centralizer {⟨y, hy'⟩}).map W.embFin := by
  rintro _ ⟨⟨a, ha⟩, h_cent, rfl⟩
  have h_comm : Commute y a := (Subtype.ext_iff.1 (mem_centralizer_singleton_iff.1 h_cent)).symm
  -- `a` is an isometry of `V` or `W` exactly if its conjugate by the frame is unitary.
  have ha' : a ∈ U W.J := by
    rwa [mem_U, ← W.mem_U_one_iff_gram_eq gram_xFin, ← h_conj a h_comm,
      V.mem_U_one_iff_gram_eq gram_xFin]
  refine ⟨⟨a, ha'⟩, mem_centralizer_singleton_iff.2 (Subtype.ext h_comm.symm), ?_⟩
  simp [Gf.val_ext_iff, coe_embFin, h_conj a h_comm]

/-- If the finite frames of two spaces conjugate the rational centraliser of `y` in the same way,
then the centralisers of `y` in the two unitary groups have the same image in `G_f`. -/
lemma map_embFin_centralizer_eq {s' : n → ℤˣ} (W : Space E n s') {y : GL n E} (hy : y ∈ U V.J)
    (hy' : y ∈ U W.J) (h_conj : ∀ a : GL n E, Commute y a →
      V.xFin⁻¹ * toFinGL a * V.xFin = W.xFin⁻¹ * toFinGL a * W.xFin) :
    (centralizer {⟨y, hy⟩}).map V.embFin = (centralizer {⟨y, hy'⟩}).map W.embFin :=
  (V.map_embFin_centralizer_le W hy hy' h_conj).antisymm
    (W.map_embFin_centralizer_le V hy' hy fun a ha ↦ (h_conj a ha).symm)

/-- The inverse of a group isomorphism `f` maps the centraliser of `f a` onto that of `a`. -/
lemma map_symm_centralizer_singleton {M N : Type*} [Group M] [Group N] (f : M ≃* N) (a : M) :
    (centralizer {f a}).map f.symm.toMonoidHom = centralizer {a} := by
  ext b
  rw [Subgroup.mem_map_equiv, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff,
    MulEquiv.symm_symm, ← map_mul, ← map_mul, f.apply_eq_iff_eq]

/-- Let `E` contain the 5040th roots of unity. Let `y` be an elliptic isometry of a positive form
with orthonormal finite frame `u` (`HasSignType 1 1 y {1} u`), and let `z w` list the roots of its
characteristic polynomial at the place `w`. There is a number `c`, the finite orbital integral of
`φ`, with the following property. Suppose `typeKernel l s`, the product over `w` of the discrete
series kernels `dsKernel` for the parameters `l w`, is a cusp kernel of order `B ≥ 13 n ^ 3`.
Suppose `y` is an elliptic isometry of a form with orthonormal finite frame `x` and signs `s` at the
roots in the order `σ`. Suppose also that `x` conjugates the rational centraliser of `y` as `u`
does. Then on a space `V` of signs `s`, `V.classIntegral` of the class of `(x, y)` is `c` times the
product over `w` of the integrals over `U(diag s)` of `dsKernel` at conjugates of
`diag(z w ∘ σ w)`. -/
theorem exists_classIntegral_eq [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) [HasPrimitiveRoot5040 E] {u : GL n (𝔸f E)} {y : GL n E}
    (hu : HasSignType 1 1 y {1} u) {z : InfinitePlace E → n ↪ Circle}
    (hz : ∀ (w : InfinitePlace E) (i : n), (z w i : ℂ) = numberedRoots (Φ w) y.val.charpoly i) :
    ∃ c : ℂ, ∀ {s : n → ℤˣ} (V : Space E n s) {l : InfinitePlace E → n → ℤ}
      {σ : InfinitePlace E → Perm n} {x : GL n (𝔸f E)}, IsCuspKernel B (typeKernel l s) →
      HasSignType (fun w : InfinitePlace E ↦ s ∘ (σ w).symm) 1 y {1} x →
      (∀ a : GL n E, Commute y a → u⁻¹ * toFinGL a * u = x⁻¹ * toFinGL a * x) →
      V.classIntegral (typeKernel l s) φ y.val.charpoly (frameClass (x, y)) =
        (∏ w : InfinitePlace E, ∫ h : USign s,
          (toHCParam s (l w)).dsKernel (h⁻¹ * diagTorus s (z w ∘ σ w) * h)) * c := by
  -- The constant is the finite orbital integral in the definite space `W₀` with frame `u`.
  obtain ⟨W₀, rfl, hy₀, -⟩ := exists_ratEmbed_eq_diagTorus (s := 1) (σ := 1) hu hz
  -- The centraliser is cut with `W₀.Γf`, which contains it, so that it is seen to be discrete.
  obtain ⟨β, hβ_meas, hβ⟩ : ∃ β : Gf E n → ℝ≥0∞, IsCutoff
      (Measure.count : Measure ↥(W₀.Γf ⊓ (centralizer {⟨y, hy₀⟩}).map W₀.embFin)) β :=
    (hasCutoff_count _).out
  refine ⟨∫ v, (β v).toReal • φ.1 (v⁻¹ * W₀.embFin ⟨y, hy₀⟩ * v),
    fun {s} V l σ x he hx same_conj ↦ ?_⟩
  -- `W` is a space of signs `s` with frame `x` in which `y` is diagonal at infinity.
  obtain ⟨W, rfl, hy, h_diag⟩ := exists_ratEmbed_eq_diagTorus hx hz
  -- Landherr: `b` is a rational isometry from `W.J` to `V.J`, and conjugation by `b` becomes
  -- conjugation by `g ∈ G` under the embeddings.
  obtain ⟨b, g, hb, -, emb_conj⟩ := V.exists_x_eq_and_ratEmbed_conj_eq W
  set conj : U W.J ≃* U V.J := U.conj b hb
  let γ : U V.J := conj ⟨y, hy⟩
  have class_eq : frameClass (V.xFin, γ.1) = frameClass (W.xFin, y) :=
    frameClass_eq_iff.2 ⟨b, (V.mem_U_one_iff_gram_eq gram_xFin).2 hb, rfl⟩
  -- By `same_conj`, `y` and its centraliser have the same finite images for `W₀` and for `W`.
  have embf_eq : W₀.embFin ⟨y, hy₀⟩ = W.embFin ⟨y, hy⟩ := by
    simp [Gf.val_ext_iff, coe_embFin, same_conj]
  have centralizer_eq : W₀.Γf ⊓ (centralizer {⟨y, hy₀⟩}).map W₀.embFin =
      (centralizer {γ}).map (W.embFin.comp conj.symm) := by
    rw [inf_eq_right.2 (map_le_range _ _), W₀.map_embFin_centralizer_eq W hy₀ hy same_conj,
      ← map_symm_centralizer_singleton conj, Subgroup.map_map]
    rfl
  -- So `β` of the finite part of `g⁻¹ x` is a cutoff for the centraliser of `γ` in `V`.
  have cutoff : IsCutoff (Measure.count : Measure ((centralizer {γ}).map V.ratEmbed))
      fun x : G E s ↦ β (g⁻¹ * x).2 := by
    refine ⟨by fun_prop, fun x ↦ ?_⟩
    have emb_eq (a : U V.J) : V.ratEmbed a = g * W.ratEmbed (conj.symm a) * g⁻¹ := by
      rw [← emb_conj, MulEquiv.apply_symm_apply]
    rw [← hβ (g⁻¹ * x).2, centralizer_eq, lintegral_count, lintegral_count]
    calc _ = ∑' a : centralizer {γ}, β (g⁻¹ * (V.ratEmbed a * x)).2 :=
          tsum_image (fun t : G E s ↦ β (g⁻¹ * (t * x)).2) V.ratEmbed_injective.injOn
      _ = ∑' a : centralizer {γ}, β (W.embFin (conj.symm a) * (g⁻¹ * x).2) := by
          simp [embFin, mul_assoc, emb_eq]
      _ = ∑' t : (centralizer {γ}).map (W.embFin.comp conj.symm), β (t • (g⁻¹ * x).2) :=
          (tsum_image (fun t : Gf E n ↦ β (t * (g⁻¹ * x).2))
            (W.fact_embFin_injective.1.comp conj.symm.injective).injOn).symm
  have h_poly : γ.1.1.charpoly = y.1.charpoly := by simp [γ, conj]
  have h_irr : Irreducible γ.1.1.charpoly := by
    obtain ⟨_, h_ell, -⟩ := hu
    simpa only [h_poly] using h_ell.irreducible_charpoly
  have h_embed : V.ratEmbed γ =
      g * (fun w ↦ diagTorus s (z w ∘ σ w), W₀.embFin ⟨y, hy₀⟩) * g⁻¹ := by
    rw [emb_conj, embf_eq, ← _root_.funext h_diag]
    rfl
  have h_unfold : V.classIntegral (typeKernel l s) φ (γ : Matrix n n E).charpoly
      (frameClass (V.xFin, (γ : GL n E))) = V.orbitalIntegral (typeKernel l s) φ γ :=
    (V.orbitalIntegral_unfold hB φ he.decay he.continuous.measurable h_irr).2
  rw [← class_eq, ← h_poly, h_unfold,
    V.orbitalIntegral_eq_prod_mul φ he.continuous.measurable h_embed cutoff]

/-- Matching the classes. Let `E` contain the 5040th roots of unity, and let `ε`, `ε'` be families
of signs, each with product `1`. There is a permutation `f` of the classes of pairs (finite frame,
rational matrix) that carries those with polynomial `R` and signs `ε` onto those with polynomial
`R` and signs `ε'`. If `(u, y)` has the signs `ε` (`y` is an elliptic isometry, with the signs `ε`
on its eigenlines, of a form with orthonormal frame `u`), then `f` sends its class to the class of
a pair `(x, y)` with signs `ε'` such that `u` and `x` conjugate the rational centraliser of `y` in
the same way. -/
theorem exists_perm_signedClasses [HasPrimitiveRoot5040 E] {ε ε' : InfinitePlace E → n → ℤˣ}
    (hε : ∏ w : InfinitePlace E, ∏ i : n, ε w i = 1)
    (hε' : ∏ w : InfinitePlace E, ∏ i : n, ε' w i = 1) (R : E[X]) :
    ∃ f : Perm (FrameClass E n), f '' signedClasses R ε = signedClasses R ε' ∧
      ∀ (u : GL n (𝔸f E)) (y : GL n E) (_hu : HasSignType ε 1 y {1} u),
        ∃ x : GL n (𝔸f E), HasSignType ε' 1 y {1} x ∧
          f (frameClass (u, y)) = frameClass (x, y) ∧
          ∀ a : GL n E, Commute y a → u⁻¹ * toFinGL a * u = x⁻¹ * toFinGL a * x := by
  -- The frame is moved by an adelic matrix `Z y` that commutes with the centraliser of `y` and
  -- changes the signs by `ε / ε'`.
  have h_prod : ∏ w, ∏ i, (ε'⁻¹ * ε) w i = 1 := by simp [prod_mul_distrib, hε, hε']
  obtain ⟨f, hf⟩ := exists_hasSignType_mul_iff (fun _ : Unit ↦ ε'⁻¹ * ε) (fun _ ↦ h_prod) (U 1)
  have h_move (y : GL n E) : ∃ Z : GL n (𝔸f E),
      (∀ u, HasSignType ε 1 y {1} u ↔ HasSignType ε' 1 y {1} (Z * u)) ∧
      (∀ a, Commute y a → Commute (toFinGL a) Z) ∧
      ∀ u, f (frameClass (u, y)) = frameClass (Z * u, y) := by
    obtain ⟨Z, h_sign, h_comm, h_map⟩ := hf y ()
    refine ⟨Z, fun u ↦ ?_, h_comm, fun u ↦ h_map ⟦u⟧⟩
    simpa using h_sign 1 ε' {1} u
  choose Z h_iff h_comm h_class using h_move
  refine ⟨f, Set.Subset.antisymm ?_ ?_, fun u y hu ↦
    ⟨Z y * u, (h_iff y u).1 hu, h_class y u, fun a ha ↦ ?_⟩⟩
  · rintro _ ⟨_, ⟨u, y, hy, hu, rfl⟩, rfl⟩
    exact ⟨Z y * u, y, hy, (h_iff y u).1 hu, (h_class y u).symm⟩
  · rintro _ ⟨x, y, hy, hx, rfl⟩
    exact ⟨_, ⟨(Z y)⁻¹ * x, y, hy, (h_iff y _).2 (by simpa using hx), rfl⟩, by simp [h_class]⟩
  · simp only [_root_.mul_inv_rev, mul_assoc, (h_comm y a ha).left_comm, inv_mul_cancel_left]

omit [DecidableEq n] in
/-- If the number of infinite places is even, a family of signs that is a rearrangement of the same
`s` at each place has product `1`. -/
lemma prod_prod_comp_symm_eq_one (hE : Even (Core.numInfPlaces E)) (s : n → ℤˣ)
    (σ : InfinitePlace E → Perm n) :
    ∏ w : InfinitePlace E, ∏ i : n, (s ∘ (σ w).symm) i = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, card (InfinitePlace E) = m + m := hE
  have h_place (w : InfinitePlace E) : ∏ i, (s ∘ (σ w).symm) i = ∏ i, s i := (σ w).symm.prod_comp s
  simp only [h_place, prod_const, card_univ, hm, pow_add, Int.units_mul_self]

/-- Let `E` contain the 5040th roots of unity and have an even number of infinite places, and let
`z` be the numbered roots of `R`, on the unit circle. There is a number `c` with the following
property. On every space, suppose the product `typeKernel l s` of the discrete series kernels is a
cusp kernel of order `B ≥ 13 n ^ 3`. Then the contributions of the classes with polynomial `R` and
signs `s` in the order `σ` of the roots add up to the product of the real orbital integrals times
`c`. These classes are `signedClasses`: classes of pairs `(x, y)` with `y` an elliptic isometry of
characteristic polynomial `R`, with those signs on its eigenlines, of a form for which `x` is an
orthonormal frame. -/
theorem exists_tsum_signedClasses_eq [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) [HasPrimitiveRoot5040 E] (hE : Even (Core.numInfPlaces E))
    {R : E[X]} {z : InfinitePlace E → n ↪ Circle}
    (hz : ∀ (w : InfinitePlace E) (i : n), (z w i : ℂ) = numberedRoots (Φ w) R i) :
    ∃ c : ℂ, ∀ {s : n → ℤˣ} (V : Space E n s) {l : InfinitePlace E → n → ℤ},
      IsCuspKernel B (typeKernel l s) → ∀ σ : InfinitePlace E → Perm n,
      ∑' a : signedClasses R fun w : InfinitePlace E ↦ s ∘ (σ w).symm,
          V.classIntegral (typeKernel l s) φ R a =
        (∏ w : InfinitePlace E, ∫ h : USign s,
          (toHCParam s (l w)).dsKernel (h⁻¹ * diagTorus s (z w ∘ σ w) * h)) * c := by
  -- Match the classes with those of signs `1`, and add up their finite orbital integrals `C a`.
  have h_repr (a : signedClasses (n := n) R 1) : ∃ (u : GL n (𝔸f E)) (y : GL n E),
      y.1.charpoly = R ∧ HasSignType 1 1 y {1} u ∧ frameClass (u, y) = a := a.2
  choose u y h_poly h_sign h_rep using h_repr
  choose C hC using fun a ↦
    exists_classIntegral_eq hB φ (h_sign a) (z := z) (by simpa only [h_poly] using hz)
  refine ⟨∑' a, C a, fun {s} V l he σ ↦ ?_⟩
  obtain ⟨f, h_image, hf⟩ :=
    exists_perm_signedClasses (ε := 1) (by simp) (prod_prod_comp_symm_eq_one hE s σ) R
  rw [← h_image, tsum_image _ f.injective.injOn, ← tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  obtain ⟨x, hx, h_class, h_conj⟩ := hf (u a) (y a) (h_sign a)
  rw [← h_rep, h_class, ← hC a V he hx h_conj, h_poly]

/-- The class of an elliptic rational point `γ` has the signs `ε` exactly if the form of `V` has
these signs on the eigenlines of `γ`: at each infinite place `w` the matrix `V.J p(γ)` is positive
definite, where `p` takes the value `ε w i` at the `i`-th root. -/
lemma frameClass_mem_signedClasses_iff {γ : U V.J} (hγ : IsEllipticSimilitude 1 γ V.J)
    (ε : InfinitePlace E → n → ℤˣ) :
    frameClass (V.xFin, (γ : GL n E)) ∈ signedClasses (γ : GL n E).val.charpoly ε ↔
      ∀ w : InfinitePlace E,
        (V.J.map (Φ w) * aeval ((γ : GL n E).val.map (Φ w)) (Lagrange.interpolate univ
          (numberedRoots (Φ w) (γ : GL n E).val.charpoly) fun i : n ↦ (ε w i : ℂ))).PosDef := by
  refine ⟨?_, fun h_pos ↦ ⟨V.xFin, γ, rfl, ⟨V.J, hγ, by simp [gram_xFin], h_pos⟩, rfl⟩⟩
  rintro ⟨x, a, h_poly, ⟨β, -, h_frame, h_pos⟩, h_class⟩ w
  -- The rational matrix `g` that identifies the classes carries `V.J` to the form `β` of `a`.
  obtain ⟨g, hg, hgγ⟩ : ∃ g : GL n E, V.xFin⁻¹ * toFinGL g * x ∈ U 1 ∧ g * a * g⁻¹ = γ :=
    frameClass_eq_iff.1 h_class.symm
  obtain rfl : g.1ᴴ * V.J * g.1 = β := (V.mem_U_one_iff_gram_eq h_frame).1 hg
  -- Conjugation by `g` keeps positivity and turns the polynomial in `γ` into that in `a`.
  have h_conj : SemiconjBy (g.map (Φ w)).1 (a.1.map (Φ w)) (γ.1.1.map (Φ w)) := by
    simp [SemiconjBy, ← hgγ, ← Matrix.map_mul]
  have h_form : (g.1ᴴ * V.J * g.1).map (Φ w) =
      star (g.map (Φ w)).1 * V.J.map (Φ w) * (g.map (Φ w)).1 :=
    map_conjTranspose_mul_mul (Φ w) (by simp) g.1 V.J
  rw [← (g.map (Φ w)).isUnit.posDef_star_left_conjugate_iff, mul_assoc, mul_assoc,
    ← aeval_semiconj h_conj, ← h_poly, ← mul_assoc, ← mul_assoc, ← h_form]
  exact h_pos w

/-- At the infinite place `w` the frame `V.x` carries the form `V.J` to the diagonal matrix of the
signs `s`. -/
lemma gram_map_evalInf (w : InfinitePlace E) :
    (V.x.map (evalInf w)).valᴴ * V.J.map (Φ w) * (V.x.map (evalInf w)).val = signMatrix s := by
  have h_map : (V.x.1ᴴ * V.J.map toAdele * V.x.1).map (evalInf w) = signMatrix s := by
    simp [V.gram_point, stdForm, signMatrix]
  rwa [map_conjTranspose_mul_mul (evalInf w) fun _ ↦ rfl, Matrix.map_map] at h_map

/-- Let `γ` be an elliptic rational point of `V`. For a permutation `σ` take the polynomial with
value `s (σ⁻¹ i)` at the `i`-th eigenvalue of `γ` at `w`. The `σ` for which `V.J` times this
polynomial in `γ` is positive definite are as many as those that fix `s`. -/
lemma card_perm_posDef {γ : U V.J} (hγ : IsEllipticSimilitude 1 γ V.J) (w : InfinitePlace E) :
    Nat.card {σ : Perm n //
      (V.J.map (Φ w) * aeval ((γ : GL n E).val.map (Φ w)) (Lagrange.interpolate univ
        (numberedRoots (Φ w) (γ : GL n E).val.charpoly) fun i : n ↦ s (σ.symm i))).PosDef} =
      #{σ : Perm n | s ∘ σ = s} := by
  classical
  -- In an eigenbasis `k` of `γ` the form is `diagonal d`, and positivity is read off from `d`.
  obtain ⟨k, d, hd, h_pos, h_basis⟩ := exists_eigenbasis_diag_form hγ w 1
  have h_frame : (V.x.map (evalInf w))⁻¹.1ᴴ * signMatrix s * (V.x.map (evalInf w))⁻¹.1 =
      V.J.map (Φ w) := gram_inv_of_gram_eq (V.gram_map_evalInf w)
  -- The form is hermitian and invertible, so the `d i` are real and nonzero; `ε i` is their sign.
  obtain ⟨g, hg⟩ : ∃ g : GL n ℂ, g.1ᴴ * diagonal (fun i ↦ (s i : ℂ)) * g.1 = diagonal d :=
    ⟨_, gram_mul_of_gram_eq h_frame hd⟩
  have hd_unit : IsUnit (diagonal d) := by simp [← hg, Pi.isUnit_iff]
  have hd_herm : (diagonal d)ᴴ = diagonal d := by simp [← hg, Pi.star_def, mul_assoc]
  have hd_im (i : n) : (d i).im = 0 := conj_eq_iff_im.1 (by simpa using congrFun₂ hd_herm i i)
  have hd_re (i : n) : (d i).re ≠ 0 := fun h ↦
    ((isUnit_diagonal.1 hd_unit).apply i).ne_zero (Complex.ext h (hd_im i))
  let ε (i : n) : ℤˣ := if 0 < d i then 1 else -1
  have h_sign (i : n) (u : ℤˣ) : 0 < d i * u ↔ ε i = u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [ε]
    · simp [ε, Complex.lt_def, (hd_re i).le_iff_lt, hd_im i]
  -- By Sylvester's law `ε` is a rearrangement `s ∘ τ` of `s`.
  obtain ⟨k', hk', -⟩ := h_basis ε fun i ↦ (h_sign i _).2 rfl
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm n, ∀ i, s (τ i) = ε i :=
    sylvester_law_of_inertia (gram_mul_of_gram_eq h_frame hk')
  -- `σ` counts on the left iff `s ∘ σ⁻¹ = ε = s ∘ τ`, that is, iff `τ σ` fixes `s`.
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (subtypeEquiv (.mulLeft τ) fun σ ↦ ?_)
  rw [h_pos, σ.surjective.forall]
  simp only [Perm.coe_one, id, eval_interpolate_univ_node, h_sign, symm_apply_apply, ← hτ]
  exact funext_iff.symm

/-- The class of an elliptic rational point `γ` has the signs `s` in as many orders `σ` of the roots
as there are families, indexed by the infinite places, of permutations that fix `s`. -/
lemma card_mem_signedClasses {γ : U V.J} (hγ : IsEllipticSimilitude 1 γ V.J) :
    Nat.card {σ : InfinitePlace E → Perm n // frameClass (V.xFin, (γ : GL n E)) ∈
      signedClasses (γ : GL n E).val.charpoly fun w : InfinitePlace E ↦ s ∘ (σ w).symm} =
      ∏ _ : InfinitePlace E, #{σ : Perm n | s ∘ σ = s} := by
  simp only [V.frameClass_mem_signedClasses_iff hγ, Function.comp_apply]
  -- The condition is one condition on `σ w` for each place `w`.
  rw [← _root_.funext (V.card_perm_posDef hγ), ← Nat.card_pi, ← Nat.card_congr subtypePiEquivPi]

/-- Let the doubled Harish-Chandra parameters `l w` have gap at least `500 n³ + 10 n⁵` and let `z w`
be regular points of the compact torus. The sum over all orders `σ` of the products of the real
orbital integrals of the discrete series kernels is the number of families of permutations that fix
`s` times the product of the conjugate characters of the compact group `U(n)` at the `z w`. The
signs in Harish-Chandra's formula cancel because the number of infinite places is even. -/
lemma sum_prod_integral_dsKernel [Nonempty n] (hE : Even (Core.numInfPlaces E))
    {l : InfinitePlace E → n → ℤ}
    (h_gap : ∀ w : InfinitePlace E, (toHCParam s (l w)).HasLargeGap (10 * card n ^ 5))
    (z : InfinitePlace E → n ↪ Circle) :
    ∑ σ : InfinitePlace E → Perm n, ∏ w : InfinitePlace E, ∫ h : USign s,
        (toHCParam s (l w)).dsKernel (h⁻¹ * diagTorus s (z w ∘ σ w) * h) =
      (∏ _ : InfinitePlace E, #{σ : Perm n | s ∘ σ = s} : ℕ) *
        ∏ w : InfinitePlace E,
          star ((toHCParam 1 (l w)).lowestKType.kTypeChar (diagTorusK (z w))) := by
  let I (w : InfinitePlace E) (σ : Perm n) : ℂ :=
    ∫ h : USign s, (toHCParam s (l w)).dsKernel (h⁻¹ * diagTorus s (z w ∘ σ) * h)
  let ε : ℂ := (-1) ^ #(Orbital.oppositePairs s)
  have h_place (w : InfinitePlace E) : ε * ∑ σ, I w σ = #{σ : Perm n | s ∘ σ = s} *
      star ((toHCParam 1 (l w)).lowestKType.kTypeChar (diagTorusK (z w))) :=
    (Orbital.harish_chandra_degree_and_orbital (h_gap w)).2 (z w) (z w).injective
  have h_sign : ∏ _ : InfinitePlace E, ε = 1 := by
    rw [prod_const, ← pow_mul]
    exact (hE.mul_left _).neg_one_pow
  calc ∑ σ : InfinitePlace E → Perm n, ∏ w, I w (σ w)
      = ∏ w, ∑ σ, I w σ := (Fintype.prod_sum I).symm
    _ = ∏ w, ε * ∑ σ, I w σ := by rw [prod_mul_distrib, h_sign, one_mul]
    _ = _ := by simp only [h_place, prod_mul_distrib, Nat.cast_prod]

/-- Elliptic terms. Let `E` contain the 5040th roots of unity and have an even number of infinite
places, and let `R` be irreducible with all roots `z w i` on the unit circle. There is a number `c`,
independent of the space, its signs and `l`, such that for all parameters `l` with gap at least
`500 n³ + 10 n⁵` whose kernel is a cusp kernel of order `B ≥ 13 n ^ 3`, the integral over `Γ \ G` of
the terms with characteristic polynomial `R` is `c` times the product of the conjugate characters
of the compact group `U(n)`. -/
theorem exists_geometricSide_singleton_eq [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) [HasPrimitiveRoot5040 E] (hE : Even (Core.numInfPlaces E))
    {R : E[X]} (hR : Irreducible R) {z : InfinitePlace E → n ↪ Circle}
    (hz : ∀ (w : InfinitePlace E) (i : n), (z w i : ℂ) = numberedRoots (Φ w) R i) :
    ∃ c : ℂ, ∀ {s : n → ℤˣ} (V : Space E n s) {l : InfinitePlace E → n → ℤ}
      (he : IsCuspKernel B (typeKernel l s)),
      ∀ (_h_gap : ∀ w : InfinitePlace E, (toHCParam s (l w)).HasLargeGap (10 * card n ^ 5)),
      V.geometricSide hB he {R} φ =
        c * ∏ w : InfinitePlace E,
          star ((toHCParam 1 (l w)).lowestKType.kTypeChar (diagTorusK (z w))) := by
  classical
  obtain ⟨c, hc⟩ := exists_tsum_signedClasses_eq hB φ hE hz
  refine ⟨c, fun {s} V l he h_gap ↦ ?_⟩
  let I : FrameClass E n → ℂ := V.classIntegral (typeKernel l s) φ R
  let S (σ : InfinitePlace E → Perm n) : Set (FrameClass E n) :=
    signedClasses R fun w ↦ s ∘ (σ w).symm
  let N : ℕ := ∏ _ : InfinitePlace E, #{σ : Perm n | s ∘ σ = s}
  have hN : (N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun _ _ ↦ card_ne_zero.2 ⟨1, by simp⟩)
  have h_sum : HasSum I (V.geometricSide hB he {R} φ) :=
    V.hasSum_classIntegral hB φ he.decay he.continuous.measurable hR
  -- A class that contributes lies in `S σ` for exactly `N` values of `σ`.
  have h_count (a : FrameClass E n) : ∑ σ, (S σ).indicator I a = N * I a := by
    by_cases ha : I a = 0
    · simp [Set.indicator, ha]
    obtain ⟨γ, rfl, rfl⟩ := V.exists_frameClass_eq_of_classIntegral_ne_zero ha
    have h_ell : IsEllipticSimilitude 1 γ V.J :=
      V.isEllipticSimilitude_of_norm_eq_one hR fun w i ↦ by rw [← hz, Circle.norm_coe]
    have h_card : #{σ | frameClass (V.xFin, γ.1) ∈ S σ} = N := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact V.card_mem_signedClasses h_ell
    simp only [Set.indicator, ← sum_filter, sum_const, nsmul_eq_mul, h_card]
  have h_parts : HasSum (fun a ↦ ∑ σ, (S σ).indicator I a) (∑ σ, ∑' a : S σ, I a) :=
    hasSum_sum fun σ _ ↦ hasSum_subtype_iff_indicator.1 (h_sum.summable.subtype (S σ)).hasSum
  refine mul_left_cancel₀ hN ?_
  calc N * V.geometricSide hB he {R} φ
      = ∑ σ, ∑' a : S σ, I a := (h_sum.mul_left _).unique (by simpa only [h_count] using h_parts)
    _ = (∑ σ : InfinitePlace E → Perm n, ∏ w, ∫ h : USign s,
          (toHCParam s (l w)).dsKernel (h⁻¹ * diagTorus s (z w ∘ σ w) * h)) * c := by
        rw [sum_mul]
        exact sum_congr rfl fun σ _ ↦ hc V he σ
    _ = N * (c * ∏ w, star ((toHCParam 1 (l w)).lowestKType.kTypeChar (diagTorusK (z w)))) := by
        rw [sum_prod_integral_dsKernel hE h_gap z]
        ring

end Space

/-- Comparison of traces. Let the CM field `E` contain the 5040th roots of unity and have an even
number of infinite places, let `V`, `V'` be spaces of rank `n ≥ 2` over `E`, and let `l` be a family
of doubled Harish-Chandra parameters with gap at least `500 n³ + 10 n⁵` for the signs of both;
`typeKernel l s` is the product of their discrete series kernels. Let `K` be a level and `a` an
element of the group algebra of the finite adelic group. Suppose that the test function `a ⋆ 1_K`
is cuspidal at a split place `w`, and that the elements of its support are integral at `w'` with
`0` a simple root of the characteristic polynomial modulo `w'`. Then operators that act as `a` on
the forms of parameter `l` and level `K` on `V` and on `V'` have the same trace. -/
theorem trace_comparison_oai [Nonempty n] [HasPrimitiveRoot5040 E] (hE : Even (Core.numInfPlaces E))
    (hn : 2 ≤ card n) {s s' : n → ℤˣ} (V : Space E n s) (V' : Space E n s')
    {l : InfinitePlace E → n → ℤ}
    (h_gap : ∀ v : InfinitePlace E, (toHCParam s (l v)).HasLargeGap (10 * card n ^ 5))
    (h_gap' : ∀ v : InfinitePlace E, (toHCParam s' (l v)).HasLargeGap (10 * card n ^ 5))
    {K : Subgroup (Gf E n)} [hK : IsLevel K] {a : MonoidAlgebra ℂ (Gf E n)} {w w' : FinPlace E}
    (hw : w.IsSplit) (h_cusp : IsCuspidalAt hw (convIndicator hK.isOpen hK.isCompact a))
    (h_simple : ∀ g : Gf E n, (convIndicator hK.isOpen hK.isCompact a : Gf E n → ℂ) g ≠ 0 →
      HasSimpleZero (g.atPlace w'))
    {T : End ℂ (levelSpace (V.formRep (typeKernel l s)) K)}
    (hT : ∀ y : levelSpace (V.formRep (typeKernel l s)) K,
      (T y).val = (V.formRep (typeKernel l s)).asAlgebraHom a y.val)
    {T' : End ℂ (levelSpace (V'.formRep (typeKernel l s')) K)}
    (hT' : ∀ y : levelSpace (V'.formRep (typeKernel l s')) K,
      (T' y).val = (V'.formRep (typeKernel l s')).asAlgebraHom a y.val) :
    LinearMap.trace ℂ (levelSpace (V.formRep (typeKernel l s)) K) T =
      LinearMap.trace ℂ (levelSpace (V'.formRep (typeKernel l s')) K) T' := by
  -- Up to `vol K` each trace is the geometric side, a sum over characteristic polynomials `R`.
  let φ : TestFunction (Gf E n) := convIndicator hK.isOpen hK.isCompact a
  have hB : 13 * card n ^ 3 ≤ 10 * card n ^ 5 := by
    nlinarith [Nat.mul_le_mul_left (card n ^ 3) (Nat.pow_le_pow_left hn 2)]
  have he : IsCuspKernel (10 * card n ^ 5) (typeKernel l s) := isCuspKernel_typeKernel h_gap
  have he' : IsCuspKernel (10 * card n ^ 5) (typeKernel l s') := isCuspKernel_typeKernel h_gap'
  -- The terms of each polynomial `R` agree: elliptic terms match, the others are zero.
  have h_term (R : E[X]) : V.geometricSide hB he {R} φ = V'.geometricSide hB he' {R} φ := by
    by_cases hR : Irreducible R
    · by_cases h_norm : ∀ (v : InfinitePlace E) (i : n), ‖numberedRoots (Φ v) R i‖ = 1
      · let z (v : InfinitePlace E) : n ↪ Circle :=
          (numberedRoots (Φ v) R).codRestrict _ fun i ↦ mem_sphere_zero_iff_norm.2 (h_norm v i)
        obtain ⟨c, hc⟩ := Space.exists_geometricSide_singleton_eq hB φ hE hR (z := z) fun _ _ ↦ rfl
        rw [hc V he h_gap, hc V' he' h_gap']
      · obtain ⟨v, i, h_root⟩ : ∃ v i, ‖numberedRoots (Φ v) R i‖ ≠ 1 := by simpa using h_norm
        rw [V.geometricSide_singleton_eq_zero_of_norm_ne_one hB φ he hR h_root,
          V'.geometricSide_singleton_eq_zero_of_norm_ne_one hB φ he' hR h_root]
    · rw [V.geometricSide_singleton_eq_zero hB he h_cusp h_simple hR,
        V'.geometricSide_singleton_eq_zero hB he' h_cusp h_simple hR]
  refine mul_left_cancel₀ (ofReal_ne_zero.2 (measureReal_pos_of_isLevel K).ne') ?_
  calc volume.real (K : Set (Gf E n)) * LinearMap.trace ℂ _ T
      = V.geometricSide hB he .univ φ := V.volume_mul_trace_eq hB he hT
    _ = ∑' R : E[X], V.geometricSide hB he {R} φ := (V.hasSum_geometricSide hB he φ).tsum_eq.symm
    _ = ∑' R : E[X], V'.geometricSide hB he' {R} φ := tsum_congr h_term
    _ = V'.geometricSide hB he' .univ φ := (V'.hasSum_geometricSide hB he' φ).tsum_eq
    _ = volume.real (K : Set (Gf E n)) * LinearMap.trace ℂ _ T' :=
        (V'.volume_mul_trace_eq hB he' hT').symm

end New

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.trace_comparison_oai := @GRHReadable.New.trace_comparison_oai
