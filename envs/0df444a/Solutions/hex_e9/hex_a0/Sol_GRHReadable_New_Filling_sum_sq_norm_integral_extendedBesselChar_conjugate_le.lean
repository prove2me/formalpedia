-- Prove2me | solution 1 for GRHReadable.New.Filling.sum_sq_norm_integral_extendedBesselChar_conjugate_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:54:41.713671+00:00
-- url     : https://prove2.me/submissions/26873522-9201-4a22-bc0d-7eaf83fc6a63

import Mathlib
import Definitions.hex_a9.hex_07.Def_GRHReadableT112
import Definitions.hex_05.hex_9a.Def_GRHReadableT126
import Definitions.hex_24.hex_28.Def_GRHReadableT128
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral matrices over subrings: Smith normal form, Gelfand's condition and lattices

This file studies matrices over a commutative ring `A` that are integral with respect to a subring
`R`. The model is the ring of integral adeles inside the finite adeles. `New.IsIntMatrix R M` says
that all entries of `M` lie in `R`. The property `New.IsValuationPair R` says that of two elements
of `A` one divides the other over `R`, piece by piece along an idempotent of `R`. The file also
defines column lattices and indices of lattices, and studies principal congruence subgroups of
unitary groups.

## Main definitions and results

* `New.IsValuationPair.smith_normal_form`: a square matrix over `A` is diagonalized by row and
  column operations over a subring `R` that satisfies `New.IsValuationPair`.
* `New.exists_invTransposeGL_inv_eq`: for such a subring `O` of `R`, `gᵀ` lies in the double coset
  `GL n O * g * GL n O`.
* `New.IsHeckeFunction.heckeFun_adjoint`, `New.IsHeckeFunction.heckeFun_comm`: adjoints and
  commutativity of Hecke operators for `K = GL n O`, with `O` a valuation subring of a field.
* `New.submoduleIndex`, `New.denomIndex`: the relative index of two `R`-modules, and the index of
  the denominator of `a`. An infinite index is read as `0`.
* `New.colLattice`, `New.preimageLattice`: the span of the columns of `M`, and the vectors `M` makes
  integral.
* `New.unitaryLevel`: the principal congruence subgroup of the unitary group `New.U J`.

Notions from other files:
* `New.intGL n O`: for a subring `O` of `R`, the subgroup of `GL n R` of matrices that have,
  together with their inverse, all entries in `O`.
* `New.U J`: the unitary group of `J`, the `g` in `GL n R` with `gᴴ * J * g = J`.
* `New.heckeFun π K f`: the operator `∑ f g • π g`, summed over chosen representatives `g` of
  `G ⧸ K` (zero if infinitely many terms are nonzero).
* `New.IsHeckeFunction K f`: `f` is left and right `K`-invariant and supported on finitely many
  cosets `g K`.
* `New.levelSpace π K`: the vectors of the representation `π` that are fixed by `K`.

## Relation to the literature

Known result: Commutativity of the spherical Hecke algebra of GL_n. This file proves the case that
is used, by Gelfand's trick: over a valuation subring of a field the Hecke operators commute on
fixed vectors of a representation. Source: J. Tits, Reductive groups over local fields, Corvallis
1979, 3.3.3; T. Tamagawa, On the zeta functions of a division algebra, Ann. Math. 77 (1963).

Part of a known result: the valuation pairs and integral matrices of this file are groundwork for
Witt's extension theorem for unimodular hermitian lattices and for the Iwasawa decomposition (see
`Lib.Adelic.Witt.IwasawaDecomposition`).
-/

noncomputable section

/-!
## Generalised inverses and matrix factorisations over a field

* `New.exists_mul_add_mul_eq_one`: if the kernel of `x` lies in the column space of `y`, then
  `y * e + b * x = 1` for some matrices `e` and `b`.

`x.mulVecLin.range` is the column space of `x`.
-/

/-!
## Valuation pairs and cutting along idempotents

Cutting along an idempotent `e` of `A` replaces a matrix `g` by `e g + (1 - e)`.
-/

/-! ## Smith normal form over valuation pairs -/

/-!
## The inverse transpose and Gelfand's condition for GL_n at a place

The automorphism `g ↦ (gᵀ)⁻¹` of `GL n R`, written `transposeGL g⁻¹` (here `transposeGL g` is the
transpose `gᵀ` as an element of `GL n R`), preserves `GL n O`. When `O` satisfies
`New.IsValuationPair`, it sends `g⁻¹` into the double coset `GL n O * g * GL n O`. This is Gelfand's
condition for `K = GL n O`, where `O` is a valuation subring of a field.
-/

/-!
## Lattices over adelic pairs: indices, column lattices, unitary levels

* `New.IsAdelic`: the properties of `Ô ⊂ 𝔸f` that are used, as a class on `R ⊂ A`.
-/

namespace New

/-!
## Integral matrices, congruence subgroups of U(J), unimodular forms

`New.unitaryLevel R u J` is the group of integral isometries of `J` congruent to `1` modulo `u`. A
shape `𝔰` gives a number `ϱ` of hyperbolic planes and the index set of a middle space. For a Gram
matrix `T : 𝔰.Form A` of the middle space, `T.splitGram` is the Gram matrix of its orthogonal sum
with the `ϱ` planes.

* `New.IsUnimodular.mem_unitaryLevel`: let `J` be unimodular, let `R` be stable under the
  involution, and let `u` lie in `R`. Then the congruence alone gives membership in the level.
-/

section UnimodularForms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex

variable {A l n μ : Type*} [CommRing A] {R : Subring A} {M : Matrix l μ A}
  [Fintype n] [DecidableEq n] {𝔰 : Shape} {k : GL n A}

variable {u : Aˣ} [StarRing A] {J : Matrix n n A} {T : 𝔰.Form A} {x : U J}

/-- The integral points of U(J), the level `1`, normalise the principal congruence subgroup of U(J)
of level u. -/
lemma conj_mem_unitaryLevel {y : U J} (hy : y ∈ unitaryLevel R 1 J) (hx : x ∈ unitaryLevel R u J) :
    y * x * y⁻¹ ∈ unitaryLevel R u J := by
  obtain ⟨hy_int, -⟩ := mem_unitaryLevel_def.1 hy
  obtain ⟨hx_int, hx_cong⟩ := mem_unitaryLevel_def.1 hx
  refine mem_unitaryLevel_def.2 ⟨mul_mem (mul_mem hy_int hx_int) (inv_mem hy_int), ?_⟩
  -- `u⁻¹ • (y x y⁻¹ - 1)` is `y (u⁻¹ • (x - 1)) y⁻¹`, a product of integral matrices.
  simpa [Matrix.mul_sub, Matrix.sub_mul] using
    (hy_int.isIntMatrix.mul hx_cong).mul hy_int.isIntMatrix_inv

/-! ### Congruence subgroups and unimodular forms -/

end UnimodularForms

/-!
## Functions of integral matrices and column lattices

* `New.liftIntegralFn`: a function of matrices over `B`, pulled back along `π : R → B` to integral
  matrices over `A` and extended by zero.
* `New.liftIntegralFn_mul`: multiplying the argument on both sides by invertible matrices over `R`
  corresponds to multiplying the argument of the function by their images under `π`.
-/

end New

/-!
## A duality step for common vectors of two flags

`New.exists_mulVec_eq_of_annihilator`: a duality statement. If every linear form that kills certain
columns of two matrices `P`, `P'` takes the same value on `P X` and `P' Y`, then `X` and `Y` can be
changed in the coordinates of those columns so that the two vectors become equal. It is used to pass
from a vector common to two flags at one level to a common vector one level higher.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.IdeleModulus
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The module of an idele, Haar measure scaling and the norm map on finite adeles

This file studies the module of an idele of a number field `E`, its relation to Haar measure, and
its behaviour under norms. Here `New.𝔸 E` has one copy of `ℂ` for each infinite place. The module
`New.ideleAbs` is therefore the product of the squared norms at the infinite places and of the norms
at the finite places. The generalised index `New.genIndex a` of a finite idele, defined through the
scaling of Haar measure, is the inverse of its module; it is `[Ô : a Ô]` when `a` is integral. For
an extension `L / K` of number fields, the algebra norm `New.adeleNorm` on finite adeles preserves
the module.

## Main definitions and results

* `New.ideleAbs`: the module is multiplicative, and it is a continuous positive character
  (`New.continuous_ideleAbs`, `New.ideleAbs_pos`).
* `New.ideleAbs_toAdele`: the product formula for the diagonal embedding `New.toAdele`, for a
  totally complex `E`.
* `New.finIdeleAbs`: the module `∏ ‖x_w‖` of a finite idele; `New.finIdeleAbs_principalIdele` is the
  finite part of the product formula.
* `New.genIndex_eq_inv_finIdeleAbs`, `New.genIndex_eq_inv_norm`: for a finite idele, or an element
  of `E_wˣ`, the index `New.genIndex` is the inverse of its module.
* `New.map_mulVec_haar_finAdele`, `New.volume_map_mulVec_adele`, `New.volume_map_mul_mul_adele`:
  pushing Haar measure forward along `x ↦ a x` or `x ↦ a x b` divides it by the module of the
  determinant of that map.
* `New.finIdeleAbs_adeleNorm`: the norm keeps the module `New.finIdeleAbs` of a finite idele.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E`, and the subring of those that are integral at
  every finite place.
* `New.FinPlace E`, `New.LocField w`: the finite places of `E` and the completion `E_w`; `w.q` is
  the order of the residue field at `w`, and `w.below K` is the place of a subfield `K` below `w`.
* `New.locIdele w x`: the finite idele with component `x` at `w` and `1` elsewhere.
* `New.idelesUnitOff S`: the finite ideles that are units at all places outside `S`.
* `New.genIndex a`: the inverse of the factor by which multiplication by a unit `a` scales Haar
  measure, and `0` for a non-unit.

## Relation to the literature

Known result: the module of an idele, the product formula and the scaling of Haar measure.

Part of a known result: functoriality of ideles under the norm map, restricted here to the module
and to supports.
-/

/-!
## The module of an idele and the product formula

* `New.ideleAbs_star`, `New.ideleAbs_eq_one_of_mem_unitary`: for a CM field, the module is invariant
  under conjugation, and unitary ideles have module `1`.
-/

/-!
## Scaling of Haar measure by the module

The index `New.genIndex` is first compared with the module. Both are multiplicative, so at a single
place `w` it is enough, by `New.eq_norm_inv_of_uniformizer`, to treat uniformisers, whose index is
the order `w.q` of the residue field.

Conventions: `v` is the multiplicative valuation, `exp (-1)` on uniformisers.
-/

section AdelicModulus

open _root_.NumberField _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.Measure _root_.MeasureTheory.Measure _root_.WithZero _root_.Valued _root_.LinearMap _root_.MeasureTheory.Measure.LinearMap _root_.Units _root_.NumberField.Units _root_.GRHReadable.Valuation _root_.Valuation _root_.Valuation.IsUniformizer _root_.Valuation.IsRankOneDiscrete _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.NumberField.FinitePlace _root_.Algebra

namespace New

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E}

/-! ### Valuations and absolute values at a finite place -/

/-! ### The module of a finite idele -/

/-! ### The generalised index as the inverse of the module -/

/-- The generalised index `genIndex` of an element of `E_wˣ`, the inverse of the factor by which it
scales Haar measure on `E_w`, is the inverse of its absolute value. -/
lemma genIndex_eq_inv_norm (a : (LocField w)ˣ) : genIndex a.val = ‖a.val‖⁻¹ := by
  -- A uniformiser `x` generates the maximal ideal of the local integers, so its index is the order
  -- of the residue field.
  refine eq_norm_inv_of_uniformizer (genIndex.toMonoidHom.comp (coeHom _)) fun {x} hx ↦ ?_
  change genIndex x.val = w.q
  have hx_int : x.val ∈ LocInt w := show v x.val ≤ 1 by simp +decide [hx]
  have h_max : IsLocalRing.maximalIdeal (LocInt w) = Ideal.span {⟨x.val, hx_int⟩} :=
    is_generator (π := ⟨x.val, hx_int⟩) <| show v.IsUniformizer x.val by
      simp [IsUniformizer.iff, generator_eq_exp_neg_one_of_mem_range ⟨x.val, hx⟩, hx]
  calc genIndex x.val = Nat.card (LocInt w ⧸ Ideal.span {(⟨x.val, hx_int⟩ : LocInt w)}) :=
      genIndex_eq_card (Valued.isOpen_valuationSubring _) (isCompact_LocInt w) hx_int x.isUnit
    _ = Nat.card (LocInt w ⧸ IsLocalRing.maximalIdeal (LocInt w)) := by rw [h_max]
    _ = w.q := Nat.cast_inj.2 (card_ResField w)

/-! ### Linear maps and Haar measure -/

end New

end AdelicModulus

/-!
## The generalised index of a field element

* `New.genIndex_natCast`: for a natural number `k` and a CM field `E` it is `(k ^ r) ^ 2`, with
  `r` the number of infinite places of `E`.
-/

/-!
## The norm map on finite adeles

For an extension `L / K` of number fields the finite adeles of `L` are a finite free module over
those of `K` (`New.adeleBasis`), so they have an algebra norm `New.adeleNorm`. It is continuous and
extends the field norm, so identities can be checked on the dense field.
-/

/-!
## Preservation of the module by the norm, and local norms

* `New.norm_localNorm`, `New.v_localNorm`: for an idele with one component `y` at `w`
  (`New.locIdele`), the norm at the place below has absolute value `‖y‖` and valuation `v y ^ f`,
  where `f` is the residue degree.

The local statements follow from the global one, which rests on the product formula and the
finiteness of the class group.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.SemilocalProducts
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of completions at finite sets of places and approximation of adeles by elements of E

Let `S` be a finite set of finite places of the number field `E`. The ring `New.LocProd S` is the
product of the completions `E_w` for `w ∈ S`, and `O` is the product of their rings of integers. The
file relates `New.LocProd S` to the finite adeles through the projection `New.evalPlaces S` and the
extension by zero `New.adeleOfLocal S`. It computes the projection of Haar measure and the
generalized index of an element of `New.LocProd S`, and it bounds the zeta function of `O`. For a CM
field `E` and `S` stable under conjugation it defines the involution of `New.LocProd S`.

## Main definitions and results

* `New.exists_principal_near_of_mem_differentIdeal`: approximation of an adele by an element of `E`.
* `New.integralOff`, `New.locProd_O_eq_map_evalPlaces`, `New.map_evalPlaces_restrict_volume`: the
  adeles integral off `S`, and the effect of the projection `New.evalPlaces S` on the integral
  adeles `New.Ô E` and on Haar measure.
* `New.idealZeta_locProd_le`, `New.genIndex_eq_inv_prod_norm`, `New.sqrt_genIndex_le_prod_norm`: the
  zeta function of `O` and the generalized index.

Notions from other files:
* `𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of those integral at every place.
* `New.LocField w`, `New.LocInt w`: the completion `E_w` at the finite place `w` and its integers.
* `New.genIndex a`: the inverse of the factor by which the unit `a` scales Haar measure, and `0` if
  `a` is not a unit.
* `Φ w`: the chosen complex embedding of `E` at the infinite place `w`, given by
  `New.PlaceEmbedding E`, which is part of `New.CMType E`.
* `New.HasPrimitiveRoot5040 E`: the CM field `E` contains a primitive `5040`-th root of unity.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` for sources.
-/

noncomputable section

/-!
## Effective approximation of adeles by elements of E

`New.exists_principal_near_of_mem_differentIdeal`: every adele of the CM field `E` differs from an
element of `E` by an adele that is integral at the finite places and of explicitly bounded size at
the infinite ones. The bound comes from the covering radius of the dual of the lattice `𝓞 E`.
-/

namespace New

/-!
## Projection to finitely many places and extension by zero

For a finite set `P` of finite places, `New.evalPlaces P` sends a finite adele to its components in
the product `New.LocProd P` of the completions at `P`, and `New.adeleOfLocal P` extends such
components by zero. Both are continuous, `evalPlaces P ∘ adeleOfLocal P` is the identity
(`New.evalPlaces_adeleOfLocal`), and `adeleOfLocal P ∘ evalPlaces P` is multiplication by the
idempotent `New.idem P` (`New.adeleOfLocal_evalPlaces`).
-/

/-!
## Measure, zeta function and generalized index of the product of completions

Here `O` is the subring `New.SemilocalField.O` of `New.LocProd S`, the product of the rings of
integers; it is compact, open and of volume one. The units of `New.LocProd S` embed openly into
`New.LocProd S` (`IsOpenUnits`). For `S` stable under conjugation, `New.LocProd S` has a continuous
involution, and `O` satisfies `New.IsAdelic` under `New.HasPrimitiveRoot5040 E`: it is open,
compact, stable under `star` and a valuation pair, and it contains a skew unit and an element of
norm `-1`.
-/

section SemilocalPlace

open _root_.GRHReadable.New.Filling _root_.NumberField _root_.NumberField.FinitePlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.Pi _root_.MeasureTheory.Pi _root_.Pointwise _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset

variable {E : Type} [Field E] [NumberField E] (S : Finset (FinPlace E))

/-- A finite adele lies in `integralOff S` if and only if its components at the places outside `S`
have valuation at most `1`. -/
lemma mem_integralOff {x : 𝔸f E} :
    x ∈ integralOff S ↔ ∀ w : FinPlace E, w ∉ S → v (x w) ≤ 1 := by
  simp [integralOff, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]

@[simp]
lemma adeleOfLocal_mem_integralOff (x : LocProd S) : adeleOfLocal S x ∈ integralOff S :=
  (mem_integralOff S).2 fun w hw ↦ by simp [adeleOfLocal_apply, hw]

/-- A finite adele is integral at all places if and only if its projection to the places in `S` lies
in the ring of integers `O` of `LocProd S` and it is integral outside `S`. -/
lemma mem_Ô_iff {x : 𝔸f E} :
    x ∈ Ô E ↔ evalPlaces S x ∈ (O : Subring (LocProd S)) ∧ x ∈ integralOff S := by
  rw [mem_O_locProd, mem_integralOff, mem_Ô]
  refine ⟨fun hx ↦ ⟨fun w ↦ hx w, fun w _ ↦ hx w⟩, fun ⟨h_in, h_off⟩ w ↦ ?_⟩
  by_cases hw : w ∈ S
  exacts [h_in ⟨w, hw⟩, h_off w hw]

/-! ### Zeta function and measure -/

/-! ### The generalized index and the product formula -/

/-- The generalized index `genIndex x` of `x` in the product of the completions at `S` (the inverse
of the factor by which `x` scales Haar measure) is the inverse of the product of the local norms of
`x`. Both sides are `0` if a component of `x` is zero. -/
lemma genIndex_eq_inv_prod_norm (x : LocProd S) : genIndex x = (∏ w : S, ‖x w‖)⁻¹ := by
  by_cases hx : IsUnit x
  · -- Both sides are the factor by which `u⁻¹` scales the volume of `∏ w, LocInt w`.
    obtain ⟨u, rfl⟩ := hx
    let B : ∀ w : S, Set (LocField w.val) := fun w ↦ LocInt w.val
    have h_scale : u⁻¹ • Set.univ.pi B = Set.univ.pi fun w : S ↦ MulEquiv.piUnits u⁻¹ w • B w :=
      Set.piMap_image_univ_pi (fun w x ↦ MulEquiv.piUnits u⁻¹ w • x) B
    calc genIndex u.val
      _ = (volume (u⁻¹ • Set.univ.pi B)).toReal := by
        simp [B, ← distribHaarChar_mul, volume_pi_pi, ← genIndex_eq_inv_distribHaarChar]
      _ = ∏ w : S, genIndex (MulEquiv.piUnits u w).val := by
        simp [h_scale, B, ← distribHaarChar_mul, volume_pi_pi, ← genIndex_eq_inv_distribHaarChar]
      _ = (∏ w : S, ‖u.val w‖)⁻¹ := (prod_congr rfl fun w _ ↦
        genIndex_eq_inv_norm (MulEquiv.piUnits u w)).trans (Finset.prod_inv_distrib _)
  · -- A non-unit has a zero component, and both sides vanish.
    obtain ⟨w, hw⟩ : ∃ w : S, x w = 0 := by simpa [Pi.isUnit_iff] using hx
    rw [genIndex.map_nonunit hx,
      prod_eq_zero (f := fun w : S ↦ ‖x w‖) (mem_univ w) (norm_eq_zero.2 hw), _root_.inv_zero]

/-! ### The involution -/

end SemilocalPlace

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.FinitePlaceDensity
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local measure bounds and local densities at a finite place

Local measure estimates at a finite place, and Fourier inversion for local densities near a
hermitian quadric. A finite place `New.Floors.IntegralPlace A` is a place `New.Floors.Place A` (a
ring with involution, Haar measure, modulus `modulus`, character `ψ`, an element `τ` with
`τ + star τ = 1`, a skew unit δ = `skewUnit` and a Haar measure ν = `skewMeasure` on the skew
elements) with a compact open ring of integers `R` of volume `1`.

## Main definitions and results

* `New.Floors.IntegralPlace.exists_content`, `New.Floors.IntegralPlace.contentIndex`: the content of
  a vector with a unit entry, and its index.
* `New.Floors.IntegralPlace.lintegral_contentIndex_pow_le`: if `New.idealZeta integers μ ≤ 2` and
  the dimension is large enough, the integral of a power of the index of a block of coordinates over
  the vectors v with βv integral is at most `New.idealZeta integers μ` times a power of
  `(modulus β)⁻¹`.
* `New.Floors.IntegralPlace.topEichler`, `New.Floors.IntegralPlace.orbitPoint_topEichler`: an
  explicit isometry `g` of `T.splitGram` with `FloorGroups.orbitPoint 𝔰.top g` (that is `g⁻¹ z` for
  the last frame vector `z`) equal to `e`. With `l` the index of `z`, it is built from a vector `u`
  such that h(u, y) = `y l` for all `y` and `u l = 0`. The equation holds if h(e, e) = h(z, z) and
  `e l` is a unit.
* `New.Floors.IntegralPlace.ascConv_mconv_unfolding`: the mass of a coset of the congruence subgroup
  `New.unitaryLevel`.
* `New.Floors.IntegralPlace.setIntegral_eq_slab`,
  `New.Floors.Place.IsDisintegration.setLIntegral_slab`: orthogonality of characters reduces the cut
  double integral to the mass of a slab, and that mass is an integral of masses of quadrics.
* `New.Floors.IntegralPlace.integral_skewMeasure_eq_toReal_lintegral`,
  `New.Floors.IntegralPlace.enorm_localDensity_le`: let `f ≥ 0` be continuous of compact support.
  Let `J` be hermitian, let the measures `l b` on the quadrics disintegrate Haar measure along
  `x ↦ x* J x` (`New.Floors.Place.IsDisintegration`), and let `ψ` be trivial on traces. If the outer
  integral converges absolutely, the local density of `f` at `δ⁻¹ t` is the integral of `f` against
  `l t`. Its norm is always at most this integral.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.idealZeta`: The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a
  natural number s, with values in [0, ∞].
* `New.Shape.BesselIndex`: The index set of the basis e₁, …, e_ϱ, x_i (i in κ), z, e*₁, …, e*_ϱ.

## Relation to the literature

Known; see `Lib.SiegelWeil.OneVector.SiegelClassSum`, `Lib.Adelic.Adeles.Basic` and
`Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.Ring _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.SemilocalField

namespace IntegralPlace

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {𝔰 : Shape}

/-! ### Eichler maps to the last frame vector -/

variable {T : 𝔰.Form A} {e : 𝔰.BesselIndex → A} [IsHermitianUnit T.splitGram]

/-! ### Cosets of congruence subgroups -/

omit [IsHermitianUnit T.splitGram] in
lemma measurableSet_unitaryLevel {g : Aˣ} :
    MeasurableSet (unitaryLevel integers g T.splitGram : Set T.G) :=
  unitaryLevel_open_compact.1.measurableSet

omit [IsHermitianUnit T.splitGram] in
/-- For a subgroup `S`, the set `S K c⁻¹` is measurable, where `K` is the congruence subgroup of
level `g`. -/
lemma measurableSet_exists_mul_mem_level {g : Aˣ} {c : T.G} {S : Subgroup T.G} :
    MeasurableSet {y : T.G | ∃ n ∈ S, n * (y * c) ∈ unitaryLevel integers g T.splitGram} := by
  -- It is a union of translates of the open set `K`.
  rw [ofPred_exists]
  exact (isOpen_iUnion fun _ ↦
    .and (by simp) unitaryLevel_open_compact.1.preimage_of_continuous).measurableSet

/-- Unfolding at a finite place: let η be the ascending convolution `ascConv heisenbergMeasure j` of
the measures on the first `j` Heisenberg groups, K the congruence subgroup of level `g`, θ an
s-finite measure and c an element of the unitary group. Then (η∗θ)(K c⁻¹) = η(K)·θ(N K c⁻¹), with
N = `unipotentBelow j` the unipotent group on the floors below `j`. -/
theorem ascConv_mconv_unfolding {g : Aˣ} {c : T.G} {θ : Measure T.G} [SFinite θ] {j : ℕ} :
    (ascConv heisenbergMeasure j ∗ₘ θ) {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} =
      ascConv heisenbergMeasure j (SetLike.coe (unitaryLevel integers g T.splitGram)) *
        θ {y : T.G | ∃ u ∈ unipotentBelow j, u * (y *
          c) ∈ unitaryLevel integers g T.splitGram} := by
  -- Write both sides as integrals over `y` against `θ` and compare the integrands.
  have h_level : MeasurableSet {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} :=
    measurable_mul_const c measurableSet_unitaryLevel
  rw [mconv_apply_eq_lintegral h_level,
    ← lintegral_indicator_const measurableSet_exists_mul_mem_level]
  refine lintegral_congr fun y ↦ ?_
  rw [indicator]
  split_ifs with hy
  · -- The measure is invariant under right translation by `u`, and `x * u * y * c` lies in the
    -- congruence subgroup exactly when `x` does.
    obtain ⟨u, hu_mem, hu_level⟩ := hy
    have h_inv : ascConv heisenbergMeasure j ∗ₘ dirac u = ascConv heisenbergMeasure j :=
      (ascConv_heisenbergMeasure_invariant hu_mem).1
    nth_rw 1 [← h_inv, mconv_dirac]
    simp [(measurableEmbedding_mulRight u).map_apply, mul_assoc, mul_mem_cancel_right hu_level]
  · -- The measure is carried by `unipotentBelow j`, which does not meet the set in question.
    have h_notMem : ∀ x ∈ T.unipotentBelow j, x * y * c ∉ unitaryLevel integers g T.splitGram := by
      simpa [mul_assoc] using hy
    exact compl_mem_ae_iff.1 (ae_ascConv_mem_unipotentBelow.mono h_notMem)

end IntegralPlace

/-! ### Fourier inversion for local densities -/

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Correlations
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.HyperbolicBasis end GRHReadable.New.Floors.HyperbolicBasis
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The scale, near points and partial correlations

The structure `New.Floors.Gauge` collects the few facts about a place that the estimates use. A
correlation is a kernel on pairs of points with a character law; integrating it over the floors from
`l` on gives the partial correlations. The letters G^(l), R^(l), U_(<l) are those of the head of
`New.Spanning.Frames.Lengths`, and K, M those of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.Gauge`, `New.Floors.Gauge.positionsOfSize`: a scale with its constant Λ =
  `Γ.loss`, and the close positions.
* `New.Floors.PlaceData.IsPairingKernel`, `New.Floors.PlaceData.partialCorrelation`: kernels and
  partial correlations.
* `New.Floors.PlaceData.weightedSquare`, `New.Floors.PlaceData.weightedSquareIntegral`: the second
  moments of one frame.
* `New.Floors.Gauge.isBalanced_of_isNear`: near points are balanced.

Notions from other files:
* `New.Floors.PlaceData`: the data of a place, among them the level M = `F.levelUnit`, the compact
  set K = `F.boxSet` of the unitary group G = `T.G`, and the set `F.positions` of the elements by
  which the second point of a pair differs from the first.
* `New.Floors.PlaceData.IsNear`: g is near at j if R^(j) g meets K, for R^(j) =
  `partialUnitriangularGroup j`.
* `New.Floors.PlaceData.floorMeasure`, `New.Floors.PlaceData.quotientMeasureFrom`: the measure of
  floor l on G^(l) = `floorGroup l`, and the convolution of the measures of the floors from l on.
* `New.Floors.Size`: a filtration `ofSize i` of the numbers by size; a vector or a matrix has size i
  if all its entries have.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.HyperbolicBasis _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m i j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x σ ξ : T.G}

/-- Let the Heisenberg element n = `heisenbergElem a t` have the parameters t = (ω, β) on floor a,
with ω extended by zero, and let τ = `element`. If (ν n - 1) e*_a / u has size i for some ν in
U_(<a) = `T.unipotentBelow a`, then ω / u and (β - τ ⟨ω, ω⟩) / u have size i. -/
lemma Size.mem_vecsOfSize_and_mem_ofSize_of_heisenbergElem {S : Size T} {u : Aˣ}
    {t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A}
    (h_column : ∃ ν ∈ T.unipotentBelow a, u⁻¹.val • (fun k : 𝔰.BesselIndex ↦
      ((ν * heisenbergElem a t).val.val - 1) k (eStar a)) ∈ S.vecsOfSize i) :
    u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1 ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2.val - element * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ
      T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ t.1) ∈ S.ofSize i := by
  obtain ⟨ν, hν, h_short⟩ := h_column
  have h_floor : heisenbergElem (T := T) a t ∈ floorGroup a :=
    (heisenbergElem_mem_floorUnipotent a t).1
  refine mem_vecsOfSize_of_congrBelow_heisenbergElem (congrBelow_sub_one_mulVec h_floor hν) ?_
  rwa [mulVec_single_one]

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.QuadricPlancherel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Plancherel's formula on quadrics

Cauchy–Schwarz in the fibres and Plancherel's formula in the orthonormal coordinates bound a Fourier
kernel between two quadrics. Along a Heisenberg group a partial correlation is a Fourier transform
in the next frame vector. The letters G^(l), R^(l), U_(<l), Y^(l) are those of the head of
`New.Spanning.Frames.Lengths`, and K, M those of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.Gauge.fourierSqNormLe_floorQuadricMeasure`: the kernel from the quadric of a floor to
  the same quadric or to the whole floor, by solving in two disjoint blocks.
* `New.Floors.Gauge.partialCorrelation_heisenbergElem_eq_integral`: the correlation along a
  Heisenberg group.
* `New.Floors.Gauge.parseval_heisenbergMeasure_le`: Parseval's inequality along a Heisenberg group.

Notions from other files:
* `F.partialCorrelation l k g y`: the correlation from floor l on, an integral of k(σ g, σ y).
* `F.IsPairingKernel l k d`: the rules obeyed by an orbital integral twisted by d.
* `orbitPoint b σ`: the vector σ⁻¹ f_b, for the b-th frame vector f_b; its law on floor b is
  `F.floorQuadricMeasure b`.
* `Γ.vecsOfSize i`, `Γ.HasMatrixSize i`: vectors and matrices all of whose entries have size i.
* `FourierSqNormLe`: a bound for the kernel ψ(ξ ⟨v, y⟩) on square norms.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors.Gauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.U _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x t q : T.G} {b : Fin 𝔰.n} (a : Fin 𝔰.ϱ) {k : T.G → T.G → ℂ}
  {d : T.G} {p : ℕ → Aˣ}

/-! ### Masses on the floors and Fourier kernels -/

/-- Bounded mass. The measure of the quadric of floor b is the image, under the basis
`F.floorBasis b`, of `quadricMeasure` for the hyperbolic pairs `FloorPairs b m` and the orthonormal
vectors ι, at some value β of the form. If the coordinate vectors of size 11 have mass at most M
for every β, then for every g the σ on floor b with σ g near at b + 1 (`F.IsNear`) have mass at
most M. -/
lemma floorMassLe_one_of_le (b : Fin 𝔰.n) {M : ℝ≥0∞}
    (h_mass : ∀ β : skewAdjoint A,
      quadricMeasure (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) β (Γ.vecsOfSize 11) ≤ M) :
    F.FloorMassLe b M 1 := by
  refine Γ.floorMassLe_of_chart (by simp) fun _ _ ↦ ⟨1, ?_, measurable_one, by simp⟩
  -- vectors of size `7` have coordinates of size `7 + 4`
  refine (setLIntegral_map_floorBasis_le (j := 7) 1).trans ?_
  simpa using h_mass _

/-! ### Correlations along a Heisenberg group -/

end New.Floors.Gauge
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Depth
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.HyperbolicBasis end GRHReadable.New.Floors.HyperbolicBasis
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Depth

For a fixed position few frame vectors are deep, and for a fixed frame vector few translates of the
position leave it shallow. Both are read on vectors that look the same from the two points. A
position far from 1 has a deep vector, and a head keeps the first vectors shallow. The letters
G^(l), R^(l), U_(<l), Y^(l) are those of the head of `New.Spanning.Frames.Lengths`, and K, M those
of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.PlaceData.IsCommonBound.depth_le`, `New.Floors.Gauge.floorMassLe_depth_pow`,
  `New.Floors.Gauge.lintegral_depth_pow_section_le`: deep vectors are rare, also on a section.
* `New.Floors.Gauge.exists_lift_of_mem_closeBelow`,
  `New.Floors.Gauge.lintegral_heisenbergMeasure_inv_depth_le`: long coordinates force depth.
* `New.Floors.Gauge.lintegral_invDepthWeight_le`, `New.Floors.Gauge.lintegral_depthWeight_le`: the
  two halves of the weight over all floors of a head.
* `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`,
  `New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`: bounded depths bound the position;
  under a head, each 𝔡_a with a < j contains a unit with bounded inverse.

Notions from other files:
* `F.IsStable l g g' ω`: ω is orthogonal to the e_b, b < l, and (g⁻¹ ω, g'⁻¹ ω') lies in
  `F.closePairs` for some ω' congruent to ω modulo these e_b.
* `F.stableProducts a x y`: the set 𝔡_a of the products ⟨e_a, ω⟩ with the ω stable at x and x y.
* `F.depth a x y`: the inverse of the volume of 𝔡_a.
* `F.depthWeight j x y`: the product over a < j of the depth^(-s), s = `F.volumeExponent`.
* `F.IsNear j g`: ξ g lies in the box `F.boxSet` for some ξ in `partialUnitriangularGroup j`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.HyperbolicBasis _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {g x y σ ξ : T.G}

namespace PlaceData

lemma le_depth_iff {D : ℝ≥0∞} : D ≤ F.depth a x y ↔ volume (F.stableProducts a x y) ≤ D⁻¹ :=
  ENNReal.le_inv_iff_le_inv

end PlaceData

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Densities
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The densities as integrals over pairs of frames

For a cut Bessel function `W` and two heads (sequences of units `p`, `q`), the form of floor `j` is
a density times an integral, over a position `x` and two frames, of a weighted product of two
correlations. The file defines these forms and their majorants, and proves the descent from one
floor to the next.

Notions from other files:
* `F : PlaceData ι T m` is the data of a place: the measures of the floors, the level `F.levelUnit`
  and the compact set `F.boxSet` (the box) of the unitary group `T.G`; a `Gauge F` is a notion of
  size with a number Λ = `Γ.loss` whose powers bound moduli and volumes.
* G^(l) = `floorGroup l` and R^(l) = `partialUnitriangularGroup l` are the subgroups described in
  `New.Spanning.Frames.Lengths`, and 𝖴 = `T.besselU` is the Bessel unipotent group. A point `g` is
  near at `j` (`F.IsNear j g`) if R^(j) g meets the box.
* θ_j = `F.floorMeasure j` is the measure of floor `j`, 𝗆_j = `F.partialGroupMeasure 0 j` the
  convolution of the Heisenberg and floor measures of the floors below `j`, and 𝖬 = `F.groupMeasure`
  that of all floors.
* `F.partialCorrelation j k g y` is the correlation from floor `j` on, the integral of
  `k (σ g) (σ y)` against `F.quotientMeasureFrom j`, the convolution of the θ_l with l ≥ j.
* w_p = `weylElem j p` is the Weyl element of the first `j` hyperbolic pairs with the entries `p a`,
  and `weylRatio j p q` is the diagonal element w_q⁻¹ w_p.

## Main definitions and results

* `New.Floors.PlaceData.IsCut`, `New.Floors.PlaceData.floorForm`,
  `New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`: the forms and
  their majorants.
* `New.Floors.Gauge.inner_besselOrbitalIntegral`: the product of two orbital integrals as a double
  integral.
* `New.Floors.Gauge.isPairingKernel_frameCorrelation`: the rules for correlations.
* `New.Floors.PlaceData.floorForm_zero_eq_integral`: the mass: the form of floor 0 is the integral
  of a square.
* `New.Floors.Gauge.integral_weight_mul_floorForm_succ`,
  `New.Floors.Gauge.integral_psi_mul_floorForm_succ`: descent from one floor to the next.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

section

variable {j p q W x}

/-- Every active point `y` at the position `x` has a frame vector e_a with `j ≤ a` of depth at least
`σ⁻¹` if and only if it has such a vector whose set of products `F.stableProducts a y x` has volume
at most `σ`. -/
lemma PlaceData.hasDeepVector_inv_iff {σ : ℝ≥0∞} : F.HasDeepVector j p q W x σ⁻¹ ↔
    ∀ y : T.G, F.IsActive j p q W x y →
      ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ volume (F.stableProducts a y x) ≤ σ := by
  simp only [HasDeepVector, le_depth_iff, inv_inv]

end

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.StandardLevel
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Place data and gauges at a finite place from the lattice of integral vectors

The estimates on the tower of unitary groups are proved for an abstract place `A` (a
`New.Floors.Place`) with a place datum (`New.Floors.PlaceData`) and a gauge (`New.Floors.Gauge`).
This file supplies these data at a finite place `New.Floors.IntegralPlace`, whose ring of integers
is `integers`, from the lattice of integral vectors. A finite place in this sense may be a finite
set of finite places read as one ring.

* `New.Floors.IntegralPlace.IsLatticeData`, `New.Floors.IntegralPlace.exists_isLatticeData`: the
  lattice datum, and its existence.
* `New.Floors.IntegralPlace.IsLargeLatticeData`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.gauge`: such a datum with rank bounds, a character
  trivial on traces and a unimodular group, and its gauges.
* `New.Floors.IntegralPlace.IsLargeLatticeData.heisenbergMeasure_eq_floorModulus`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.ascConv_mconv_unitaryLevel_coset`: masses of the
  congruence subgroup `K(g)` and its cosets.
* `New.Floors.IntegralPlace.IsLargeLatticeData.groupMeasure_boxSet_le`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.le_partialGroupMeasure_boxSet`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.isHaarMeasure_groupMeasure`: bounds for the mass of
  the group of integral isometries, and the fact that `F.groupMeasure` is a Haar measure.

The form `h` has Gram matrix `T.splitGram`: `ϱ` hyperbolic planes and a middle block `T`. The number
`ϱ` comes from the shape `𝔰`. `New.unitaryLevel integers g J` is the congruence subgroup `K(g)` of
the unitary group (integral elements congruent to `1` modulo `g`), `P.modulus u` is the factor by
which a unit `u` scales the volume, and `z` is the last vector of the frame e_0, …, e_(ϱ-1), z.

Notions from other files:
* `New.latticeMiddleGram`: The Gram matrix of X₀ ⊕ Az in the basis x_i (i ≠ k₀), v, z, where
  v = x_{k₀}/p̄ + z/N and N = p p̄.
* `New.idealZeta`: The ideal zeta sum ∑ [R : I]^(−s) over the ideals I of finite index in R, for a
  natural number s, with values in [0, ∞].
* `New.Floors.HyperbolicBasis`: A basis of the middle block made of a first hyperbolic pair, `m`
  more pairs and an orthonormal part indexed by `ι`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselH`: The block upper unitriangular isometries, and
  the isometries that fix all basis vectors outside X₀.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.Fintype _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.FloorGroups _root_.Pointwise _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.Finset _root_.Finset

/-! ### The vector `x - (π π̄)⁻¹ t z` in the lattice basis -/

/-! ### The lattice datum of integral vectors -/

variable {ι : Type} {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {g : Aˣ} (F : PlaceData ι T m)

omit [DecidableEq ι] in
/-- For an integral form `J` and integral vectors `v` and `w`, the matrix of the rank one map
`y ↦ h(w, y) v` is integral, where `h` is the form of `J`. -/
lemma IntegralPlace.isIntMatrix_vecMulVec_star_vecMul {J : Matrix ι ι A}
    (hJ : IsIntMatrix P.integers J) {v w : ι → A} (hv : v ∈ intVectors P.integers ι)
    (hw : w ∈ intVectors P.integers ι) : IsIntMatrix P.integers (vecMulVec v (star w ᵥ* J)) :=
  fun i j ↦ mul_mem (hv i)
    (sum_mem fun k _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (hw k)) (hJ k j))

/-! ### Large lattice data: gauges and masses -/

namespace IntegralPlace.IsLargeLatticeData

variable {F : PlaceData ι T (m + 1)} [h : P.IsLargeLatticeData F]

/-- The box of a large lattice datum is the group of integral isometries. -/
theorem boxSet_eq : F.boxSet = unitaryLevel integers 1 T.splitGram := by
  simp only [h.volume_le_and_boxSet_closePairs_positions_eq]

include h in
/-- At a large lattice datum `F`, let `g` be an integral self-conjugate unit of `A`, `a < 𝔰.ϱ`, and
`S` a subgroup of the unipotent group `unipotentBelow a` of the floors below `a`. Some `u ∈ S` moves
the point `P.heisenbergElem a (v, β)` of the Heisenberg group of floor `a` into the congruence
subgroup `unitaryLevel integers g T.splitGram` exactly when every entry of `g⁻¹ * v` and also
`g⁻¹ * β` are integral. -/
lemma exists_mul_heisenbergElem_mem_unitaryLevel_iff
    (hg : g.val ∈ integers ∧ star g.val = g) (a : Fin 𝔰.ϱ) {S : Subgroup T.G}
    (hS : S ≤ unipotentBelow a) (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A)
    (β : skewAdjoint A) :
    (∃ u ∈ S, u * P.heisenbergElem (T := T) a (v, β) ∈ unitaryLevel integers g T.splitGram) ↔
      (∀ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, g⁻¹.val * v i ∈ integers) ∧
      g⁻¹.val * (β : A) ∈ integers := by
  -- Write the extension of `v` by zero as `g • w`; then `v / g` is integral if and only if `w` is.
  obtain ⟨w, hw⟩ : ∃ w : 𝔰.BesselIndex → A, g • w = inclMatrix A Subtype.val *ᵥ v :=
    MulAction.surjective g _
  have h_int : (∀ i, g⁻¹.val * v i ∈ integers) ↔ w ∈ intVectors integers 𝔰.BesselIndex := by
    rw [← inv_smul_smul g w, hw]
    simp [inclMatrix_val_mulVec, dite_mem, intVectors, Units.smul_def]
  obtain ⟨hg_mem, hg_star⟩ := hg
  rw [h_int]
  constructor
  · -- In the gauge of scale `1`, the column of `e*_a` gives `w` and `(β - τ h(v, v)) / g`.
    rintro ⟨u, hu, -, h_cong⟩
    obtain ⟨hw_int, hβ⟩ := h.gauge.mem_vecsOfSize_and_mem_ofSize_of_heisenbergElem (i := 0) (u := g)
      (t := (v, β)) ⟨u, hS hu, fun i ↦ by simpa [Units.smul_def] using h_cong i (eStar a)⟩
    rw [← hw] at hw_int hβ
    replace hw_int : w ∈ intVectors integers 𝔰.BesselIndex := fun i ↦ by
      simpa [Units.smul_def] using hw_int i
    replace hβ : g⁻¹.val * (β : A) - P.element * g * star w ⬝ᵥ T.splitGram *ᵥ w ∈ integers := by
      simpa [Units.smul_def, mulVec_smul, hg_star, mul_sub, mul_left_comm, mul_assoc] using hβ
    have h_form : P.element * g * star w ⬝ᵥ T.splitGram *ᵥ w ∈ integers := by
      simp [data_normalised, mul_mem, hg_mem, h.star_dotProduct_splitGram_mulVec_mem hw_int hw_int]
    exact ⟨hw_int, by simpa using add_mem hβ h_form⟩
  · -- Take `u = 1`: with `e = e_a`, the Eichler map minus `1`, divided by `g`, is
    -- `(w - s e) h(e, ·) - e h(w, ·)` with `s` integral.
    rintro ⟨hw_int, hβ⟩
    let e : 𝔰.BesselIndex → A := Pi.single (inl a) 1
    let s : A := P.element * g * star w ⬝ᵥ T.splitGram *ᵥ w - g⁻¹.val * (β : A)
    have hJ : IsIntMatrix integers T.splitGram := h.isUnimodular_splitGram.isIntMatrix
    have he : e ∈ intVectors integers 𝔰.BesselIndex := single_mem_intVectors _
    have hs : s ∈ integers := sub_mem (mul_mem (mul_mem data_normalised.1 hg_mem)
      (h.star_dotProduct_splitGram_mulVec_mem hw_int hw_int)) hβ
    have hws : w - s • e ∈ intVectors integers 𝔰.BesselIndex :=
      fun i ↦ sub_mem (hw_int i) (mul_mem hs (he i))
    have h_param : P.element * star (g • w) ⬝ᵥ T.splitGram *ᵥ (g • w) - (β : A) = g * s := by
      simp [s, Units.smul_def, mulVec_smul, hg_star, mul_sub, mul_left_comm, mul_assoc]
    have h_eichler : eichlerMap T.splitGram e (-(g • w)) (g * s) - 1 =
        g • (vecMulVec (w - s • e) (star e ᵥ* T.splitGram) -
          vecMulVec e (star w ᵥ* T.splitGram)) := by
      ext i j
      simp only [eichlerMap, Units.smul_def, star_neg, star_smul, hg_star, neg_vecMul, smul_vecMul,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply,
        Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨1, S.one_mem, h.isUnimodular_splitGram.mem_unitaryLevel hg_mem ?_⟩
    simp only [one_mul, TraceOne.heisenbergElem, ← hw]
    change IsIntMatrix integers (g⁻¹ • (eichlerMap T.splitGram e (-(g • w)) _ - 1))
    rw [h_param, h_eichler, inv_smul_smul]
    exact .sub (isIntMatrix_vecMulVec_star_vecMul hJ hws he)
      (isIntMatrix_vecMulVec_star_vecMul hJ he hw_int)

/-- For a large lattice datum, an integral self-conjugate unit `g` of `A`, `a < ϱ` and a subgroup
`S` of the unipotent group `unipotentBelow a` of the floors below `a`, the set `S·K(g)` has mass
`F.floorModulus a g = modulus g ^ (𝔰.k + 1 + 2(ϱ − a − 1) + 1/2)` for the measure
`heisenbergMeasure a` of the Heisenberg group of floor `a`. -/
theorem heisenbergMeasure_eq_floorModulus (hg : g.val ∈ integers ∧ star g.val = g) (a : Fin 𝔰.ϱ)
    {S : Subgroup T.G} (hS : S ≤ unipotentBelow a) :
    heisenbergMeasure a
        {y : U T.splitGram | ∃ u ∈ S, u * (y * 1) ∈ unitaryLevel integers g T.splitGram} =
      F.floorModulus a g := by
  -- `heisenbergMeasure a` is the image of `dv dβ` under the Heisenberg chart, and the preimage of
  -- `S·K(g)` is a box.
  have h_chart : P.heisenbergElem (T := T) a ⁻¹'
      {y : U T.splitGram | ∃ u ∈ S, u * (y * 1) ∈ unitaryLevel integers g T.splitGram} =
      Set.univ.pi (fun _ ↦ {x : A | g⁻¹.val * x ∈ integers}) ×ˢ
        {β : skewAdjoint A | g⁻¹.val * (β : A) ∈ integers} := by
    ext ⟨v, β⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred, mul_one, Set.mem_prod, Set.mem_univ_pi] using
      h.exists_mul_heisenbergElem_mem_unitaryLevel_iff hg a hS v β
  have h_star : star g⁻¹.val = g⁻¹.val := by simp [← inverse_star_unit, hg]
  -- each coordinate of floor above `a` contributes `modulus g`, and `β` contributes
  -- `modulus g ^ (1 / 2)`
  rw [heisenbergMeasure, dite_eq_left a.is_lt,
    map_apply (by fun_prop) measurableSet_exists_mul_mem_level, h_chart, prod_prod,
    skewMeasure_setOf_mul_mem g⁻¹ h_star, volume_pi_pi, prod_const, Finset.card_univ,
    card_subtype_succ_le_floorOf_eq]
  simp [floorModulus, inv_rpow]

/-- For a large lattice datum `F` (`P.IsLargeLatticeData F`), a self-conjugate unit `g` of `A` in
`integers`, and `j ≤ 𝔰.ϱ` (the number of hyperbolic planes), the convolution
`ascConv heisenbergMeasure j` of the Heisenberg measures `heisenbergMeasure l`, `l < j`, gives the
congruence subgroup `unitaryLevel integers g T.splitGram` the mass `∏ l < j, F.floorModulus l g`.
Each factor is
|g|^(r+1/2), where r is the rank of the vector part of floor `l`. -/
theorem ascConv_unitaryLevel (hg : g.val ∈ integers ∧ star g.val = g) (j : ℕ) (hj : j ≤ 𝔰.ϱ) :
    ascConv heisenbergMeasure j (unitaryLevel integers g T.splitGram : Set (U T.splitGram)) =
      ∏ l ∈ Finset.range j, F.floorModulus l g := by
  induction j with
  | zero => simp [ascConv]
  | succ j ih =>
    -- unfolding splits off the factor `heisenbergMeasure j`, of mass `F.floorModulus j g`
    rw [prod_range_succ, ← ih (by lia), ← heisenbergMeasure_eq_floorModulus hg ⟨j, hj⟩ le_rfl,
      ← ascConv_mconv_unfolding]
    simp [ascConv]

variable {c : T.G} {θ : Measure T.G} [SFinite θ]

/-- Unfolding over all floors. Let `F` be a large lattice datum and `g` a self-conjugate unit of `A`
in `integers`. Write `K(g) = unitaryLevel integers g T.splitGram`. Then the convolution
`ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ` gives the coset `K(g) c⁻¹` the mass
`∏ l < 𝔰.ϱ, F.floorModulus l g` times the `θ`-mass of `𝖴 K(g) c⁻¹`. Here `𝖴` is the Bessel unipotent
group `T.besselU`. -/
theorem ascConv_mconv_unitaryLevel_coset (hg : g.val ∈ integers ∧ star g.val = g) :
    (ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ)
        {y : T.G | y * c ∈ unitaryLevel integers g T.splitGram} =
      (∏ l ∈ Finset.range 𝔰.ϱ, F.floorModulus l g) *
        θ {y : T.G | ∃ u ∈ T.besselU, u * (y * c) ∈ unitaryLevel integers g T.splitGram} := by
  -- The two top floors contribute the unit mass at `1`.
  have h_top : ascConv (T := T) heisenbergMeasure (𝔰.ϱ + 2) = ascConv heisenbergMeasure 𝔰.ϱ := by
    simp [ascConv]
  rw [ascConv_mconv_unfolding, h_top, h.ascConv_unitaryLevel hg 𝔰.ϱ le_rfl]
  simp [unipotentBelow_eq_besselU]

/-- For a large lattice datum `F` at a finite place, the box `F.boxSet`, which is the group of
integral isometries, has `F.groupMeasure`-mass at most `1 + 2⁻¹ ^ n`, where `n = ϱ + 1`. -/
theorem groupMeasure_boxSet_le : F.groupMeasure F.boxSet ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) := by
  -- Unfolding at level `1` bounds `F.groupMeasure F.boxSet` by the mass of the frames near the box,
  -- and each of the `𝔰.n` floors contributes at most `idealZeta P.integers m`: for the gauge of
  -- scale `1` every `ofSize j` is `P.integers`, of volume `1`.
  have h_floor (l : Fin 𝔰.n) : F.FloorMassLe l (idealZeta P.integers m) 1 := by
    -- Solve the equation in a block. The other coordinates are free in `P.integers`.
    obtain ⟨q, _, h_dis, h_mass⟩ := h.exists_kernel_isDisintegration_coordinateBox_le
    obtain ⟨blk', blk, h_inj⟩ : ∃ blk' blk : Fin F.blockRank → ι,
        Function.Injective (F.freeIndex ⊕ᵥ (blk' ⊕ᵥ blk)) := h.gauge.exists_blocks
    have h_blocks : Function.Injective (blk' ⊕ᵥ blk) := h_inj.comp inr_injective
    have h_blk : Function.Injective blk := h_blocks.comp inr_injective
    -- `mid` places the orthonormal indices among the indices of the hyperbolic form
    let mid : ι → FloorPairs l (m + 1) ⊕ ι ⊕ FloorPairs l (m + 1) := inr ∘ inl
    have h_mid : Function.Injective mid := inr_injective.comp inl_injective
    refine h.gauge.floorMassLe_one_of_le l fun β ↦ ?_
    have h_solved : IsSolvedIn (inr ∘ mid ∘ blk)
        (quadricMeasure (hyperbolicGram (FloorPairs l (m + 1)) (1 : Matrix ι ι A)) β) P.integers
        (idealZeta P.integers m) := by
      refine h_dis.isSolvedIn_quadricMeasure (h_mass := fun b ↦ by simpa using h_mass b 1)
        (hT := ?_) (h_inj := h_mid.comp h_blk) (h_orth := ?_) β
      · simp [fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
          conjTranspose_fromCols_eq_fromRows_conjTranspose]
      · rintro i (k | k | k) <;> simp [mid, Matrix.one_apply]
    have h_disjoint : Function.Injective ((inr ∘ mid ∘ blk') ⊕ᵥ (inr ∘ mid ∘ blk) :
        Fin F.blockRank ⊕ Fin F.blockRank →
          Fin 2 ⊕ FloorPairs l (m + 1) ⊕ ι ⊕ FloorPairs l (m + 1)) := by
      simpa only [comp_elim] using inr_injective.comp (h_mid.comp h_blocks)
    simpa [SemilocalField.volume_O, volume_coordinateBox, Size.vecsOfSize, -Sum.forall] using!
      h_solved.setLIntegral_le isOpen_O.measurableSet h_disjoint measurable_one
  calc F.groupMeasure F.boxSet
    _ ≤ F.quotientMeasureFrom 0 {g : T.G | F.IsNear (𝔰.ϱ + 2) (g * 1)} := by
      simpa [h.boxSet_eq, floorModulus, IsNear, partialGroupMeasure_zero_eq] using
        (h.ascConv_mconv_unitaryLevel_coset (g := 1) (c := 1) (by simp)).le
    _ ≤ idealZeta P.integers m ^ 𝔰.n := F.quotientMeasureFrom_isNear_le h_floor 0 1
    _ ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 𝔰.n) := h.zeta_le_and_le_card.1

/-- The box of a large lattice datum is a group, so its mass for a convolution `σ ∗ₘ θ` is at least
the product of its masses for `σ` and `θ`. -/
lemma mul_le_mconv_boxSet (σ θ : Measure T.G) [SFinite θ] :
    σ F.boxSet * θ F.boxSet ≤ (σ ∗ₘ θ) F.boxSet := by
  grw [← prod_prod, mconv, ← le_map_apply (by fun_prop), boxSet_eq]
  exact measure_mono fun z ⟨hz₁, hz₂⟩ ↦ mul_mem hz₁ hz₂

/-- Let `F` be a large lattice datum. The measure `weylLaw l` is the image of `modulus c ^ d dc`
under `c ↦ (floorWeyl l c)⁻¹`, for a natural number `d` depending on the floor `l`. It gives the box
`F.boxSet` mass at least the volume of `P.intUnits`, the set of units of the ring of integers. -/
lemma volume_intUnits_le_weylLaw_boxSet (l : ℕ) : volume P.intUnits ≤ weylLaw l F.boxSet := by
  -- For a unit `u` of `P.integers` the Weyl element `floorWeyl l u` lies in the box, and the
  -- density `modulus u ^ d` is at least `1`.
  have h_mem : P.intUnits ⊆ (fun c : A ↦ (floorWeyl (T := T) l c)⁻¹) ⁻¹' F.boxSet := by
    rintro _ ⟨hu, u, hu_inv, rfl⟩
    rw [boxSet_eq]
    refine inv_mem (h.isUnimodular_splitGram.mem_unitaryLevel integers.one_mem ?_)
    simp [floorWeyl, weylOn, Matrix.one_apply, hu, hu_inv, IsIntMatrix, ite_mem,
      IsStarStable.star_mem, sub_mem]
  have h_density (d : ℕ) : ∀ c ∈ P.intUnits, 1 ≤ P.modulus c ^ d := by
    rintro _ ⟨-, u, hu_inv, rfl⟩
    exact one_le_pow₀ (by simpa using modulus_le_one _ hu_inv)
  let d : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (l + 1))
  calc volume P.intUnits
    _ ≤ ∫⁻ c in P.intUnits, P.modulus c ^ d := by
      grw [← meas_le_lintegral₀ (by fun_prop) (h_density d), restrict_eq_self _ subset_rfl]
    _ ≤ volume.withDensity (fun c : A ↦ P.modulus c ^ d) P.intUnits := withDensity_apply_le _ _
    _ ≤ volume.withDensity (fun c : A ↦ P.modulus c ^ d)
          ((fun c : A ↦ (floorWeyl (T := T) l c)⁻¹) ⁻¹' F.boxSet) := measure_mono h_mem
    _ ≤ weylLaw l F.boxSet := le_map_apply (by fun_prop) _

/-- Let `F` be a large lattice datum at a finite place. Let `l + i = 𝔰.ϱ`. The measure
`F.partialGroupMeasure l (i + 2)` convolves the Heisenberg and floor measures of the `i + 2` floors
from `l` on. It gives the box `F.boxSet`, the group of integral isometries, mass at least
`volume P.intUnits ^ (i + 1)`. -/
theorem le_partialGroupMeasure_boxSet (i l : ℕ) (hl : l + i = 𝔰.ϱ) :
    volume P.intUnits ^ (i + 1) ≤ F.partialGroupMeasure l (i + 2) F.boxSet := by
  -- Each floor contributes at least `volume P.intUnits`; descend from the top floor.
  induction i generalizing l with
  | zero =>
    obtain rfl : l = 𝔰.ϱ := hl
    obtain ⟨h_theta, -, h_norm, -⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
    calc volume P.intUnits ^ (0 + 1)
      _ ≤ F.measureH F.boxSet * F.topFloorMeasure F.boxSet := by simpa [h_norm] using h_theta
      _ ≤ (F.measureH ∗ₘ F.topFloorMeasure) F.boxSet := h.mul_le_mconv_boxSet _ _
      _ = F.partialGroupMeasure 𝔰.ϱ (0 + 2) F.boxSet := by simp [descConv, floorMeasure]
  | succ i ih =>
    have h_eta : heisenbergMeasure l F.boxSet = 1 := by
      simpa [floorModulus, ← h.boxSet_eq] using
        h.heisenbergMeasure_eq_floorModulus (g := 1) (by simp) ⟨l, by lia⟩ bot_le
    calc volume P.intUnits ^ (i + 1 + 1)
      _ ≤ F.partialGroupMeasure (l + 1) (i + 2) F.boxSet *
          (heisenbergMeasure l F.boxSet * (weylLaw l F.boxSet * heisenbergMeasure l F.boxSet)) := by
        rw [h_eta, mul_one, one_mul, pow_succ]
        exact mul_le_mul' (ih (l + 1) (by lia)) (h.volume_intUnits_le_weylLaw_boxSet l)
      _ ≤ (F.partialGroupMeasure (l + 1) (i + 2) ∗ₘ
            (heisenbergMeasure l ∗ₘ (weylLaw l ∗ₘ heisenbergMeasure l))) F.boxSet := by
        grw [h.mul_le_mconv_boxSet, h.mul_le_mconv_boxSet, h.mul_le_mconv_boxSet]
      _ = F.partialGroupMeasure l (i + 1 + 2) F.boxSet := by
        have hl_lt : l < 𝔰.ϱ := by lia
        simp [descConv, floorMeasure, hl_lt]

/-- For a large lattice datum, `F.groupMeasure` is a Haar measure. -/
instance isHaarMeasure_groupMeasure : F.groupMeasure.IsHaarMeasure := by
  -- `F.groupMeasure` is right invariant, so it is a multiple `d • ν` of a unimodular Haar measure
  obtain ⟨ν, hν_haar, hν_right⟩ : ∃ ν : Measure T.G, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant :=
    h.unimodular
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0∞, F.groupMeasure = d • ν :=
    exists_eq_smul_haar ν F.isMulRightInvariant_groupMeasure
  have hd_zero : d ≠ 0 := fun h_zero ↦ by simp [h_zero, partialGroupMeasure_ne_zero] at hd
  -- `d` is finite because the box has finite mass for `F.groupMeasure` and non-zero mass for `ν`
  have hd_top : d ≠ ∞ := by
    rintro rfl
    have h_box : ν F.boxSet ≠ 0 := by
      rw [boxSet_eq]
      exact unitaryLevel_open_compact.1.measure_ne_zero ν ⟨1, one_mem _⟩
    simpa [hd, h_box] using h.groupMeasure_boxSet_le
  rw [hd]
  exact .smul _ hd_zero hd_top

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.BesselVector
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Bessel vector at the finite places

Let `A` collect finitely many finite places, with integers `R` and character `ψ`, and let `F` be a
large lattice datum of modulus `g` for the unitary group `T.G`. Write `𝖴 = T.besselU`, `K(g)` for
the principal congruence subgroup and `K = K(1)`, and let `K(g) ≤ Z ≤ K`. This file constructs a cut
Bessel function from the translates of the Bessel character by the cosets of `K(g)` in `Z`, and
computes its correlations and norms.

## Main definitions and results

* `New.Floors.IntegralPlace.extendedBesselChar`: the Bessel character of `𝖴`, extended to `𝖴 K(g)`
  and by zero outside it.
* `New.Floors.PlaceData.IntermediateGroup.besselVector`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.isCut_besselVector`: the vector of its translates by
  the cosets of `K(g)` in `Z`; it is a cut Bessel function.
* `New.Floors.IntegralPlace.IsLargeLatticeData.unipotentMass_mul_inner_besselVector`: its
  correlations as integrals over `𝖴` of the extended character, cut off by `Z`.
* `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_enorm_sq_besselVector`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.pairingNormSq_mul_le_massRatio`: its norms.

Notions from other files:
* `New.Shape.Form.besselU`: the Bessel unipotent group `𝖴` of the block upper unitriangular
  isometries of `T.splitGram`.
* `New.simpleRootSum`: the sum `σ(s)` of the entries of `s` just above the diagonal of its block on
  the frame vectors.
* `New.unitaryLevel`: `unitaryLevel R g J` is the group `K(g)` of integral isometries of `J` that
  are congruent to `1` modulo the unit `g`.
* `New.Floors.PlaceData`: the data `F` of a place, among them the modulus `F.levelUnit`, the compact
  set `F.boxSet` and the measures whose product over all floors is `F.groupMeasure`.
* `New.Floors.PlaceData.IsCut`: a Bessel function of frequency `F.levelUnit⁻¹` that vanishes off the
  translates of `F.boxSet` by `𝖴`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.SemilocalField _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A}

section Phase

/-- The function χ_g = `extendedBesselChar g` vanishes off 𝖴 K(g), the product of the Bessel
unipotent group and the principal congruence subgroup of level `g`. -/
theorem IntegralPlace.extendedBesselChar_eq_zero {y : T.G} {g : Aˣ}
    (hy : ¬∃ u ∈ T.besselU, u⁻¹ * y ∈ unitaryLevel integers g T.splitGram) :
      extendedBesselChar g y = 0 :=
  dite_eq_right hy

/-- A point where χ_g = `extendedBesselChar g` does not vanish lies in 𝖴 K(g), the product of the
Bessel unipotent group and the principal congruence subgroup of level `g`. -/
theorem IntegralPlace.exists_besselU_of_extendedBesselChar_ne_zero {y : T.G} {g : Aˣ}
    (hy : extendedBesselChar g y ≠ 0) :
    ∃ u ∈ T.besselU, u⁻¹ * y ∈ unitaryLevel integers g T.splitGram :=
  by_contra fun h_none ↦ hy (extendedBesselChar_eq_zero h_none)

/-- The values of χ_g = `extendedBesselChar g` have absolute value at most 1. -/
theorem IntegralPlace.norm_extendedBesselChar_le_one {y : T.G} {g : Aˣ} :
    ‖extendedBesselChar g y‖ ≤ 1 := by
  fun_cases extendedBesselChar
  · exact (P.norm_psi _).le
  · simp

/-- If `y` lies in u K(g), with `u` in the Bessel unipotent group and K(g) the principal congruence
subgroup, then χ_g = `extendedBesselChar g` has the value ψ(σ(u) / g) at `y`, where σ =
`simpleRootSum`. -/
lemma IntegralPlace.extendedBesselChar_eq {y u : T.G} {g : Aˣ} (hu : u ∈ T.besselU)
    (huy : u⁻¹ * y ∈ unitaryLevel integers g T.splitGram) :
    extendedBesselChar g y = P.ψ (g⁻¹.val * simpleRootSum u) := by
  -- `extendedBesselChar` is defined with a chosen `v` in place of `u`; the two differ by an element
  -- of K(g).
  have hex : ∃ v ∈ T.besselU, v⁻¹ * y ∈ unitaryLevel integers g T.splitGram := ⟨u, hu, huy⟩
  rw [extendedBesselChar, dite_eq_left hex]
  set v : T.G := hex.choose
  obtain ⟨hv, hvy⟩ : v ∈ T.besselU ∧ v⁻¹ * y ∈ unitaryLevel integers g T.splitGram :=
    hex.choose_spec
  have h_lev : v⁻¹ * u ∈ unitaryLevel integers g T.splitGram := by
    simpa using mul_mem hvy (inv_mem huy)
  -- The character `ψ` is trivial on the integers, which are self-dual.
  have h_int : g⁻¹.val * simpleRootSum (v⁻¹ * u) ∈ integers := inv_mul_simpleRootSum_mem h_lev
  have h_triv : P.ψ (g⁻¹.val * simpleRootSum (v⁻¹ * u)) = 1 := by
    simpa using (self_dual _).2 h_int 1 (one_mem _)
  have h_add : simpleRootSum u = simpleRootSum v + simpleRootSum (v⁻¹ * u) := by
    rw [← simpleRootSum_mul (mem_partialUnitriangularGroup_of_mem_besselU hv)
      (mem_partialUnitriangularGroup_of_mem_besselU (mul_mem (inv_mem hv) hu)), mul_inv_cancel_left]
  rw [h_add, mul_add, P.ψ.map_add_eq_mul, h_triv, mul_one]

/-- Let `x` lie in the Bessel subgroup `besselS`, which contains and normalises the Bessel unipotent
group 𝖴, and in u K(g), with `u` in 𝖴 and K(g) the principal congruence subgroup. Then left
translation by `x` multiplies χ_g = `extendedBesselChar g` by ψ(σ(u) / g). -/
theorem IntegralPlace.extendedBesselChar_besselS_mul {x y u : T.G} {g : Aˣ} (hx : x ∈ T.besselS)
    (hu : u ∈ T.besselU) (hux : u⁻¹ * x ∈ unitaryLevel integers g T.splitGram) :
    extendedBesselChar g (x * y) = P.ψ (g⁻¹.val * simpleRootSum u) * extendedBesselChar g y := by
  -- `x` normalises `besselU`, so `y ∈ v K(g)` gives `x * y ∈ (x * v * x⁻¹ * u) K(g)`, and
  -- conversely.
  by_cases hy : ∃ v ∈ T.besselU, v⁻¹ * y ∈ unitaryLevel integers g T.splitGram
  · obtain ⟨v, hv, hvy⟩ := hy
    have h_conj : x * v * x⁻¹ ∈ T.besselU := (besselS_le_normalizer_besselU hx v).1 hv
    have h_lev : (x * v * x⁻¹ * u)⁻¹ * (x * y) ∈ unitaryLevel integers g T.splitGram := by
      simpa [mul_assoc] using mul_mem hux hvy
    -- `simpleRootSum` is additive on `besselS`, hence unchanged by conjugation.
    have hvS : v ∈ T.besselS := mem_partialUnitriangularGroup_of_mem_besselU hv
    have h_inv : simpleRootSum (x * v * x⁻¹) = simpleRootSum v := by
      apply add_right_cancel (b := simpleRootSum x)
      rw [← simpleRootSum_mul (mul_mem (mul_mem hx hvS) (inv_mem hx)) hx, inv_mul_cancel_right,
        simpleRootSum_mul hx hvS, add_comm]
    have h_add : simpleRootSum (x * v * x⁻¹ * u) = simpleRootSum u + simpleRootSum v := by
      rw [simpleRootSum_mul (mem_partialUnitriangularGroup_of_mem_besselU h_conj)
        (mem_partialUnitriangularGroup_of_mem_besselU hu), h_inv, add_comm]
    rw [extendedBesselChar_eq (mul_mem h_conj hu) h_lev, extendedBesselChar_eq hv hvy, h_add,
      mul_add, P.ψ.map_add_eq_mul]
  · have hxy : ¬∃ v ∈ T.besselU, v⁻¹ * (x * y) ∈ unitaryLevel integers g T.splitGram := by
      rintro ⟨v, hv, hvxy⟩
      refine hy ⟨x⁻¹ * (v * u⁻¹) * x, ?_, ?_⟩
      · simpa using (besselS_le_normalizer_besselU (inv_mem hx) _).1 (mul_mem hv (inv_mem hu))
      · simpa [mul_assoc] using mul_mem (inv_mem hux) hvxy
    rw [extendedBesselChar_eq_zero hy, extendedBesselChar_eq_zero hxy, mul_zero]

/-- The function χ_g = `extendedBesselChar g` is invariant under right translation by the principal
congruence subgroup K(g). -/
theorem IntegralPlace.extendedBesselChar_mul_of_mem_unitaryLevel {y k : T.G} {g : Aˣ}
    (hk : k ∈ unitaryLevel integers g T.splitGram) :
      extendedBesselChar g (y * k) = extendedBesselChar g y := by
  classical
  simp only [extendedBesselChar, ← mul_assoc, mul_mem_cancel_right hk]

/-- Left translation by an element `u` of the Bessel unipotent group multiplies χ_g =
`extendedBesselChar g` by ψ(σ(u) / g), where ψ is the character of the place and σ =
`simpleRootSum`. -/
theorem IntegralPlace.extendedBesselChar_besselU_mul {y u : T.G} {g : Aˣ} (hu : u ∈ T.besselU) :
    extendedBesselChar g (u * y) = P.ψ (g⁻¹.val * simpleRootSum u) * extendedBesselChar g y :=
  extendedBesselChar_besselS_mul (mem_partialUnitriangularGroup_of_mem_besselU hu) hu (by simp)

/-- The function χ_g = `extendedBesselChar g`, the Bessel character extended to 𝖴 K(g) and by zero
outside it, is continuous. -/
@[fun_prop]
theorem IntegralPlace.continuous_extendedBesselChar {g : Aˣ} :
    Continuous (extendedBesselChar (T := T) g) := by
  -- `extendedBesselChar g` is fixed by right translation by the open subgroup K(g), so it is
  -- locally constant.
  have h_fix : ∀ᶠ k : T.G in nhds 1, ∀ y : T.G,
    extendedBesselChar g (y * k) = extendedBesselChar g y := by
    filter_upwards [unitaryLevel_open_compact.1.mem_nhds (one_mem _)] with k hk y
    exact extendedBesselChar_mul_of_mem_unitaryLevel hk
  exact (isLocallyConstant_of_eventually_mul h_fix).continuous

/-- The principal congruence subgroup K(g) = `unitaryLevel integers g T.splitGram` of level `g` lies
in the integral unitary group K(1) = `unitaryLevel integers 1 T.splitGram`. -/
theorem IntegralPlace.unitaryLevel_le_unitaryLevel_one {g : Aˣ} :
    unitaryLevel integers g T.splitGram ≤ unitaryLevel integers 1 T.splitGram := by
  rintro k ⟨hk_int, -⟩
  rw [unitaryLevel_one]
  exact hk_int

end Phase

variable [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

/-- Let `Z` be a group with K(g) ≤ Z ≤ K. If the values at `x` and `y` of the finite Bessel vector
of `Z` are not orthogonal, there are `u`, `v` in the Bessel unipotent group such that `u x` lies in
K and `v y` lies in the coset `u x K(g)`. -/
theorem PlaceData.exists_mem_congruenceSubgroup_of_inner_ne_zero (Z : F.IntermediateGroup)
    (h_inner : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) :
    ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * y) ∈ F.congruenceSubgroup := by
  -- Some coset `c` contributes a nonzero term to the inner product: neither vector vanishes there.
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (Finset.univ : Finset Z.Cosets),
      ⟪extendedBesselChar F.levelUnit (x * c.out.val⁻¹),
        extendedBesselChar F.levelUnit (y * c.out.val⁻¹)⟫_ℂ ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero h_inner
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ T.besselU, u⁻¹ * (x * c.out.val⁻¹) ∈ F.congruenceSubgroup :=
    exists_besselU_of_extendedBesselChar_ne_zero fun h_zero ↦ hc (by rw [h_zero, inner_zero_left])
  obtain ⟨v, hv, hvy⟩ : ∃ v ∈ T.besselU, v⁻¹ * (y * c.out.val⁻¹) ∈ F.congruenceSubgroup :=
    exists_besselU_of_extendedBesselChar_ne_zero fun h_zero ↦ hc (by rw [h_zero, inner_zero_right])
  -- The representative of `c` is integral, so it normalises K(g).
  have hc_int : c.out.val ∈ unitaryLevel integers 1 T.splitGram := Z.le_unitaryLevel_one c.out.prop
  refine ⟨u⁻¹, inv_mem hu, v⁻¹, inv_mem hv, ?_, ?_⟩
  · simpa [mul_assoc] using mul_mem (unitaryLevel_le_unitaryLevel_one hux) hc_int
  · simpa [mul_assoc] using conj_mem_unitaryLevel (inv_mem hc_int) (mul_mem (inv_mem hux) hvy)

/-- A group `Z` with K(g) ≤ Z ≤ K is open, since it contains the open subgroup K(g). -/
theorem PlaceData.IntermediateGroup.isOpen : Z.val.IsOpen :=
  isOpen_mono Z.prop.1 unitaryLevel_open_compact.1

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let K(g) ≤ Z ≤ K, with K(g) = `F.congruenceSubgroup`. For `y` in `Z` there is exactly one coset
`c` of K(g) in `Z` whose chosen representative `c.out` satisfies `y * c.out⁻¹ ∈ K(g)`. -/
theorem PlaceData.IntermediateGroup.exists_forall_mul_inv_mem_congruenceSubgroup_iff_eq
    (Z : F.IntermediateGroup) (hy : y ∈ Z.val) :
    ∃ d : Z.Cosets, ∀ c : Z.Cosets, y * c.out.val⁻¹ ∈ F.congruenceSubgroup ↔ c = d := by
  -- `d` is the coset of `y` itself.
  refine ⟨⟦⟨y, hy⟩⟧, fun c ↦ Iff.symm ?_⟩
  calc c = ⟦⟨y, hy⟩⟧ ↔ rightRel (F.congruenceSubgroup.subgroupOf Z) c.out ⟨y, hy⟩ :=
         Quotient.eq_mk_iff_out
    _ ↔ ⟨y, hy⟩ * c.out⁻¹ ∈ F.congruenceSubgroup.subgroupOf Z.val := rightRel_apply
    _ ↔ y * c.out.val⁻¹ ∈ F.congruenceSubgroup := mem_subgroupOf

/-- Leading coordinates of a lattice. Let the matrix `X` over `A` have a left inverse, and let the
index `i` be alone in its weight `wt i`. Consider the vectors `v` that vanish at the indices of
larger weight and such that `X *ᵥ v` has entries in the ring of integers R = `integers`. Their
coordinates at `i` form the set c R for some unit c of `A`. -/
theorem IntegralPlace.exists_unit_leadingCoord_iff_mem_integers {n κ : Type} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] {X : Matrix n κ A} (hX : HasLeftInv X) (wt : κ → ℕ) (i : κ)
    (hi : ∀ l : κ, wt l = wt i → l = i) :
    ∃ c : Aˣ, ∀ t : A,
      (∃ v : κ → A, X *ᵥ v ∈ intVectors P.integers n ∧ (∀ l : κ, wt i < wt l → v l = 0) ∧ v i = t) ↔
        c⁻¹.val * t ∈ P.integers := by
  -- The lattice of the `v` with `X *ᵥ v` integral has a triangular basis `b`, and the diagonal
  -- entry `b i i` is the unit sought.
  obtain ⟨b, hb_tri, hXb, L, hL, hLXb⟩ : ∃ b : GL κ A, b.val.BlockTriangular wt ∧
      IsIntMatrix integers (X * b.val) ∧ ∃ L : Matrix κ n A,
        IsIntMatrix integers L ∧ L * (X * b.val) = 1 :=
    isValuationPair.exists_isPrimitiveMatrix_mul hX wt
  have h_col (l : κ) (hl : wt i < wt l) : b.val l i = 0 := hb_tri hl
  -- On vectors that vanish at the larger weights the row `i` of `b⁻¹` sees only the entry `i`.
  have h_row (v : κ → A) (hv : ∀ l : κ, wt i < wt l → v l = 0) :
      (b⁻¹.val *ᵥ v) i = b⁻¹.val i i * v i := by
    have h_inv_tri : b⁻¹.val.BlockTriangular wt := by
      simpa using blockTriangular_inv_of_blockTriangular hb_tri
    refine sum_eq_single i (fun l _ hl ↦ ?_) (by simp)
    obtain h_lt | h_gt : wt l < wt i ∨ wt i < wt l := Nat.lt_or_gt_of_ne (mt (hi l) hl)
    · exact mul_eq_zero_of_left (h_inv_tri h_lt) _
    · exact mul_eq_zero_of_right _ (hv l h_gt)
  have h_unit : b.val i i * b⁻¹.val i i = 1 := by
    have h_one : (b⁻¹.val * b.val) i i = b⁻¹.val i i * b.val i i := h_row (b.val.col i) h_col
    rw [mul_comm, ← h_one, Units.inv_mul, one_apply_eq]
  let c : Aˣ := .mkOfMulEqOne (b.val i i) (b⁻¹.val i i) h_unit
  refine ⟨c, fun t ↦ ⟨?_, fun ht ↦ ?_⟩⟩
  · -- For `v` in the lattice `b⁻¹ *ᵥ v = L *ᵥ X *ᵥ v` is integral.
    rintro ⟨v, hv_int, hv, rfl⟩
    have h_inv : b⁻¹.val = L * X := by
      rw [coe_units_inv, inv_eq_left_inv ((L.mul_assoc X b.val).trans hLXb)]
    change b⁻¹.val i i * v i ∈ integers
    rw [← h_row v hv, h_inv, ← mulVec_mulVec]
    exact hL.mulVec hv_int i
  · -- Conversely, `t` is the coordinate of the multiple `c⁻¹ * t` of the column `i` of `b`.
    refine ⟨(c⁻¹.val * t) • b.val.col i, fun k ↦ ?_, fun l hl ↦ by simp [h_col l hl], ?_⟩
    · rw [mulVec_smul]
      change c⁻¹.val * t * (X * b.val) k i ∈ integers
      exact mul_mem ht (hXb k i)
    · change c⁻¹.val * t * c.val = t
      rw [mul_right_comm, Units.inv_mul, one_mul]

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

/-- The compact set `F.boxSet` of a large lattice datum is the integral unitary group. -/
theorem box_eq : F.boxSet = unitaryLevel integers 1 T.splitGram := by
  obtain ⟨-, h_box, -⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
  exact h_box

/-- For a large lattice datum `F` (hypothesis `IsLargeLatticeData F`), a subgroup `S` of the
integral unitary group `unitaryLevel integers 1 T.splitGram` has finite measure `F.groupMeasure S`,
for the convolution measure `F.groupMeasure` on the unitary group. -/
theorem groupMeasure_ne_top {S : Subgroup (U T.splitGram)}
    (hS : S ≤ unitaryLevel integers 1 T.splitGram) :
    F.groupMeasure S ≠ ∞ :=
  (measure_lt_top_mono hS unitaryLevel_open_compact.2.measure_lt_top).ne

/-- For a large lattice datum `F` (hypothesis `IsLargeLatticeData F`) and a group `Z` with
K(g) ≤ Z ≤ K, the contribution of K(g) = `F.congruenceSubgroup` to the integral `F.massIntegral Z`
is vol(Z)² · vol(K(g)), where vol = `F.groupMeasure`. -/
theorem setLIntegral_congruenceSubgroup_integral_sq :
    ∫⁻ x : T.G in F.congruenceSubgroup,
        ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
          ∂F.groupMeasure =
      F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup := by
  -- For `x` in K(g) the integrand is a constant of modulus `1` on `Z`, as `Z` normalises K(g).
  have h_const (x : T.G) (hx : x ∈ F.congruenceSubgroup) (y : T.G) (hy : y ∈ Z.val) :
      extendedBesselChar F.levelUnit (y * x * y⁻¹) = P.ψ
        (F.levelUnit⁻¹.val * simpleRootSum (1 : T.G)) := by
    have h_conj : y * x * y⁻¹ ∈ F.congruenceSubgroup :=
      conj_mem_unitaryLevel (Z.le_unitaryLevel_one hy) hx
    exact extendedBesselChar_eq (one_mem _) (by simpa using h_conj)
  have h_inner (x : T.G) (hx : x ∈ F.congruenceSubgroup) :
      ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2 =
        F.groupMeasure Z ^ 2 := by
    rw [setIntegral_congr_fun Z.isOpen.measurableSet (h_const x hx)]
    simp [Measure.real, ← ofReal_norm, groupMeasure_ne_top Z.le_unitaryLevel_one]
  rw [setLIntegral_congr_fun measurableSet_unitaryLevel h_inner, setLIntegral_const]

/-- For a large lattice datum `F` (hypothesis `IsLargeLatticeData F`) and `Z` with K(g) ≤ Z ≤ K, the
finite Bessel vector W = `Z.besselVector` is a cut Bessel function (`F.IsCut`). That is: W is
bounded and measurable; W(u x) = ψ(σ(u) / g) W(x) for u in the Bessel unipotent group 𝖴, where
σ = `simpleRootSum` and g = `F.levelUnit`; and W vanishes off the translates by 𝖴 of the compact set
`F.boxSet`. -/
theorem isCut_besselVector : F.IsCut Z.besselVector := by
  -- Each coordinate has norm at most `1`.
  have h_bdd (x : T.G) : ‖Z.besselVector x‖ ≤ √(∑ _ : Z.Cosets, 1 ^ 2) := by
    grw [EuclideanSpace.norm_eq, IntermediateGroup.besselVector, norm_extendedBesselChar_le_one]
  have h_meas : StronglyMeasurable Z.besselVector := by fun_prop [IntermediateGroup.besselVector]
  have h_law (u : T.G) (hu : u ∈ T.besselU) (x : T.G) :
      Z.besselVector (u * x) = P.ψ (F.levelUnit⁻¹.val * simpleRootSum u) • Z.besselVector x := by
    ext c
    simp [IntermediateGroup.besselVector, extendedBesselChar_besselU_mul hu, mul_assoc]
  have h_supp {x : T.G} (hx : Z.besselVector x ≠ 0) : ∃ u ∈ T.besselU, u * x ∈ F.boxSet := by
    obtain ⟨u, hu, -, -, hux, -⟩ : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
        u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * x) ∈ F.congruenceSubgroup :=
      exists_mem_congruenceSubgroup_of_inner_ne_zero Z (inner_self_ne_zero.2 hx)
    exact ⟨u, hu, box_eq.ge hux⟩
  exact { toIsBoundedMeasurable := ⟨h_meas, _,
    h_bdd⟩, map_unipotent_mul := h_law, exists_mul_mem_box := h_supp }

/-- The pairing of two translates of the finite Bessel vector as an integral over the Bessel
unipotent group 𝖴. For a large lattice datum and K(g) ≤ Z ≤ K, let fl = `F.unipotentMass` be the
mass of 𝖴 ∩ K(g), let W_Z = `Z.besselVector`, and let χ_g = `extendedBesselChar F.levelUnit` be the
Bessel character of 𝖴, extended to 𝖴 K(g) and by zero outside it. Then fl·⟨W_Z(y), W_Z(yx)⟩ is the
integral of 1_Z(uy)·χ_g(uyx(uy)⁻¹) over u for `ascConv heisenbergMeasure (𝔰.ϱ + 2)`. This is the
convolution η_0 ∗ ⋯ ∗ η_{ϱ+1} of the measures η_l = `heisenbergMeasure l`, where ϱ = `𝔰.ϱ` is the
number of hyperbolic planes of the shape 𝔰. It is carried by 𝖴. -/
theorem unipotentMass_mul_inner_besselVector (y x : T.G) :
    F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ =
      ∫ u : T.G, Set.indicator Z (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹))
        (u * y)
        ∂ascConv heisenbergMeasure (𝔰.ϱ + 2) := by
  classical
  -- On `besselU` the integrand is the sum over the cosets `c` of `a c` times the indicator of a set
  -- `S c`, and `S c` has mass `F.unipotentMass` whenever `a c` does not vanish.
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  let S : Z.Cosets → Set T.G := fun c ↦ {u : T.G | u * (y * c.out.val⁻¹) ∈ F.congruenceSubgroup}
  let a : Z.Cosets → ℂ := fun c ↦ Z.besselVector (y * x) c * star (Z.besselVector y c)
  have hS_meas (c : Z.Cosets) : MeasurableSet (S c) :=
    measurable_mul_const _ measurableSet_unitaryLevel
  have hg : F.levelUnit.val ∈ integers ∧ star F.levelUnit.val = F.levelUnit := h.integral_data.2.2
  have h_mass (c : Z.Cosets) : ν (S c) = F.unipotentMass *
      dirac 1 {z : T.G | ∃ u ∈ T.besselU, u * (z * (y * c.out.val⁻¹)) ∈ F.congruenceSubgroup} := by
    simpa only [mconv_dirac_one] using h.ascConv_mconv_unitaryLevel_coset (θ := dirac 1) hg
  have h_integrand (u : T.G) (hu : u ∈ T.besselU) :
      Set.indicator Z (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)) (u * y) =
        ∑ c : Z.Cosets, (S c).indicator (fun _ ↦ a c) u := by
    by_cases huy : u * y ∈ Z.val
    · -- `u` lies in exactly one `S d`; there the characters of `u⁻¹` in the two factors cancel.
      obtain ⟨d, hS⟩ : ∃ d : Z.Cosets, ∀ c : Z.Cosets, u ∈ S c ↔ c = d := by
        simpa [S, mul_assoc] using Z.exists_forall_mul_inv_mem_congruenceSubgroup_iff_eq huy
      have hu_mem : u * (y * d.out.val⁻¹) ∈ F.congruenceSubgroup := (hS d).2 rfl
      have h_right : Z.besselVector y d = P.ψ (F.levelUnit⁻¹.val * simpleRootSum u⁻¹) :=
        extendedBesselChar_eq (inv_mem hu) (by simpa using hu_mem)
      have h_left : Z.besselVector (y * x) d =
          P.ψ (F.levelUnit⁻¹.val * simpleRootSum u⁻¹) * extendedBesselChar F.levelUnit
            (u * y * x * (u * y)⁻¹) := by
        rw [← extendedBesselChar_mul_of_mem_unitaryLevel hu_mem,
          ← extendedBesselChar_besselU_mul (inv_mem hu)]
        simp [IntermediateGroup.besselVector, mul_assoc]
      have h_cancel : a d = extendedBesselChar F.levelUnit (u * y * x * (u * y)⁻¹) := by
        simp [a, h_left, h_right, mul_comm (P.ψ _), mul_assoc, Complex.conj_mul']
      simpa [huy, hS, Set.indicator] using h_cancel.symm
    · -- `u` lies in no `S c`, as K(g) ≤ `Z`.
      obtain ⟨h_lower, -⟩ : F.congruenceSubgroup ≤ Z.val ∧ Z.val ≤ unitaryLevel integers 1
        T.splitGram :=
        Z.prop
      have hS (c : Z.Cosets) : u ∉ S c := fun hc ↦
        huy (by simpa [mul_assoc] using mul_mem (h_lower hc) c.out.prop)
      simp [huy, hS]
  have h_ae : ∀ᵐ u : T.G ∂ν, Set.indicator Z
    (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)) (u * y) =
      ∑ c : Z.Cosets, (S c).indicator (fun _ ↦ a c) u :=
    ae_ascConv_mem_unipotentBelow.mono fun u hu ↦ h_integrand u (unipotentBelow_le_besselU hu)
  have h_fin (c : Z.Cosets) : ν (S c) ≠ ∞ := by
    rw [h_mass]
    exact ENNReal.mul_ne_top unipotentMass_ne_zero_and_ne_top.2 (measure_ne_top _ _)
  rw [integral_congr_ae h_ae,
    integral_finsetSum _ fun c _ ↦ (integrableOn_const (h_fin c)).integrable_indicator (hS_meas c),
    PiLp.inner_apply, mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hc : Z.besselVector y c = 0
  · simp [a, hc]
  -- Otherwise `y c⁻¹ ∈ u K(g)` for some `u`, so the Dirac mass in `h_mass` is `1`.
  obtain ⟨u, hu, huy⟩ : ∃ u ∈ T.besselU, u⁻¹ * (y * c.out.val⁻¹) ∈ F.congruenceSubgroup :=
    exists_besselU_of_extendedBesselChar_ne_zero hc
  have h_one : (1 : T.G) ∈ {z : T.G | ∃ u ∈ T.besselU, u * (z *
    (y * c.out.val⁻¹)) ∈ F.congruenceSubgroup} :=
    ⟨u⁻¹, inv_mem hu, by simpa using huy⟩
  rw [integral_indicator_const _ (hS_meas c), Measure.real, h_mass, dirac_apply_of_mem h_one,
    mul_one]
  simp [a, Complex.real_smul]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, the set of `u` with `u y ∈ Z`
has mass at most one for the convolution of the measures `heisenbergMeasure`, which is carried by
the Bessel unipotent group 𝖴. -/
theorem ascConv_setOf_mul_mem_le_one (y : T.G) :
    ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val} ≤ 1 := by
  -- `Z` lies in the integral points, and at level `1` the floor volumes are `1`.
  calc ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val}
    _ ≤ (∏ l ∈ Finset.range 𝔰.ϱ, F.floorModulus l 1) * 1 := by
      grw [Z.le_unitaryLevel_one, ← mconv_dirac_one (ascConv heisenbergMeasure (𝔰.ϱ + 2)),
        h.ascConv_mconv_unitaryLevel_coset (by simp), prob_le_one]
    _ = 1 := by simp [floorModulus]

/-- For a large lattice datum and K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be the mass of 𝖴 ∩ K(g)
and `W_Z = Z.besselVector`. Then `fl ‖W_Z y‖²` is the mass of the `u` with `u y ∈ Z` for
`ascConv heisenbergMeasure (𝔰.ϱ + 2)`. This is the convolution η_0 ∗ ⋯ ∗ η_{ϱ+1} of the measures
η_l = `heisenbergMeasure l`, where ϱ = `𝔰.ϱ` is the number of hyperbolic planes of the shape 𝔰. It
is carried by the Bessel unipotent group 𝖴. -/
theorem enorm_sq_besselVector_mul_unipotentMass (y : T.G) :
    ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass =
      ascConv heisenbergMeasure (𝔰.ϱ + 2) {u : T.G | u * y ∈ Z.val} := by
  -- This is `unipotentMass_mul_inner_besselVector` at `x = 1`, where the extended Bessel character
  -- is constant.
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  have h_meas : MeasurableSet {u : T.G | u * y ∈ Z.val} :=
    measurable_mul_const y Z.isOpen.measurableSet
  have h_phase : ‖extendedBesselChar F.levelUnit (1 : T.G)‖ₑ = 1 := by
    rw [extendedBesselChar_eq (one_mem _) (by simp), ← ofReal_norm]
    simp
  have h_indicator (u : T.G) : Set.indicator Z
    (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * 1 * z⁻¹)) (u * y) =
      {u : T.G | u * y ∈ Z.val}.indicator (fun _ ↦ extendedBesselChar F.levelUnit (1 : T.G)) u := by
    by_cases huy : u * y ∈ Z.val
    · simp [huy]
    · simp [huy]
  have h_unfold : F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector y⟫_ℂ =
      ν.real {u : T.G | u * y ∈ Z.val} • extendedBesselChar F.levelUnit (1 : T.G) := by
    rw [← integral_indicator_const _ h_meas]
    simpa only [mul_one y, h_indicator] using unipotentMass_mul_inner_besselVector Z y 1
  calc ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass
    _ = ‖F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector y⟫_ℂ‖ₑ := by
      -- `toReal_prod` would expand the product `F.unipotentMass`.
      simp [← ofReal_norm, mul_comm F.unipotentMass, -toReal_prod]
    _ = ν {u : T.G | u * y ∈ Z.val} := by
      rw [h_unfold, enorm_smul, h_phase, mul_one, Real.enorm_of_nonneg measureReal_nonneg,
        ofReal_measureReal ((ascConv_setOf_mul_mem_le_one Z y).trans_lt one_lt_top).ne]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, the normalised Bessel vector
`√fl W_Z` has norm at most one at every point, where `fl = F.unipotentMass` is the mass of 𝖴 ∩ K(g)
and `W_Z = Z.besselVector`. -/
theorem enorm_sq_besselVector_mul_le_one (y : T.G) :
    ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass ≤ 1 :=
  (enorm_sq_besselVector_mul_unipotentMass Z y).trans_le (ascConv_setOf_mul_mem_le_one Z y)

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be
the mass of 𝖴 ∩ K(g) and `W_Z = Z.besselVector`. The squared norm of `√fl W_Z` on 𝖴∖G is the measure
of `Z`; by `card_cosets_mul_groupMeasure` this is the number of cosets of K(g) in `Z` times the
measure of K(g). Functions on 𝖴∖G are integrated against `F.quotientMeasureFrom 0`, the product of
the measures of all floors. -/
theorem lintegral_enorm_sq_besselVector :
    F.unipotentMass * ∫⁻ y : T.G, ‖Z.besselVector y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 =
      F.groupMeasure Z := by
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  have h_conv : F.groupMeasure = ν ∗ₘ F.quotientMeasureFrom 0 := F.partialGroupMeasure_zero_eq
  obtain ⟨-, h_top⟩ : F.unipotentMass ≠ 0 ∧ F.unipotentMass ≠ ∞ :=
    unipotentMass_ne_zero_and_ne_top
  calc F.unipotentMass * ∫⁻ y : T.G, ‖Z.besselVector y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0
    _ = ∫⁻ y : T.G, ‖Z.besselVector y‖ₑ ^ 2 * F.unipotentMass ∂F.quotientMeasureFrom 0 := by
      rw [mul_comm, lintegral_mul_const' _ _ h_top]
    _ = ∫⁻ y : T.G, ν {u : T.G | u * y ∈ Z.val} ∂F.quotientMeasureFrom 0 :=
      lintegral_congr (enorm_sq_besselVector_mul_unipotentMass Z)
    _ = (ν ∗ₘ F.quotientMeasureFrom 0) Z := (mconv_apply_eq_lintegral Z.isOpen.measurableSet).symm
    _ = F.groupMeasure Z := by rw [h_conv]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be
the mass of 𝖴 ∩ K(g) and `W_Z = Z.besselVector`. For fixed `x`, the integral of |⟨W_Z(x), W_Z(y)⟩|²
over `y` in 𝖴∖G, that is against `F.quotientMeasureFrom 0`, times fl², is at most
‖W_Z(x)‖² · vol(K(g)). -/
theorem lintegral_inner_besselVector_sq_mul_le (x : T.G) :
    (∫⁻ y : T.G, ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0) *
        F.unipotentMass * F.unipotentMass ≤
      ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by
  classical
  -- Only the `y` in a set `S` of mass vol(K(g)) / fl count, and `√fl ‖W_Z y‖ ≤ 1` bounds
  -- `√fl |⟨W_Z x, W_Z y⟩|` by `‖W_Z x‖`.
  let θ : Measure T.G := F.quotientMeasureFrom 0
  have h_conv : F.groupMeasure = ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ :=
    F.partialGroupMeasure_zero_eq
  by_cases hx : Z.besselVector x = 0
  · simp [hx]
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ T.besselU, u * x ∈ F.boxSet :=
    (isCut_besselVector Z).exists_mul_mem_box hx
  let S : Set T.G := {y : T.G | ∃ v ∈ T.besselU, v * (y * (u * x)⁻¹) ∈ F.congruenceSubgroup}
  -- By right invariance K(g) has the measure of the coset K(g) `u * x`; unfold along `besselU`.
  have h_mass : F.groupMeasure F.congruenceSubgroup = F.unipotentMass * θ S := by
    have hg : F.levelUnit.val ∈ integers ∧ star F.levelUnit.val = F.levelUnit := h.integral_data.2.2
    calc F.groupMeasure F.congruenceSubgroup
      _ = F.groupMeasure {z : T.G | z * (u * x)⁻¹ ∈ F.congruenceSubgroup} :=
        (measure_preimage_mul_right _ (u * x)⁻¹ _).symm
      _ = F.unipotentMass * θ S := by
        rw [h_conv]
        exact h.ascConv_mconv_unitaryLevel_coset hg
  -- The pairing vanishes outside `S`: the integral point `u * x` normalises K(g).
  have h_supp (y : T.G) (hy : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) : y ∈ S := by
    obtain ⟨v, hv, w, hw, -, h_close⟩ : ∃ v ∈ besselU, ∃ w ∈ besselU,
        v * x ∈ unitaryLevel integers 1 T.splitGram ∧ (v * x)⁻¹ * (w * y) ∈ F.congruenceSubgroup :=
      exists_mem_congruenceSubgroup_of_inner_ne_zero Z hy
    refine ⟨u * v⁻¹ * w, mul_mem (mul_mem hu (inv_mem hv)) hw, ?_⟩
    simpa [mul_assoc] using conj_mem_unitaryLevel (box_eq.le hux) h_close
  have h_bound (y : T.G) :
      ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ^ 2 * F.unipotentMass ≤
        S.indicator (fun _ ↦ ‖Z.besselVector x‖ₑ ^ 2) y := by
    by_cases hy : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ = 0
    · simp [hy]
    have h_schwarz : ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ≤
        ‖Z.besselVector x‖ₑ * ‖Z.besselVector y‖ₑ :=
      coe_le_coe.2 (nnnorm_inner_le_nnnorm _ _)
    rw [Set.indicator_of_mem (h_supp y hy)]
    grw [h_schwarz, mul_pow, mul_assoc, enorm_sq_besselVector_mul_le_one, mul_one]
  calc
    _ ≤ (∫⁻ y : T.G, S.indicator (fun _ ↦ ‖Z.besselVector x‖ₑ ^ 2) y ∂θ) * F.unipotentMass := by
      grw [lintegral_mul_const_le, lintegral_mono h_bound]
    _ ≤ ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by
      grw [lintegral_indicator_const_le, h_mass, mul_assoc, mul_comm F.unipotentMass]

/-- For a large lattice datum `F` and a group `Z` with K(g) ≤ Z ≤ K, let `fl = F.unipotentMass` be
the mass of 𝖴 ∩ K(g) and `W_Z = Z.besselVector`. The integral `F.pairingNormSq` of |⟨W_Z(x),
W_Z(y)⟩|² over (𝖴∖G)², times fl, is at most `Z.massRatio`, the number vol(Z) · vol(K(g)) / fl² for
the Haar measure vol = `F.groupMeasure`. -/
theorem pairingNormSq_mul_le_massRatio :
    F.pairingNormSq Z.besselVector * F.unipotentMass ≤ Z.massRatio := by
  -- Bound the integral over `y`, then integrate over `x` by `lintegral_enorm_sq_besselVector`.
  let θ : Measure T.G := F.quotientMeasureFrom 0
  let I : T.G → ℝ≥0∞ := fun x ↦ ∫⁻ y : T.G, ‖⟪Z.besselVector x, Z.besselVector y⟫_ℂ‖ₑ ^ 2 ∂θ
  have h_le : F.pairingNormSq Z.besselVector * F.unipotentMass * F.unipotentMass ≤
      ∫⁻ x : T.G, ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup ∂θ :=
    calc (∫⁻ x : T.G, I x ∂θ) * F.unipotentMass * F.unipotentMass
      _ ≤ ∫⁻ x : T.G, I x * F.unipotentMass * F.unipotentMass ∂θ := by
        grw [lintegral_mul_const_le, lintegral_mul_const_le]
      _ ≤ ∫⁻ x : T.G, ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup ∂θ :=
        lintegral_mono (lintegral_inner_besselVector_sq_mul_le Z)
  have h_sq_ne_zero : F.unipotentMass ^ 2 ≠ 0 := by simp
  have h_sq_ne_top : F.unipotentMass ^ 2 ≠ ∞ := by simp
  rw [IntermediateGroup.massRatio,
    ENNReal.le_div_iff_mul_le (.inl h_sq_ne_zero) (.inl h_sq_ne_top)]
  calc F.pairingNormSq Z.besselVector * F.unipotentMass * F.unipotentMass ^ 2
    _ = F.unipotentMass * (F.pairingNormSq Z.besselVector * F.unipotentMass * F.unipotentMass) := by
      ring
    _ ≤ F.unipotentMass *
        ∫⁻ x : T.G, ‖Z.besselVector x‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup ∂θ := by
      grw [h_le]
    _ = F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup := by
      rw [lintegral_mul_const' _ _ (groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one),
        ← mul_assoc, lintegral_enorm_sq_besselVector]

/-- For a large lattice datum `F`, a group `Z` with K(g) ≤ Z ≤ K and `x` in the unitary group `T.G`,
write χ_g = `extendedBesselChar F.levelUnit` and W_Z = `Z.besselVector`. The absolute value of ∫_Z
χ_g(y x y⁻¹) dy for `F.groupMeasure`, the inner integral of `F.massIntegral Z`, is the absolute
value of an integral times the mass `F.unipotentMass` of 𝖴 ∩ K(g). That integral is the integral of
⟨W_Z(z), W_Z(z x)⟩ over z for `F.quotientMeasureFrom 0`. -/
theorem enorm_integral_extendedBesselChar_eq_enorm_mul :
    ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ =
      ‖F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 x‖ₑ * F.unipotentMass := by
  let ν : Measure T.G := ascConv heisenbergMeasure (𝔰.ϱ + 2)
  let θ : Measure T.G := F.quotientMeasureFrom 0
  have h_conv : F.groupMeasure = ν ∗ₘ θ := F.partialGroupMeasure_zero_eq
  let f : T.G → ℂ := Set.indicator Z fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)
  have h_on : IntegrableOn (fun z : T.G ↦ extendedBesselChar F.levelUnit (z * x * z⁻¹)) Z
    F.groupMeasure :=
    integrableOn_of_bounded (groupMeasure_ne_top Z.le_unitaryLevel_one) (by fun_prop)
      (.of_forall fun _ ↦ norm_extendedBesselChar_le_one)
  have h_int : Integrable f (ν ∗ₘ θ) := by
    rw [← h_conv]
    exact h_on.integrable_indicator Z.isOpen.measurableSet
  have h_pairing : F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 x =
      ∫ y : T.G, ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ∂θ := by
    simp [partialCorrelation, θ]
  -- Integrate `unipotentMass_mul_inner_besselVector` over `y` against `θ`.
  have h_unfold : ∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure =
      F.unipotentMass.toReal * F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1 x :=
    calc
      _ = ∫ z : T.G, f z ∂(ν ∗ₘ θ) := by rw [← integral_indicator Z.isOpen.measurableSet, h_conv]
      _ = ∫ y : T.G, ∫ u : T.G, f (u * y) ∂ν ∂θ :=
        (integral_mconv h_int).trans (integral_integral_swap (h_int.comp_measurable measurable_mul))
      _ = ∫ y : T.G, F.unipotentMass.toReal * ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ∂θ := by
        simp only [unipotentMass_mul_inner_besselVector Z, f, ν]
      _ = F.unipotentMass.toReal * F.partialCorrelation 0 (frameCorrelation Z.besselVector 1) 1
        x := by
        rw [integral_const_mul, h_pairing]
  -- `toReal_prod` would expand the product `F.unipotentMass`.
  simp [h_unfold, mul_comm F.unipotentMass, ← ofReal_norm, -toReal_prod]

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.FiniteDepth
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Depth, heads and far positions at the finite places

This file proves the facts about a large lattice datum at the finite places that bound the local
Bessel kernels: the sets 𝔡_a are fractional ideals, the heads of a nonvanishing form have integral
leading products, and a position far from the identity forces a small ideal. Here `R = integers` is
the ring of integers of `A`, K is the group of integral points of the unitary group (in statements,
`K : ℕ` is an exponent), K(g) is its principal congruence subgroup of level `g = F.levelUnit`, and
`n = 𝔰.n = ϱ + 1`. In the gauge `Γ` of scale `α` an element `a` has size `i` if `α ^ i * a ∈ R`, and
losses are powers of `Γ.loss = 2 / modulus α`.

## Main definitions and results

* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_ideal_depth_eq`: at a near point the products
  with the stable vectors form an ideal of `R`, and the depth is its index.
* `New.Floors.IntegralPlace.IsLargeLatticeData.prod_mem_of_formMajorant_ne_zero`: the forms vanish
  unless the leading products of both heads are integral.
* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_gauge_of_formMajorant_ne_zero`: a scale
  adapted to two heads.
* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_volume_stableProducts_le`: a large denominator
  of `(x - 1) / g` forces a deep vector.

Notions from other files:
* `New.Floors.IntegralPlace.IsLargeLatticeData`: the place data is given by a lattice, in a
  unimodular unitary group of large rank; its box `F.boxSet` is K.
* `New.Floors.PlaceData.stableProducts`: the set 𝔡_a of the products of e_a with the vectors that
  are stable at two points `x` and `x * y`.
* `New.Floors.PlaceData.IsNear`: `x` is near at `j` if a translate of `x` by
  `T.partialUnitriangularGroup j` lies in the box.
* `New.Floors.PlaceData.IntermediateGroup.besselVector`: for a group `Z` with K(g) ≤ Z ≤ K, the
  vector whose coordinate at the coset K(g) z is `extendedBesselChar F.levelUnit (y * z⁻¹)`.
* `New.Floors.PlaceData.formMajorant`: an integral of moduli of orbital integrals that bounds the
  form of two heads.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.SemilocalField _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

/-- Let `F` be a large lattice datum, `R = integers` the ring of integers of `A` and `P.intUnits`
its set of units. The hypothesis `hB` has two parts: `B` is at least `2`, and the non-units of `R`
have volume at most `B⁻¹`. Then the group `K = unitaryLevel integers 1 T.splitGram` of integral
points of the unitary group has measure at least `2⁻¹ ^ 𝔰.n` for the measure `F.groupMeasure`. -/
theorem inv_two_pow_le_groupMeasure {B : ℝ≥0∞}
    (hB : 2 ≤ B ∧ volume ((P.integers : Set A) \ P.intUnits) ≤ B⁻¹) :
    2⁻¹ ^ 𝔰.n ≤ F.groupMeasure (unitaryLevel integers 1 T.splitGram) := by
  -- The non-units of `R` have volume at most `B⁻¹ ≤ 2⁻¹` and `R` has volume `1`.
  obtain ⟨hB_two, hB_volume⟩ := hB
  have h_units : 2⁻¹ ≤ volume P.intUnits :=
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := one_sub_inv_two.symm
      _ ≤ volume (P.integers : Set A) - volume (P.integers \ P.intUnits) := by
        rw [SemilocalField.volume_O]
        gcongr
        exact hB_volume.trans (ENNReal.inv_le_inv.2 hB_two)
      _ ≤ volume (P.integers \ (P.integers \ P.intUnits)) := le_measure_sdiff
      _ ≤ volume P.intUnits := measure_mono sdiff_sdiff_le
  -- The integral group is the box, of measure at least `volume P.intUnits ^ 𝔰.n`.
  grw [h_units, ← h.box_eq]
  exact h.le_partialGroupMeasure_boxSet 𝔰.ϱ 0 (zero_add _)

/-- For a large lattice datum, the set 𝔡_a = `F.stableProducts a x y` (the coordinates at the dual
of e_a of the vectors that are stable, `F.IsStable a`, at the points x and x y) is c R for some unit
c of A, where R = `integers`. -/
theorem exists_stableProducts_eq_unit_mul_integers (a : Fin 𝔰.ϱ) (x y : T.G) :
    ∃ c : Aˣ, F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} := by
  -- A stable vector `w` with second lift `w + d` is a point `(w, d)` of the lattice on which `X`
  -- is integral. The weight `wt` makes the coordinate of `w` at `e*_a` the leading one: larger
  -- weights belong to the `e*_b`, `b < a`, and to the coordinates of `d` off the `e_b`, `b < a`.
  let M (z : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := z
  let X : Matrix (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) A :=
    fromBlocks (M x⁻¹) 0 (F.levelUnit⁻¹.val • (M x⁻¹ - M (x * y)⁻¹))
      (-F.levelUnit⁻¹.val • M (x * y)⁻¹)
  let wt : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex → ℕ :=
    BesselIndex.level ⊕ᵥ fun k ↦ if BesselIndex.level k < a then 0 else 2 * 𝔰.ϱ + 1
  have hX : HasLeftInv X := by
    refine ⟨fromBlocks (M x) 0 (M (x * y) - M x) (-F.levelUnit.val • M (x * y)), ?_⟩
    simp [X, M, fromBlocks_multiply, smul_smul, mul_sub, sub_mul, mul_assoc]
  have h_close (w d : 𝔰.BesselIndex → A) : X *ᵥ (w ⊕ᵥ d) ∈ intVectors P.integers _ ↔
      (M x⁻¹ *ᵥ w, M (x * y)⁻¹ *ᵥ (w + d)) ∈ F.closePairs := by
    simp [closePairs_eq, X, fromBlocks_mulVec, smul_mulVec, sub_mulVec, neg_mulVec, mulVec_add,
      intVectors, mul_sub, sub_add_eq_sub_sub, ← sub_eq_add_neg]
  have h_zero (w d : 𝔰.BesselIndex → A) :
      (∀ l : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex, wt (.inl (eStar a)) < wt l → (w ⊕ᵥ d) l = 0) ↔
        IsOrthogonalBelow a w ∧ CongrBelow a w (w + d) := by
    simp only [wt, IsOrthogonalBelow, CongrBelow, BesselIndex.level, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, Pi.add_apply]
    grind
  have h_alone : ∀ l : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex,
      wt l = wt (.inl (eStar a)) → l = .inl (eStar a) := by
    simp only [wt, BesselIndex.level, Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq]
    grind
  obtain ⟨c, hc⟩ : ∃ c : Aˣ, ∀ t : A,
      (∃ v : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex → A, X *ᵥ v ∈ intVectors P.integers _ ∧
        (∀ l, wt (.inl (eStar a)) < wt l → v l = 0) ∧
        v (.inl (eStar a)) = t) ↔ c⁻¹.val * t ∈ integers :=
    exists_unit_leadingCoord_iff_mem_integers hX wt (.inl (eStar a)) h_alone
  refine ⟨c, Set.ext fun t ↦ Iff.trans ?_ (hc t)⟩
  constructor
  · rintro ⟨w, ⟨h_orth, w', h_congr, hw⟩, rfl⟩
    have h_add : w + (w' - w) = w' := add_sub_cancel w w'
    refine ⟨w ⊕ᵥ (w' - w), (h_close w (w' - w)).2 ?_, (h_zero w (w' - w)).2 ⟨h_orth, ?_⟩, rfl⟩
    · rwa [h_add]
    · rwa [h_add]
  · rintro ⟨v, hv_int, hv_zero, rfl⟩
    rw [← Sum.elim_comp_inl_inr v] at hv_int hv_zero
    obtain ⟨h_orth, h_congr⟩ :
        IsOrthogonalBelow a (v ∘ .inl) ∧ CongrBelow a (v ∘ .inl) (v ∘ .inl + v ∘ .inr) :=
      (h_zero (v ∘ .inl) (v ∘ .inr)).1 hv_zero
    exact ⟨v ∘ .inl,
      ⟨h_orth, v ∘ .inl + v ∘ .inr, h_congr, (h_close (v ∘ .inl) (v ∘ .inr)).1 hv_int⟩, rfl⟩

/-- For a large lattice datum, let x be near at a + 1. Then the set 𝔡_a = `F.stableProducts a x y`,
the coordinates at the dual of e_a of the vectors that are stable at x and x y, lies in the ring of
integers. -/
theorem stableProducts_subset {a : Fin 𝔰.ϱ} (h_near : F.IsNear (a + 1) x) :
    F.stableProducts a x y ⊆ P.integers := by
  -- If `ξ x` is integral, so is `ξ w = (ξ x) (x⁻¹ w)`, which has the same product with `e_a`.
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ T.partialUnitriangularGroup (a + 1), ξ * x ∈ F.boxSet := h_near
  rintro _ ⟨w, ⟨h_orth, w', -, hw⟩, rfl⟩
  rw [closePairs_eq] at hw
  have hw_int : x⁻¹.val.val *ᵥ w ∈ intVectors integers 𝔰.BesselIndex := hw.left
  obtain ⟨hξx_int, -⟩ : ξ * x ∈ unitaryLevel integers 1 T.splitGram := box_eq.le h_box
  have h_int : (ξ.val.val *ᵥ w) (eStar a) ∈ integers := by
    simpa [mul_assoc] using hξx_int.isIntMatrix.mulVec hw_int (eStar a)
  rwa [partialUnitriangularGroup_mulVec_eStar hξ a.val.lt_succ_self h_orth] at h_int

/-- For a large lattice datum and a group Z between the congruence subgroup K(g) and the integral
group K, if the finite Bessel vectors `Z.besselVector` at two points x and z are not orthogonal,
then for each a and each y the set 𝔡_a = `F.stableProducts a x y` contains a unit c of A lying in
the ring `integers`, and has volume at most the modulus of c. -/
theorem exists_unit_mem_stableProducts (a : Fin 𝔰.ϱ) {z : T.G} (y : T.G)
    (h_inner : ⟪Z.besselVector x, Z.besselVector z⟫_ℂ ≠ 0) :
    ∃ c : Aˣ, c.val ∈ integers ∧ c.val ∈ F.stableProducts a x y ∧
      volume (F.stableProducts a x y) ≤ P.modulus c := by
  obtain ⟨c, hc⟩ : ∃ c : Aˣ, F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} :=
    exists_stableProducts_eq_unit_mul_integers a x y
  obtain ⟨u, hu, v, hv, hux, -⟩ : ∃ u ∈ besselU, ∃ v ∈ besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * z) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_inner
  have h_near : F.IsNear (a + 1) x := ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu,
    box_eq.ge hux⟩
  have hc_mem : c.val ∈ F.stableProducts a x y := hc.ge (by simp)
  have h_volume : volume (F.stableProducts a x y) = P.modulus c := by
    rw [hc, volume_setOf_mul_mem, modulus_inv, inv_inv]
  exact ⟨c, stableProducts_subset h_near hc_mem, hc_mem, h_volume.le⟩

/-- Let `F` be a large lattice datum with level unit `F.levelUnit`. Let `Z` be a group between the
congruence subgroup K(g) and the integral group K. Let `Γ` be a gauge, a notion of size together
with a scale. If the finite Bessel vectors `Z.besselVector x` and `Z.besselVector y` are not
orthogonal, there are u, v in the Bessel unipotent group `besselU` with (a) u x and v y in the box
`F.boxSet` of integral points, and (b) `Γ.HasMatrixSize 2` holding for (v y − u
x) / `F.levelUnit`. -/
theorem exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero {Γ : Gauge F}
    (h_inner : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) :
    ∃ u ∈ besselU, ∃ v ∈ besselU,
      -- (a)
      u * x ∈ F.boxSet ∧ v * y ∈ F.boxSet ∧
      -- (b)
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val)) := by
  obtain ⟨u, hu, v, hv, hux, h_close⟩ : ∃ u ∈ besselU, ∃ v ∈ besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * y) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_inner
  -- `(v y - u x) / g = u x · ((u x)⁻¹ v y - 1) / g` is a product of integral matrices.
  have h_int : IsIntMatrix integers (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val)) := by
    obtain ⟨hux_int, -⟩ := hux
    obtain ⟨-, h_congr⟩ := h_close
    simpa [mul_sub, mul_assoc, Units.smul_def] using hux_int.isIntMatrix.mul h_congr
  have hvy : v * y ∈ unitaryLevel integers 1 T.splitGram := by
    simpa [mul_assoc] using mul_mem hux (unitaryLevel_le_unitaryLevel_one h_close)
  -- The box is the integral group, and an integral column `ω` has size `1`, as `(ω, ω)` is a
  -- close pair.
  have h_size (ω : 𝔰.BesselIndex → A) (hω : ω ∈ intVectors P.integers 𝔰.BesselIndex) :
      ω ∈ Γ.vecsOfSize 1 := by
    have h_pair : (ω, ω) ∈ F.closePairs := closePairs_eq.ge ⟨hω, by simp⟩
    exact (Γ.mem_vecsOfSize_of_mem_closePairs h_pair).1
  exact ⟨u, hu, v, hv, box_eq.ge hux, box_eq.ge hvy,
    fun i j ↦ mem_ofSize_mono (h_size _ (fun k ↦ h_int k j) i)⟩

/-- Let `F` be a large lattice datum with level unit `g`, let `Z` be a group between the congruence
subgroup K(g) = `F.congruenceSubgroup` and the group of integral points, and let `p`, `q` be any two
sequences of units. A point `x` at which the majorant `F.formMajorant` of their form of floor `j`,
for the Bessel vector of `Z`, does not vanish lies in `F.positions`, the set of products of a
conjugate of an element of the Bessel unipotent group `besselU` and an element of K(g). -/
theorem mem_positions_of_formMajorant_ne_zero {F : PlaceData ι T (m + 1)} {x : T.G}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ}
    (hx : F.formMajorant j p q Z.besselVector x ≠ 0) :
    x ∈ F.positions := by
  -- Some frames `σ * y` and `σ * y * x` pair; by
  -- `PlaceData.exists_mem_congruenceSubgroup_of_inner_ne_zero`, `x` is then a conjugate by `σ * y`
  -- of an element of `besselU`, times an element of `F.congruenceSubgroup`, which is the form of a
  -- position.
  obtain ⟨y, -, hy⟩ :
      ∃ y ∈ floorGroup 0,
        F.pivotL1Norm j (frameCorrelation Z.besselVector 1) y (y * x) *
          F.pivotL1Norm j (frameCorrelation Z.besselVector (weylRatio j p q))
            ((weylElem j p)⁻¹ * y) ((weylElem j p)⁻¹ * y * x) ≠ 0 :=
    exists_ne_zero_of_ae ae_partialGroupMeasure_mem hx
  obtain ⟨σ, -, h_pair⟩ :
      ∃ σ ∈ floorGroup j, ⟪Z.besselVector (σ * y), Z.besselVector (1 * (σ * (y * x)))⟫_ℂ ≠ 0 :=
    exists_ne_zero_of_pivotL1Norm_ne_zero (left_ne_zero_of_mul hy)
  rw [one_mul] at h_pair
  obtain ⟨u, hu, v, hv, -, h_lev⟩ :
      ∃ u ∈ besselU, ∃ v ∈ besselU,
        u * (σ * y) ∈ unitaryLevel integers 1 T.splitGram ∧
        (u * (σ * y))⁻¹ * (v * (σ * (y * x))) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_pair
  have h_positions (z : T.G) : z ∈ F.positions ↔
      ∃ a : T.G, (∃ s : T.G, ∃ w ∈ besselU, s⁻¹ * w * s = a) ∧ ∃ k ∈ F.congruenceSubgroup,
        a * k = z := by
    obtain ⟨-, -, -, -, h_eq⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
    rw [h_eq]
    exact Set.mem_mul
  have h_factor :
      (σ * y)⁻¹ * (v⁻¹ * u) * (σ * y) * ((u * (σ * y))⁻¹ * (v * (σ * (y * x)))) = x := by
    simp [mul_assoc]
  exact (h_positions x).2 ⟨_, ⟨σ * y, v⁻¹ * u, mul_mem (inv_mem hv) hu, rfl⟩, _, h_lev, h_factor⟩

/-- Let `d i`, `i < ϱ`, be units of `A` lying in `integers`, and let `σ ≤ 1` satisfy `σ ^ 2 ≤ |d i|`
for `j ≤ i`. Then the `d i` with `j ≤ i` have a common multiple `C` in `integers`, a unit of `A`
fixed by the involution, of modulus at least `σ ^ (4 n)`. -/
theorem exists_star_eq_common_multiple {j : ℕ} {d : Fin 𝔰.ϱ → Aˣ}
    (hd_int : ∀ i : Fin 𝔰.ϱ, (d i).val ∈ P.integers) {σ : ℝ≥0∞} (hσ_le : σ ≤ 1)
    (hd_modulus : ∀ i : Fin 𝔰.ϱ, j ≤ i → σ ^ 2 ≤ P.modulus (d i)) :
    ∃ C : Aˣ, C.val ∈ P.integers ∧ star C.val = C.val ∧
      (∀ i : Fin 𝔰.ϱ, j ≤ i → (C / d i).val ∈ P.integers) ∧
      σ ^ (4 * 𝔰.n) ≤ P.modulus C := by
  have hd_star (i : Fin 𝔰.ϱ) : star (d i).val ∈ P.integers :=
    isAdelic.toIsStarStable.star_mem (hd_int i)
  let C : Aˣ := ∏ i : Fin 𝔰.ϱ with j ≤ i.val, d i * star (d i)
  have hC : C.val ∈ P.integers := by simp [C, hd_int, hd_star, prod_mem, mul_mem]
  have hC_star : star C.val = C.val := by simp [C, mul_comm]
  have hC_div (i : Fin 𝔰.ϱ) (hi : j ≤ i) : (C / d i).val ∈ P.integers := by
    have h_quot : C / d i = (∏ k ∈ ({k : Fin 𝔰.ϱ | j ≤ k.val} : Finset (Fin 𝔰.ϱ)).erase i, d k) *
        ∏ k : Fin 𝔰.ϱ with j ≤ k.val, star (d k) := by
      simp [C, hi, prod_mul_distrib, mul_div_right_comm, prod_erase_eq_div]
    simp [h_quot, hd_int, hd_star, prod_mem, mul_mem]
  have h_card : 2 * 2 * #{i : Fin 𝔰.ϱ | j ≤ i.val} ≤ 4 * 𝔰.n := by grind [card_finset_fin_le]
  refine ⟨C, hC, hC_star, hC_div, ?_⟩
  calc σ ^ (4 * 𝔰.n)
    _ ≤ ∏ i : Fin 𝔰.ϱ with j ≤ i.val, (σ ^ 2) ^ 2 := by
      simpa [← pow_mul] using pow_le_pow_right_of_le_one' hσ_le h_card
    _ ≤ ∏ i : Fin 𝔰.ϱ with j ≤ i.val, P.modulus (d i) ^ 2 :=
      prod_le_prod (fun _ _ ↦ by positivity) fun i hi ↦ pow_le_pow_left' (hd_modulus i (by simpa using hi)) 2
    _ = P.modulus C := by simp [C, sq]

/-- Let `F` be a large lattice datum with level unit `g`, let `Z` be a group between the congruence
subgroup of level `g` and the group of integral points, let `n = 𝔰.n`, and let `Γ` be the gauge of
scale `α`, in which size 1 means that `α` times the element lies in `integers` and
`Γ.loss = 2 / modulus α`. Let `c` divide every common denominator in `integers` of the entries of
`(x - 1) / g`, let `σ < 1` satisfy `modulus c * Γ.loss ^ (10 n · 99 n) ≤ σ ^ (400 n²)`, let `p`, `q`
be heads of length `j ≤ ϱ` for `Γ`, and let `g⁻¹` have size 1 if `j ≠ 0`. Suppose that the Bessel
vectors of `Z` at `y` and `y * x` are not orthogonal and that these two points, moved back by the
Weyl elements `weylElem j p` and `weylElem j q`, are near at `j`. Then for some `i ≥ j` the set
`F.stableProducts i y x`, the coordinates at the dual of e_i of the vectors that are stable at `y`
and `y * x`, has volume at most `σ ^ 2`. -/
theorem exists_volume_stableProducts_le {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
    {x y : T.G} (Z : F.IntermediateGroup) {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
    {α : Aˣ} {hα_mem : α.val ∈ integers} {hα_star : star α.val = α.val}
    (hΓ : Γ = h.gauge α hα_mem hα_star) (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) {c : Aˣ} {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hσ_bound : P.modulus c * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2))
    (h_den : ∀ ε : A, ε ∈ integers →
      (∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) →
        c⁻¹.val * ε ∈ integers)
    (h_pair : ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ≠ 0)
    (hp_near : F.IsNear j ((weylElem j p)⁻¹ * y))
    (hq_near : F.IsNear j ((weylElem j q)⁻¹ * (y * x))) :
    ∃ i : Fin 𝔰.ϱ, j ≤ i ∧ volume (F.stableProducts i y x) ≤ σ ^ 2 := by
  by_contra! h_large
  -- Each ideal holds a unit `d i` lying in `integers` whose modulus bounds the volume of the ideal.
  have h_units (i : Fin 𝔰.ϱ) : ∃ d : Aˣ, d.val ∈ integers ∧ d.val ∈ F.stableProducts i y x ∧
      volume (F.stableProducts i y x) ≤ P.modulus d :=
    exists_unit_mem_stableProducts Z i x h_pair
  choose d hd_int hd_mem hd_vol using h_units
  obtain ⟨C, hC, hC_star, hC_div, hC_md⟩ : ∃ C : Aˣ, C.val ∈ P.integers ∧ star C.val = C.val ∧
      (∀ i : Fin 𝔰.ϱ, j ≤ i → (C / d i).val ∈ P.integers) ∧ σ ^ (4 * 𝔰.n) ≤ P.modulus C :=
    exists_star_eq_common_multiple hd_int hσ_lt.le fun i hi ↦
      (h_large i hi).le.trans (hd_vol i)
  -- In the gauge of scale `α ^ (10 * 𝔰.n) * C` every `(d i)⁻¹`, `j ≤ i`, has size 1, so by
  -- `Gauge.hasMatrixSize_sub_one_of_stableProducts` the matrix `(x - 1) / g` has size `99 * 𝔰.n`.
  have h_scale : (α ^ (10 * 𝔰.n) * C).val ∈ integers := mul_mem (pow_mem hα_mem _) hC
  let Γ' : Gauge F :=
    h.gauge (α ^ (10 * 𝔰.n) * C) h_scale (by simp [hα_star, hC_star, mul_comm])
  have h_subset : Γ.ofSize (10 * 𝔰.n) ⊆ Γ'.ofSize 1 := by
    intro b hb
    have hb_int : α.val ^ (10 * 𝔰.n) * b ∈ integers := by simpa [hΓ] using hb
    simpa [Γ', mul_left_comm C.val, mul_assoc] using mul_mem hC hb_int
  have hd_inv (i : Fin 𝔰.ϱ) (hi : j ≤ i) : (d i)⁻¹.val ∈ Γ'.ofSize 1 := by
    simpa [Γ', mul_assoc, div_eq_mul_inv] using mul_mem (pow_mem hα_mem _) (hC_div i hi)
  have h_size : Γ'.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ'.hasMatrixSize_sub_one_of_stableProducts Γ hj hp_head hq_head hg_size (fun _ ↦ h_subset)
      (exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero Z h_pair) hp_near hq_near
      fun i hi ↦ ⟨d i, hd_mem i, hd_inv i hi⟩
  -- That power of the scale is then a common denominator, so `c` divides it.
  have h_entries (i k : 𝔰.BesselIndex) :
      (α ^ (10 * 𝔰.n) * C).val ^ (99 * 𝔰.n) * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈
        integers :=
    h_size i k
  have h_dvd : c⁻¹.val * (α ^ (10 * 𝔰.n) * C).val ^ (99 * 𝔰.n) ∈ integers :=
    h_den _ (pow_mem h_scale _) h_entries
  have h_md : P.modulus (c⁻¹ * C ^ (99 * 𝔰.n)).val ≤ Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) := by
    refine Γ.modulus_le _ _ ?_
    simpa [hΓ, ← pow_mul, mul_left_comm c⁻¹.val, mul_pow] using h_dvd
  -- Compare moduli: `4 * 99 < 400` leaves a spare factor `σ < 1`.
  let X : ℝ≥0∞ := P.modulus (C ^ (99 * 𝔰.n)).val
  have hX_zero : X ≠ 0 := by simp [X]
  have hX_top : X ≠ ∞ := by simp [X]
  have hX_lt : X < X :=
    calc X = P.modulus c * P.modulus (c⁻¹ * C ^ (99 * 𝔰.n)).val := by simp [X, ← map_mul]
      _ ≤ σ ^ (400 * 𝔰.n ^ 2) := by grw [h_md, hσ_bound]
      _ ≤ σ * (σ ^ (4 * 𝔰.n)) ^ (99 * 𝔰.n) := by
        simpa only [← pow_mul, ← pow_succ'] using pow_le_pow_right_of_le_one' hσ_lt.le (by lia)
      _ ≤ σ * X := by grw [hC_md, ← map_pow, ← C.val_pow_eq_pow_val]
      _ < X := by simpa using ENNReal.mul_lt_mul_left hX_zero hX_top hσ_lt
  exact hX_lt.false

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Gains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.isHaarMeasure_groupMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Two frames: separation and the gains at one position

A weight made of depths separates the two frames. At a fixed position the form then gains from a
frequency, from two different heads, or from a deep vector. Throughout, θ_l is `F.floorMeasure l`,
and w_p is the Weyl element `weylElem j p` of a head `p` of length `j`.

Notions from other files:
* `PlaceData.IsNear`: `g` is near at `j` if `partialUnitriangularGroup j` moves it into the box
  `F.boxSet`.
* `PlaceData.partialCorrelation`, `PlaceData.pivotL1Norm`: the correlation of a kernel from floor
  `j` on, and the integral over floor `j` (the pivot) of the modulus of the correlation from floor
  `j + 1` on.
* `PlaceData.depthWeight`, `PlaceData.weightedSquareSum`: the product of the powers depth^(-s) over
  the first `j` vectors, and the sum over the floors from `j` on of the weighted squared
  correlations.
* `Gauge.weightedSquareProduct`: the product of the second moments `F.weightedSquareIntegral` of the
  two correlations, times a constant that depends on the gauge and on the head `p`.

## Main definitions and results

* `New.Floors.Gauge.sq_lintegral_le_mul_lintegral`,
  `New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section`: separating the frames, also
  with a pivot on a section.
* `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_char`: the gain from a frequency.
* `New.Floors.Gauge.partialCorrelation_mul_eq_integral_sectionPoint`,
  `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`: the phase of the lifts and the gain from
  two heads.
* `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus`: the cut at the first deep
  vector.
* `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`,
  `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`,
  `New.Floors.Gauge.formMajorant_zero_sq_le_of_hasDeepVector`: the gains from a deep vector.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {ξ : Aˣ} {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

variable {j p q W x}

/-- With no head, both pivots give the same integral: the majorant of floor `0` for the heads `1`,
`1` is the square of the integral `F.pivotL1Norm` over the pivot of the kernel ⟨W y, W y'⟩ at
the points `1`, `x`. -/
lemma PlaceData.formMajorant_zero_eq :
    F.formMajorant 0 1 1 W x = F.pivotL1Norm 0 (frameCorrelation W 1) 1 x ^ 2 := by
  simp [formMajorant, descConv, weylRatio, sq]

/-- One position, no head. Let `W` be a cut Bessel function and `x` a position, and take both
sequences p, q equal to the constant `1`. Suppose every active point g has a floor a with
`σ⁻¹ ≤ F.depth a g x`; at floor `0`, g is active when ⟨W g, W (g x)⟩ ≠ 0. Then
`F.formMajorant 0 1 1 W x ^ 2` is at most `(σ ^ F.volumeExponent) ^ 2` times
`Γ.weightedSquareProduct 0 1 1 W x`, the product of the second moments with its constants. -/
theorem Gauge.formMajorant_zero_sq_le_of_hasDeepVector (hk : F.IsCut W) (hx : x ∈ F.positions)
    {σ : ℝ≥0∞} (h_deep : F.HasDeepVector 0 1 1 W x σ⁻¹) :
    F.formMajorant 0 1 1 W x ^ 2 ≤ (σ ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct 0 1 1 W
      x := by
  let k : T.G → T.G → ℂ := frameCorrelation W 1
  -- At floor `0` every point is near, as soon as the box is not empty. So a point is active if
  -- its correlation is not zero.
  have h_near {z : T.G} (y : T.G) (hy : W y ≠ 0) : F.IsNear 0 z := by
    obtain ⟨u, -, hu_box⟩ : ∃ u ∈ T.besselU, u * y ∈ F.boxSet := hk.exists_mul_mem_box hy
    exact ⟨u * y * z⁻¹, by simp, by simpa using hu_box⟩
  have h_deep_orbit (y : T.G) (_ : y ∈ floorGroup 0) (hy : k (y * 1) (y * (1 * x)) ≠ 0) :
      ∃ a : Fin 𝔰.ϱ, 0 ≤ a.val ∧ σ⁻¹ ≤ F.depth a (y * 1) x := by
    have h_pair : ⟪W y, W (y * x)⟫_ℂ ≠ 0 := by simpa [k] using hy
    have h_ne : W y ≠ 0 := fun h ↦ h_pair (by simp [h])
    simpa using h_deep y ⟨h_pair, h_near y h_ne, h_near y h_ne⟩
  -- The gain for one pivot; the weight of length `0` is `1`.
  have h_pivot_le : F.pivotL1Norm 0 k 1 x ^ 2 ≤
      σ ^ F.volumeExponent * Γ.floorsConst * F.weightedSquareSum k x 0 1 := by
    have ker : F.IsPairingKernel 0 k 1 := Γ.isPairingKernel_frameCorrelation_one hk 0
    simpa [depthWeight] using Γ.pivotL1Norm_sq_le_of_deep (l := 0) (g := 1) ker hx h_deep_orbit
  have h_norm : Γ.weightedSquareProduct 0 1 1 W x =
      Γ.floorsConst ^ 3 * F.weightedSquareSum k x 0 1 ^ 2 := by
    simp [k, descConv, weylRatio, Gauge.weightedSquareProduct, PlaceData.weightedSquareIntegral,
      mul_assoc, sq]
  have h_const : Γ.floorsConst ^ 2 ≤ Γ.floorsConst ^ 3 :=
    pow_le_pow_right₀ (one_le_pow₀ Γ.one_le_loss) (by norm_num)
  calc F.formMajorant 0 1 1 W x ^ 2
      = (F.pivotL1Norm 0 k 1 x ^ 2) ^ 2 := by rw [formMajorant_zero_eq]
    _ ≤ (σ ^ F.volumeExponent * Γ.floorsConst * F.weightedSquareSum k x 0 1) ^ 2 := by
        grw [h_pivot_le]
    _ = (σ ^ F.volumeExponent) ^ 2 *
          (Γ.floorsConst ^ 2 * F.weightedSquareSum k x 0 1 ^ 2) := by ring
    _ ≤ _ := by grw [h_norm, h_const]

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.FiniteShells
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Shells, decay and mass at the finite places

The positions `x` are sorted by the ideal of the denominators of `(x - 1) / g`, and into dyadic
shells by its index. The sum over the shells gives the decay of the forms in the frequency and the
mass. Here `R = P.integers` is the ring of integers of `A`, `g = F.levelUnit` is the level unit of
the place datum `F`, `ϱ = 𝔰.ϱ`, `n = 𝔰.n = ϱ + 1` and `k = 𝔰.k`.

Notions from other files:
* `New.Floors.IntegralPlace.IsLargeLatticeData.gauge`: the gauge of scale `α`, for a unit `α` of `A`
  that is integral and fixed by the involution; size `j` means `α ^ j * x ∈ R`, and the loss is
  `2 / modulus α`.
* `New.Floors.Size.IsHead`: `p` is a head of length `j` if the inverses of the products
  `p 0 ⋯ p (l - 1)`, `l ≤ j`, have size 1.
* `New.Floors.PlaceData.HasDeepVector`: at a given position, every active point has a vector after
  the head of at least the given depth.
* `New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`: the modulus of
  the integrand of the form of floor `j` at a position, and a majorant of it that does not depend on
  the weight.
* `New.Floors.PlaceData.IntermediateGroup`: an integral group `Z` that contains the congruence group
  `K(g) = F.congruenceSubgroup`.

## Main definitions and results

* `New.Floors.PlaceData.dyadicShell`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.isShell_dyadicShell`: the shells; each collects few
  ideals.
* `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`: the sum over the shells.
* `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le`: the decay in the frequency.
* `New.Floors.IntegralPlace.IsLargeLatticeData.setLIntegral_compl_congruenceSubgroup_le`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.massIntegral_le_main_add_error`: the positions
  outside `K(g)` contribute little to the mass.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.SemilocalField _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

variable {j K : ℕ} (r t : ℕ) {p q : ℕ → Aˣ} {ξ : Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
  (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) (ht : t + 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.k)

omit h in
/-- For `x` in the group `T.G` and `g = F.levelUnit`, the common denominators in `R = P.integers` of
the entries of `(x - 1) / g` form a principal ideal `J = c R`, where `c ∈ R` is a unit of `A`, and
`J` has finite index `(modulus c)⁻¹`. -/
theorem exists_denominator_ideal (x : T.G) :
    ∃ (c : Aˣ) (J : Ideal P.integers),
      c.val ∈ integers ∧
      J.cardQuot ≠ 0 ∧
      J.cardQuot = (P.modulus c)⁻¹ ∧
      integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} ∧
      {ε : A | ε ∈ integers ∧
        ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers} =
          integers.subtype '' J := by
  -- Take `c = t⁻¹` for the content `t` of the vector `D` that lists `1` and these entries.
  classical
  let D (i : Option (𝔰.BesselIndex × 𝔰.BesselIndex)) : A :=
    i.elim 1 (F.levelUnit⁻¹.val • (x.val.val - 1)).uncurry
  obtain ⟨t, -, -, -, ht⟩ :
      ∃ t : Aˣ, ∃ r ∈ intVectors integers _, r ⬝ᵥ D = t ∧
        ∀ ε : A, (∀ i, ε * D i ∈ integers) ↔ t * ε ∈ integers :=
    exists_content (i := none) isUnit_one
  have hc : t⁻¹.val ∈ integers := by simpa [D] using (ht t⁻¹.val).2 (by simp) none
  obtain ⟨J, hJ_ne, hJ, hJ_card⟩ :
      ∃ J : Ideal P.integers, J.cardQuot ≠ 0 ∧
        integers.subtype '' J = {ε : A | t⁻¹⁻¹.val * ε ∈ integers} ∧
        J.cardQuot = (P.modulus t⁻¹.val)⁻¹ :=
    exists_ideal_cardQuot_eq t⁻¹ hc
  -- A common denominator of `1` and the entries is an `ε` with `t ε` integral.
  have h_den (ε : A) :
      (ε ∈ integers ∧
        ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) ↔
      t * ε ∈ integers := by
    rw [← ht ε, Option.forall, Prod.forall]
    simp only [D, Option.elim, Function.uncurry, mul_one]
  refine ⟨t⁻¹, J, hc, hJ_ne, hJ_card, hJ, ?_⟩
  rw [hJ, inv_inv]
  exact Set.ext h_den

omit h in
/-- If the shell `F.idealShell J` has a point `x`, then `J = c R` for a unit `c` of `A` that lies in
`R = P.integers`, and the index of `J` is `(modulus c)⁻¹`. -/
theorem exists_generator_of_mem_idealShell {J : Ideal P.integers} {x : T.G}
    (hx : x ∈ F.idealShell J) :
    ∃ c : Aˣ,
      c.val ∈ integers ∧
      J.cardQuot = (P.modulus c)⁻¹ ∧
      integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} := by
  obtain ⟨c, J', hc, -, h_card, hJ', h_den'⟩ := exists_denominator_ideal (F := F) x
  obtain ⟨-, h_den⟩ := hx
  have h_image : integers.subtype '' (J' : Set P.integers) =
      integers.subtype '' (J : Set P.integers) := h_den'.symm.trans h_den
  obtain rfl : J' = J :=
    SetLike.coe_injective (integers.subtype_injective.image_injective h_image)
  exact ⟨c, hc, h_card, hJ'⟩

/-- An ideal of denominators of large index forces a deep vector. Let `F` be a large lattice datum
with level unit `g = F.levelUnit`, and let `Γ = h.gauge α` be the gauge of scale `α`. Let `p`, `q`
be heads of length `j ≤ 𝔰.ϱ` for `Γ`, and let `g⁻¹` have size 1 if `j ≠ 0`. Let `x` lie in the shell
`F.idealShell J` of the ideal `J` of `R = P.integers`. Suppose `σ < 1` and
`Γ.loss ^ (990 𝔰.n²) ≤ σ ^ (400 𝔰.n²) · J.cardQuot`. Then
`F.HasDeepVector j p q Z.besselVector x (σ²)⁻¹` holds: at every point `y` that is active at `x` for
the Bessel vector of `Z`, the depth `F.depth a y x` is at least `σ⁻²` for some index `a ≥ j`. -/
theorem hasDeepVector_of_mem_idealShell {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
    {α : Aˣ} {hα : α.val ∈ integers} {hα_star : star α.val = α} (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1)
    {J : Ideal P.integers} {x : T.G} (hx : x ∈ F.idealShell J) {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hσ : Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) :
    F.HasDeepVector j p q Z.besselVector x (σ ^ 2)⁻¹ := by
  obtain ⟨c, -, h_card, hJ_eq⟩ :
      ∃ c : Aˣ, c.val ∈ integers ∧ J.cardQuot = (P.modulus c)⁻¹ ∧
        integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} :=
    exists_generator_of_mem_idealShell hx
  obtain ⟨-, hx_den⟩ := hx
  have h_root : P.modulus c * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) := by
    obtain ⟨hc_ne_zero, hc_ne_top⟩ := modulus_ne_zero_and_ne_top c
    grw [hσ, h_card, mul_left_comm, ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top, mul_one]
  have h_dvd (ε : A) (hε : ε ∈ integers)
      (h_den : ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) :
      c⁻¹.val * ε ∈ integers :=
    (hx_den.trans hJ_eq).subset ⟨hε, h_den⟩
  exact hasDeepVector_inv_iff.2 fun y ⟨hy, h_near_p, h_near_q⟩ ↦
    exists_volume_stableProducts_le Z hj hΓ hp_head hq_head hg_size hσ_lt h_root h_dvd hy h_near_p
      h_near_q

/-- Let `F` be a large lattice datum, `Γ` a gauge and `J` an ideal of finite index of
`R = P.integers`. Then some gauge `Γ'` contains the shell `F.idealShell J` in `Γ'.positionsOfSize`:
for every position `x` in it, the matrix `(x - 1) / F.levelUnit` has size 1 for `Γ'`. Moreover
`Γ'.loss ≤ Γ.loss · J.cardQuot²`, where `J.cardQuot = [R : J]`. -/
theorem exists_gauge_idealShell_subset {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
    (Γ : Gauge F) {J : Ideal P.integers} (hJ : J.cardQuot ≠ 0) :
    ∃ Γ' : Gauge F, F.idealShell J ⊆ Γ'.positionsOfSize ∧ Γ'.loss ≤ Γ.loss * J.cardQuot ^ 2 := by
  obtain h_empty | ⟨x₀, hx₀⟩ := (F.idealShell J).eq_empty_or_nonempty
  · have one_le : (1 : ℝ≥0∞) ≤ J.cardQuot := by exact_mod_cast hJ.pos
    exact ⟨Γ, h_empty.le.trans (Set.empty_subset _), le_mul_of_one_le_right' (one_le_pow₀ one_le)⟩
  -- In the gauge of scale `star c * c` the matrices `(x - 1) / F.levelUnit` have size 1, and its
  -- `loss` is `2 / modulus c ^ 2 = 2 [R : J] ^ 2`.
  obtain ⟨c, hc, h_card, hJ_eq⟩ :
      ∃ c : Aˣ, c.val ∈ integers ∧ J.cardQuot = (P.modulus c)⁻¹ ∧
        integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} :=
    exists_generator_of_mem_idealShell hx₀
  have hc_star : star c.val ∈ integers := isAdelic.toIsStarStable.star_mem hc
  refine ⟨h.gauge (star c * c) (mul_mem hc_star hc),
    fun x ⟨hx_pos, hx_den⟩ ↦ ⟨hx_pos, fun i k ↦ ?_⟩, ?_⟩
  · have hc_gen : c.val ∈ {ε : A | c⁻¹.val * ε ∈ integers} := by simp
    obtain ⟨-, h_den⟩ : c.val ∈ integers ∧
        ∀ i k : 𝔰.BesselIndex, c.val * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers :=
      (hx_den.trans hJ_eq).superset hc_gen
    simpa [mul_assoc] using mul_mem hc_star (h_den i k)
  · grw [h_card, ← Γ.two_le_loss]
    simp [div_eq_mul_inv, sq, ENNReal.mul_inv]

/-- For `N ≠ 0`, the least power of two that is at least `N` is at most `2 N`. -/
theorem two_pow_clog_le_two_mul {N : ℕ} (hN : N ≠ 0) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  obtain rfl | h_one := (Nat.one_le_iff_ne_zero.2 hN).eq_or_lt
  · simp
  · have h_pred : 2 ^ (Nat.clog 2 N).pred < N := Nat.pow_pred_clog_lt_self one_lt_two h_one
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h_one), pow_succ']
    omega

/-- Let `F` be a large lattice datum with level unit `g = F.levelUnit`, let `Γ = h.gauge α` be the
gauge of scale `α`, let `p`, `q` be heads of length `j ≤ ϱ` for `Γ`, and let `g⁻¹` have size 1
unless `j = 0`. Then `F.dyadicShell t` is a shell of height `2 ^ t` for the Bessel vector of `Z`: it
is covered by the position balls of few gauges `Γ'` with `Γ'.loss ≤ Γ.loss (2 ^ t)²`, and a large
height forces a deep vector. -/
theorem isShell_dyadicShell {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ) {α : Aˣ}
    {hα : α.val ∈ integers} {hα_star : star α.val = α} (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) (t : ℕ) :
    Γ.IsShell j p q Z.besselVector (F.dyadicShell t) (2 ^ t) := by
  classical
  have h_one_le : (1 : ℝ≥0∞) ≤ 2 ^ t := one_le_pow₀ one_le_two
  refine ⟨h_one_le, by finiteness, ?few_gauges, fun x hx σ hσ_lt hσ ↦ ?deep_vector⟩
  case few_gauges =>
    -- Take one gauge `G J` for each of the finitely many ideals of index at most `2 ^ t`.
    obtain ⟨h_zeta, hm : m < 9 * 𝔰.n, -⟩ := h.zeta_le_and_le_card
    -- As `idealZeta P.integers m ≤ 2`, at most `2 (2 ^ t) ^ m` ideals have index at most `2 ^ t`.
    have h_zeta_two : idealZeta P.integers m ≤ 2 := le_two_of_pow_le_ofReal h_zeta
    have h_ne_zero : ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m ≠ 0 := by simp
    obtain ⟨h_finite, h_card⟩ :
        ∃ h_finite : {J : {J : Ideal P.integers // J.cardQuot ≠ 0} |
            ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m ≤ (J.val.cardQuot : ℝ≥0∞)⁻¹ ^ m}.Finite,
          (#h_finite.toFinset : ℝ≥0∞) ≤ 2 / ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m :=
      ENNReal.finset_card_const_le_le_of_tsum_le ofNat_ne_top h_zeta_two h_ne_zero
    have h_gauge (J : {J : Ideal P.integers // J.cardQuot ≠ 0}) :
        ∃ Γ' : Gauge F, F.idealShell J.val ⊆ Γ'.positionsOfSize ∧
          Γ'.loss ≤ Γ.loss * J.val.cardQuot ^ 2 :=
      exists_gauge_idealShell_subset Γ J.prop
    choose G hG_subset hG_scale using h_gauge
    let S : Finset {J : Ideal P.integers // J.cardQuot ≠ 0} :=
      {J ∈ h_finite.toFinset | J.val.cardQuot ≤ 2 ^ t}
    have hS_card : (#S : ℝ≥0∞) ≤ 2 * (2 ^ t) ^ m :=
      calc (#S : ℝ≥0∞) ≤ #h_finite.toFinset := Nat.cast_le.2 (card_filter_le _ _)
        _ ≤ 2 / ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m := h_card
        _ = 2 * (2 ^ t) ^ m := by rw [div_eq_mul_inv, ← ENNReal.inv_pow, inv_inv]
    have hS_cover : F.dyadicShell t ⊆ ⋃ Γ' ∈ S.image G, Γ'.positionsOfSize := by
      intro x hx
      obtain ⟨J, ⟨hJ, rfl⟩, hxJ⟩ := Set.mem_iUnion₂.1 hx
      have h_le : J.cardQuot ≤ 2 ^ Nat.clog 2 J.cardQuot := Nat.le_pow_clog one_lt_two _
      have h_mem : (⟨J, hJ⟩ : {J : Ideal P.integers // J.cardQuot ≠ 0}) ∈ h_finite.toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        gcongr
        exact_mod_cast h_le
      exact Set.mem_biUnion (mem_image_of_mem G (mem_filter.2 ⟨h_mem, h_le⟩))
        (hG_subset ⟨J, hJ⟩ hxJ)
    have hS_scale (Γ' : Gauge F) (hΓ' : Γ' ∈ S.image G) : Γ'.loss ≤ Γ.loss * (2 ^ t) ^ 2 := by
      obtain ⟨J, hJ, rfl⟩ := mem_image.1 hΓ'
      have h_le : (J.val.cardQuot : ℝ≥0∞) ≤ 2 ^ t := by exact_mod_cast (mem_filter.1 hJ).2
      grw [hG_scale J, h_le]
    have h_few : (#(S.image G) : ℝ≥0∞) ≤ 2 * (2 ^ t) ^ (9 * 𝔰.n) := by
      grw [card_image_le, hS_card, pow_le_pow_right₀ h_one_le hm.le]
    exact ⟨S.image G, h_few, hS_cover, hS_scale⟩
  case deep_vector =>
    -- The index of the ideal is at least half the height; one factor `Γ.loss ≥ 2` pays for this.
    obtain ⟨J, ⟨hJ, rfl⟩, hxJ⟩ := Set.mem_iUnion₂.1 hx
    have h_half : (2 : ℝ≥0∞) ^ Nat.clog 2 J.cardQuot ≤ 2 * J.cardQuot := by
      exact_mod_cast two_pow_clog_le_two_mul hJ
    have h_double : 2 * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ 2 * (σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) :=
      calc _ ≤ Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n) + 1) := by grw [Γ.two_le_loss, pow_succ']
        _ ≤ Γ.loss ^ (1200 * 𝔰.n ^ 2) := pow_le_pow_right₀ Γ.one_le_loss (by lia)
        _ ≤ 2 * (σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) := by grw [hσ, h_half, mul_left_comm]
    have h_large : Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot := by
      rwa [ENNReal.mul_le_mul_iff_right two_ne_zero ofNat_ne_top] at h_double
    exact hasDeepVector_of_mem_idealShell Z hj hΓ hp_head hq_head hg_size hxJ hσ_lt h_large

/-- The sum over the shells at the finite places. Let `F` be a large lattice datum with level unit
`g = F.levelUnit`, let `Γ = h.gauge α` be the gauge of scale `α`, let `p`, `q` be heads of length
`j ≤ 𝔰.ϱ` for `Γ`, let `g⁻¹` have size 1 if `j ≠ 0`, and let `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k`. Let `f` lie below
the majorant `F.formMajorant` of `p`, `q` and the Bessel vector of `Z` and, if `e < 1`, have a
square at most `(e ^ s)²` times `Γ.weightedSquareProduct` at every position, where
`s = F.volumeExponent`. Then `F.headDensity j p q` times the integral of `f` is at most
`min 1 e ^ r · Z.massRatio · Γ.loss ^ (10⁹ 𝔰.n⁴)`. -/
theorem lintegral_shells_le {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} (r : ℕ) {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
    (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) {α : Aˣ} {hα : (α : A) ∈ integers}
    {hα_star : star (α : A) = (α : A)} (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) {f : T.G → ℝ≥0∞} {e : ℝ≥0∞}
    (hf : ∀ {x : T.G}, f x ≤ F.formMajorant j p q Z.besselVector x)
    (he : e < 1 → ∀ x ∈ F.positions,
      f x ^ 2 ≤ (e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q Z.besselVector x) :
    F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) := by
  obtain ⟨-, hm, h_rank⟩ := h.zeta_le_and_le_card
  have h_exp : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent := by
    have h_card : 𝔰.k + 1 = Fintype.card ι + 2 * (m + 1) + 2 := F.card_eq
    simp only [volumeExponent, blockRank, Fintype.card_fin]
    lia
  -- Each position lies in the dyadic shell of the denominator ideal of `(x - 1) / g`.
  have h_cover : f.support ⊆ ⋃ t : ℕ, F.dyadicShell t := by
    intro x hx
    obtain ⟨c, J, -, hJ_finite, -, -, h_den⟩ := exists_denominator_ideal (F := F) x
    have h_pos : x ∈ F.positions :=
      mem_positions_of_formMajorant_ne_zero Z (ne_bot_of_le_ne_bot hx hf)
    have hxJ : x ∈ F.idealShell J := ⟨h_pos, h_den⟩
    exact Set.mem_iUnion.2 ⟨Nat.clog 2 J.cardQuot, Set.mem_iUnion₂.2 ⟨J, ⟨hJ_finite, rfl⟩, hxJ⟩⟩
  -- The mass of floor `j`, bounded in the gauge of scale `1`, where the loss is `2`.
  have h_mass : F.FloorMassLe j (2 ^ (99 * (𝔰.n * 13))) 1 := by
    simpa [SemilocalField.volume_O, mul_assoc] using
      h.gauge.floorMassLe_one ⟨j, by lia⟩
  have one_le_mass : (1 : ℝ≥0∞) ≤ 2 ^ (99 * (𝔰.n * 13)) := one_le_pow₀ one_le_two
  have h_gain (he_lt : e < 1) (x : T.G) (hx : x ∈ F.positions) : f x ^ 2 ≤
      (2 ^ (99 * (𝔰.n * 13)) * e ^ F.volumeExponent) ^ 2 *
        Γ.weightedSquareProduct j p q Z.besselVector x := by
    grw [he he_lt x hx, ← one_le_mass, one_mul]
  have h_unit : F.shellNormalization Z.besselVector ≤ Z.massRatio := by
    simpa [shellNormalization, data_normalised, mul_comm] using pairingNormSq_mul_le_massRatio Z
  calc F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure
      ≤ 2 ^ (99 * (𝔰.n * 13)) * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) *
          F.shellNormalization Z.besselVector :=
        Γ.lintegral_le_of_shells (isShell_dyadicShell Z hj hΓ hp_head hq_head hg_size) h_cover
          (isCut_besselVector Z) hj hp_head hq_head h_mass one_le_mass (fun _ ↦ hf) h_gain h_exp
    _ ≤ min 1 e ^ r * Z.massRatio * Γ.loss ^ (99 * (𝔰.n * 13) + 4 * 10 ^ 8 * 𝔰.n ^ 4) := by
        grw [h_unit, Γ.two_le_loss]
        exact le_of_eq (by ring)
    _ ≤ min 1 e ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) := by
        gcongr
        · exact Γ.one_le_loss
        · lia

/-- Let `Q` be at most the index of every proper ideal of finite index of the ring of integers `R`.
A unit `c` of `A` with `c ∈ R` and `c⁻¹ ∉ R` has modulus at most `Q⁻¹`: it generates a proper ideal
of index `(modulus c)⁻¹`. -/
theorem modulus_le_inv_of_le_cardQuot {A : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A]
    {Q : ℕ} (hQ_le : ∀ I : Ideal P.integers, I ≠ ⊤ → I.cardQuot ≠ 0 → Q ≤ I.cardQuot) (c : Aˣ)
    (hc : c.val ∈ P.integers) (hc_inv : c⁻¹.val ∉ P.integers) : P.modulus c ≤ (Q : ℝ≥0∞)⁻¹ := by
  obtain ⟨I, hI_ne, hI_eq, hI_card⟩ : ∃ I : Ideal P.integers, I.cardQuot ≠ 0 ∧
      integers.subtype '' I = {x : A | c⁻¹.val * x ∈ integers} ∧ I.cardQuot = (P.modulus c)⁻¹ :=
    exists_ideal_cardQuot_eq c hc
  have h_proper : I ≠ ⊤ := by
    rintro rfl
    -- `1` lies in the image of the whole ring, which is the set of `x` with `c⁻¹ * x` integral.
    have h_one : (1 : A) ∈ {x : A | c⁻¹.val * x ∈ integers} := hI_eq.le ⟨1, Submodule.mem_top, rfl⟩
    exact hc_inv (by simpa using h_one)
  rw [ENNReal.le_inv_iff_le_inv, ← hI_card]
  exact_mod_cast hQ_le I h_proper hI_ne

/-- Let `R = P.integers` be the ring of integers of `A`. A unit `c` of `A` with `c ∈ R` and
`c⁻¹ ∉ R` has modulus at most `1 / 2`. -/
theorem modulus_le_half {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] (c : Aˣ)
    (hc : c.val ∈ P.integers) (hc_inv : c⁻¹.val ∉ P.integers) : P.modulus c ≤ 2⁻¹ := by
  have h_two (I : Ideal P.integers) (h_proper : I ≠ ⊤) (h_finite : I.cardQuot ≠ 0) :
      2 ≤ I.cardQuot :=
    (Nat.two_le_iff _).2 ⟨h_finite, mt Submodule.cardQuot_eq_one_iff.1 h_proper⟩
  exact_mod_cast modulus_le_inv_of_le_cardQuot h_two c hc hc_inv

/-- Let `F` be a large lattice datum with level unit `g` and congruence subgroup
K(g) = `F.congruenceSubgroup`, let `Z` be an integral group that contains K(g), and let `e` bound
the modulus of every integral unit of `A` whose inverse is not integral. If the point `x` of the
group `T.G` is not in K(g), every point `y` that is active at `x` has an index `a` with
`e⁻¹ ≤ F.depth a y x`. -/
theorem hasDeepVector_of_notMem_congruenceSubgroup {F : PlaceData ι T (m + 1)} {x : T.G}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {e : ℝ≥0∞}
    (he : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ e)
    (hx : x ∉ F.congruenceSubgroup) :
    F.HasDeepVector 0 1 1 Z.besselVector x e⁻¹ := by
  -- Otherwise each set `F.stableProducts a y x` contains a unit of `R`, and `(x - 1) / g` is
  -- integral.
  refine hasDeepVector_inv_iff.2 fun y ⟨hy, h_near_p, h_near_q⟩ ↦ ?_
  by_contra! h_big : ∀ a : Fin 𝔰.ϱ, 0 ≤ a.val → e < volume (F.stableProducts a y x)
  let Γ : Gauge F := h.gauge 1 (one_mem integers) (star_one A)
  have h_head : Γ.IsHead 0 1 := by simp [IsHead, Γ]
  have h_unit (a : Fin 𝔰.ϱ) (ha : 0 ≤ a.val) :
      ∃ c : Aˣ, ↑c ∈ F.stableProducts a y x ∧ ↑c⁻¹ ∈ Γ.ofSize 1 := by
    obtain ⟨c, hc, hc_mem, hc_vol⟩ : ∃ c : Aˣ, c.val ∈ integers ∧ c.val ∈ F.stableProducts a y x ∧
        volume (F.stableProducts a y x) ≤ P.modulus c :=
      exists_unit_mem_stableProducts Z a x hy
    have hc_inv : c⁻¹.val ∈ integers := by
      by_contra h_not
      exact (h_big a ha).not_ge (hc_vol.trans (he c hc h_not))
    exact ⟨c, hc_mem, by simpa [Γ] using hc_inv⟩
  have h_size : Γ.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ.hasMatrixSize_sub_one_of_stableProducts Γ bot_le h_head h_head (hM := by simp) (hS := by simp)
      (exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero Z hy) h_near_p h_near_q h_unit
  -- In the gauge of scale `1` every size means integral.
  have h_int : IsIntMatrix integers (F.levelUnit⁻¹.val • (x.val.val - 1)) := fun i k ↦ by
    have h_entry : (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ Γ.ofSize (99 * 𝔰.n) := h_size i k
    simpa [Γ] using h_entry
  obtain ⟨h_gram : IsUnimodular integers T.splitGram, -, hg : F.levelUnit.val ∈ integers, -⟩ :=
    h.integral_data
  exact hx (h_gram.mem_unitaryLevel hg h_int)

/-- Let `F` be a large lattice datum with congruence group K(g) = `F.congruenceSubgroup`, and let
`Z` be a group with K(g) ≤ `Z` ≤ K. Let `e` bound `P.modulus c` for every unit `c` of `A` in
`integers` whose inverse is not in `integers`, and let `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k`. Then the majorant
`F.formMajorant 0 1 1 Z.besselVector` has integral at most
`min 1 e ^ r · Z.massRatio · 2 ^ (10⁹ 𝔰.n⁴)` outside K(g). -/
theorem setLIntegral_compl_congruenceSubgroup_le_pow {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {e : ℝ≥0∞}
    (he : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ e) {r : ℕ}
    (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    ∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
        F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * 2 ^ (10 ^ 9 * 𝔰.n ^ 4) := by
  -- Sum over the shells in the gauge of scale `1`, where `Γ.loss = 2`. Outside K(g) there is a
  -- vector of depth at least `e⁻¹`, which gives the gain `e ^ F.volumeExponent`.
  let Γ : Gauge F := h.gauge 1 (one_mem integers) (star_one A)
  let f : T.G → ℝ≥0∞ :=
    (F.congruenceSubgroup : Set T.G)ᶜ.indicator (F.formMajorant 0 1 1 Z.besselVector)
  have h_head : Γ.IsHead 0 1 := by simp [IsHead, Γ]
  have h_gain (_ : e < 1) (x : T.G) (hx : x ∈ F.positions) :
      f x ^ 2 ≤ (e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct 0 1 1 Z.besselVector x := by
    by_cases hx_level : x ∈ F.congruenceSubgroup
    · simp [f, hx_level]
    · simpa [f, hx_level] using Γ.formMajorant_zero_sq_le_of_hasDeepVector (isCut_besselVector Z)
        hx (hasDeepVector_of_notMem_congruenceSubgroup Z he hx_level)
  have h_major {x : T.G} : f x ≤ F.formMajorant 0 1 1 Z.besselVector x :=
    Set.indicator_le_self _ _ x
  have h_shell : ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * 2 ^ (10 ^ 9 * 𝔰.n ^ 4) := by
    simpa [headDensity, Γ] using lintegral_shells_le Z r bot_le hr (Γ := Γ) rfl
      h_head h_head (fun h_ne ↦ absurd rfl h_ne) h_major h_gain
  have h_meas : MeasurableSet (F.congruenceSubgroup : Set T.G) := measurableSet_unitaryLevel
  rwa [lintegral_indicator h_meas.compl] at h_shell

/-- **Outside the congruence subgroup.** Let `F` be a large lattice datum with congruence group
K(g) = `F.congruenceSubgroup`, and let `Z` be a group with K(g) ≤ Z ≤ K, where K is the integral
unitary group. Let `Q ≥ 2` be such that every unit `c` of `A` with `c ∈ R` and `c⁻¹ ∉ R` has modulus
at most `Q⁻¹`. If `t + 2 · 10⁹ n⁴ ≤ k`, where n = `𝔰.n` and k = `𝔰.k`, then the integral of
`F.formMajorant 0 1 1 Z.besselVector` over the complement of K(g), against `F.groupMeasure`, is at
most `Q⁻¹ ^ t * Z.massRatio`. -/
theorem setLIntegral_compl_congruenceSubgroup_le {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {Q : ℝ≥0∞} {t : ℕ} (hQ_two : 2 ≤ Q)
    (hQ : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ Q⁻¹)
    (ht : t + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    ∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
        F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤
      Q⁻¹ ^ t * Z.massRatio := by
  let N : ℕ := 10 ^ 9 * 𝔰.n ^ 4
  have h_shell : ∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
      F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤
        min 1 Q⁻¹ ^ (t + N) * Z.massRatio * 2 ^ N :=
    setLIntegral_compl_congruenceSubgroup_le_pow Z hQ (by lia)
  -- The spare powers of `Q⁻¹ ≤ 2⁻¹` absorb `2 ^ N`.
  have h_two : Q⁻¹ * 2 ≤ 1 := by grw [hQ_two, ENNReal.inv_mul_le_one]
  calc _ ≤ Q⁻¹ ^ (t + N) * Z.massRatio * 2 ^ N := by grw [h_shell, min_le_right]
    _ = Q⁻¹ ^ t * Z.massRatio * (Q⁻¹ * 2) ^ N := by
      rw [pow_add, mul_pow, mul_right_comm (Q⁻¹ ^ t), mul_assoc]
    _ ≤ Q⁻¹ ^ t * Z.massRatio := by grw [h_two, one_pow, mul_one]

/-- Let `F` be a large lattice datum with congruence group K(g) = `F.congruenceSubgroup`, where
`g = F.levelUnit`, and let `Z` be a group with K(g) ≤ `Z` ≤ K. Let `vol` be the Haar measure
`F.groupMeasure`. Let `Q ≥ 2` be such that `Q⁻¹` bounds `P.modulus c` for every unit `c` of `A` in
`integers` whose inverse is not in `integers`, and let `t + 2 · 10⁹ 𝔰.n⁴ ≤ 𝔰.k`. Then
`F.massIntegral Z = ∫_G |∫_Z extendedBesselChar g (y x y⁻¹) dy|² dx` is at most `vol(Z) vol(K(g))`
times the sum of `vol(Z)`, which comes from K(g), and the error `Q⁻¹ ^ t`, which comes from its
complement. The function `extendedBesselChar g` is `New.Floors.IntegralPlace.extendedBesselChar
F.levelUnit`. -/
theorem massIntegral_le_main_add_error {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {Q : ℝ≥0∞} {t : ℕ} (hQ_two : 2 ≤ Q)
    (hQ : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ Q⁻¹)
    (ht : t + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    F.massIntegral Z ≤
      F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure Z + Q⁻¹ ^ t) := by
  have h_ker : F.IsPairingKernel 0 (frameCorrelation Z.besselVector 1) 1 :=
    h.gauge.isPairingKernel_frameCorrelation_one (isCut_besselVector Z) 0
  have h_meas : MeasurableSet (F.congruenceSubgroup : Set T.G) := measurableSet_unitaryLevel
  have h_integrand (x : T.G) :
      ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2 ≤
        F.formMajorant 0 1 1 Z.besselVector x * F.unipotentMass ^ 2 := by
    rw [formMajorant_zero_eq]
    grw [(enorm_integral_extendedBesselChar_eq_enorm_mul Z).le, h_ker.enorm_partialCorrelation_le,
      mul_pow]
  have h_cancel : Z.massRatio * F.unipotentMass ^ 2 =
      F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup := by
    rw [IntermediateGroup.massRatio, ENNReal.div_mul_cancel (by simp) (by simp)]
  calc F.massIntegral Z
      ≤ F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup +
          (∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
            F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure) * F.unipotentMass ^ 2 := by
        grw [massIntegral, ← lintegral_add_compl _ h_meas,
          setLIntegral_congruenceSubgroup_integral_sq,
          setLIntegral_mono' h_meas.compl fun x _ ↦ h_integrand x]
        rw [lintegral_mul_const' _ _ (by simp)]
    _ ≤ F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup +
          Q⁻¹ ^ t * (Z.massRatio * F.unipotentMass ^ 2) := by
        grw [setLIntegral_compl_congruenceSubgroup_le Z hQ_two hQ ht, mul_assoc]
    _ = F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure Z + Q⁻¹ ^ t) := by
        rw [h_cancel]
        ring

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.FillingLevel
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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


/-!
# The place and level of a set of primes, orbit sums and the set of entries

This file sets up the local theory at a finite set `T` of finite places, stable under conjugation.
It defines the projection `New.Filling.toPlaces` of the finite adelic unitary group to `T` and the
condition `New.Filling.IsIntegralOff` of being integral off `T`. It also defines the orbit sums
`New.Filling.cosetAmplitude`, the finite set `New.Filling.entrySet` of entries and the condition
`New.Filling.IsFillingData`. It shows that the product `New.LocProd T` of the completions at `T` is
a finite place that carries such a datum.

## Main definitions and results

* `New.Filling.exists_isIntegralOff_toPlaces_eq`: every point of the unitary group at `T` is the
  projection of a finite adelic point that is integral off `T`.
* `New.Filling.exists_isFillingData`: `New.LocProd T` is a finite place (`New.Floors.IntegralPlace`)
  with a place datum satisfying `New.Filling.IsFillingData`.

Notions from other files:
* `New.Filling.latticeStabilizer`, `New.Filling.principalLevel`: The group `K` of integral points of
  the finite adelic unitary group, and the kernel `K(M)` of its reduction modulo `M`;
  `New.Floors.PlaceData.congruenceSubgroup` is the group `K(M)` at `T`.
* `New.Filling.amplitude`: The integral of β_c(y) β_c'(γ⁻¹y) W(y) ⊗ W(γ⁻¹y)^* over the infinite
  points y, with β_c the cutoff `New.Filling.classCutoff` and W the full or the cut Bessel function
  at infinity, according to the argument `side`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Function _root_.Function _root_.ComplexOrder _root_.GRHReadable.New.SemilocalField _root_.Measure _root_.MeasureTheory.Measure _root_.Filter _root_.Complex _root_.Function.Complex _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-! ### Orbit sums, the set of entries and the projection to `T` -/

variable [WeilData E] {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

section

omit [WeilData E]

/-- Let `u` be a finite idele with `u⁻¹` integral off `T`. A finite adelic point `x` is integral and
congruent to `1` modulo `u` if and only if it is integral off `T` and its projection to `T` is
integral and congruent to `1` modulo the projection of `u`. -/
theorem mem_unitaryLevel_iff {u : (𝔸f E)ˣ} (hu : u⁻¹.val ∈ integralOff T) :
    x ∈ unitaryLevel (Ô E) u (S.latticeMiddle (𝔸f E)).splitGram ↔
      S.IsIntegralOff T x ∧
      S.toPlaces T x ∈
        unitaryLevel O (u.map (evalPlaces T)) (S.latticeMiddle (LocProd T)).splitGram := by
  have h_entry (i j : 𝔰.BesselIndex) :
      (S.toPlaces T x).val.val i j = evalPlaces T (x.val.val i j) := rfl
  have h_inv_entry (i j : 𝔰.BesselIndex) :
      (S.toPlaces T x).val⁻¹.val i j = evalPlaces T (x.val⁻¹.val i j) := rfl
  -- By `mem_Ô_iff` each condition splits into one at `T` and one off `T`.
  have h_split : x ∈ unitaryLevel (Ô E) u (S.latticeMiddle (𝔸f E)).splitGram ↔
      (S.IsIntegralOff T x ∧ IsIntMatrix (integralOff T) (u⁻¹.val • (x.val.val - 1))) ∧
      S.toPlaces T x ∈
        unitaryLevel O (u.map (evalPlaces T)) (S.latticeMiddle (LocProd T)).splitGram := by
    simp [unitaryLevel, mem_intGL, IsIntMatrix, mem_Ô_iff T, Units.smul_def, forall_and,
      Matrix.one_apply, Subgroup.copy, h_entry, h_inv_entry, -Sum.forall, -coe_units_inv]
    -- The two sides are now the same conditions on entries, in another order.
    tauto
  -- Off `T` the congruence modulo `u` follows from integrality, as `u⁻¹` is integral there.
  have h_cong (hx : S.IsIntegralOff T x) :
      IsIntMatrix (integralOff T) (u⁻¹.val • (x.val.val - 1)) :=
    (hx.isIntMatrix.sub .one).smul hu
  rw [h_split, and_iff_left_of_imp h_cong]

/-- A finite adelic point `x` lies in the group `K` of integral points if and only if it is integral
off `T` and its projection to `T` is integral. -/
lemma mem_latticeStabilizer_iff :
    x ∈ S.latticeStabilizer ↔
      S.IsIntegralOff T x ∧
      S.toPlaces T x ∈ unitaryLevel O 1 (S.latticeMiddle (LocProd T)).splitGram := by
  simp [latticeStabilizer, ← unitaryLevel_one, mem_unitaryLevel_iff (T := T)]

end

/-! ### The product of the completions at `T` as a finite place -/

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.FixedLines
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Groups that fix given vectors at chosen places have a small mass integral

Let `S` be an admissible filling with base `b = S.b`, and `T` a finite set of finite places of `E`
stable under conjugation. The product `LocProd T` of the completions at `T` is read as one ring,
with integers `R` (`New.Floors.IntegralPlace`), and `F` is a filling datum on it, of modulus
`g = F.levelUnit`. An `F.IntermediateGroup` is a group `Z` with `K(g) ≤ Z ≤ K`, for the integral
unitary group `K` and its congruence subgroup `K(g)` (both `New.unitaryLevel`). `F.groupMeasure` is
a Haar measure on the unitary group, and `F.massIntegral Z` is the mass integral, the number ∫ |∫_Z
χ_g(y x y⁻¹) dy|² dx, where χ_g is `New.Floors.IntegralPlace.extendedBesselChar g`.

* `New.Filling.volume_integers_diff_intUnits_le`: at the chosen places and their conjugates
  (`New.Filling.chosenPlacesAndConj`), few integers are not units.
* `New.Filling.IsFillingData.exists_intermediateGroup_one_place`: for one place `w`, some group `Z`
  contains the elements that fix the given vectors, and `F.massIntegral Z / F.groupMeasure Z` is
  smaller than `F.massIntegral K / F.groupMeasure K` by at least the factor `b ^ (6 * 𝔰.k)` (for no
  place, the factor is `1`). Here `𝔰.k` is the rank of the block `X₀` of the shape `𝔰`. The proof
  takes the stabiliser of the vector at `w`, which has large index in `K`.
* `New.Filling.IsFillingData.exists_intermediateGroup_places`: for several places, take the product;
  the factors multiply. The places of `T` are cut into the fibres `New.Filling.placeFiber` of a map
  `blk`; `New.Filling.evalFiber` and `New.Filling.toFibers` restrict elements of `LocProd T` and
  unitary matrices to the fibres.

Notions from other files:
* `New.Filling`: `S.levelPrime 0` and `S.levelPrime 1` are the level primes `p₀` and `p₁`,
  `S.chosenPlaces i` is the finite set of chosen places of norm `pᵢ`, and `S.ideleM` is the level
  `M = p₀ p₁` as a finite idele.
* `New.Filling.IsFillingData`: `F` is a large lattice datum on `LocProd T` whose modulus is the
  component of `M` at `T` and whose character is `S.charOnPlaces T`.
* `New.Filling.latticeStabilizer`: the integral elements of the finite adelic unitary group;
  `S.reduction` reduces them modulo the chosen places, `S.toPlaces T` takes components at `T`.
* `New.Filling.vectorFixer`: for a chosen place `w` and `d = (ε, v)`, the elements of `S.ResidueGL`
  (the product of the general linear groups over the residue fields) that fix the vector of the span
  of the frame with coordinates `v ≠ 0`, modulo `w` if `ε` is false and modulo its conjugate if `ε`
  is true; `S.fixer Sg d` is the intersection of these groups over `w ∈ Sg`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Pi _root_.Finset.Pi _root_.MeasureTheory.Pi _root_.GRHReadable.New.Floors.IntegralPlace

section OnePlace

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

/-! ### Few integers are not units -/

theorem mem_chosenPlacesAndConj {S : Filling E 𝔰} {w : FinPlace E} :
    w ∈ S.chosenPlacesAndConj ↔
      ∃ (i : Fin 2) (s : FinPlace E), s ∈ S.chosenPlaces i ∧ (w = s ∨ w = star s) := by
  simp [chosenPlacesAndConj]

/-- Let `S` be a filling over `E` (the data of the filling theorem), whose chosen places
`S.chosenPlaces` lie above its two level primes. Suppose every place of `T` is a chosen place of `S`
or the conjugate of one. Then for each `w ∈ T` the residue field order `w.q` is at least
`S.b ^ 10`. -/
theorem b_pow_ten_le_q {S : Filling E 𝔰} {T : Finset (FinPlace E)}
    (hT : T ⊆ S.chosenPlacesAndConj) {w : FinPlace E} (hw : w ∈ T) :
    S.b ^ 10 ≤ w.q := by
  obtain ⟨i, s, hs, hws⟩ : ∃ (i : Fin 2) (s : FinPlace E),
      s ∈ S.chosenPlaces i ∧ (w = s ∨ w = star s) :=
    mem_chosenPlacesAndConj.1 (hT hw)
  have h_conj : w.q = s.q := by
    obtain rfl | rfl := hws
    · rfl
    · exact q_star s
  rw [h_conj, S.chosenPlaces_q i s hs]
  exact S.le_levelPrime i

/-- If every place of `T` is a chosen place of the filling `S` or the conjugate of one, then `T` has
at most `S.b` elements. -/
theorem card_le_b_of_subset_chosenPlacesAndConj {S : Filling E 𝔰} {T : Finset (FinPlace E)}
    (hT : T ⊆ S.chosenPlacesAndConj) :
    (#T : ℝ) ≤ S.b := by
  classical
  have h_chosen : card (Σ i : Fin 2, S.chosenPlaces i) = 2 * numInfPlaces E := by
    simp [S.card_chosenPlaces]
  have h_pairs : #T ≤ 2 * numInfPlaces E * 2 := by
    grw [hT, chosenPlacesAndConj, card_biUnion_le_card_mul _ _ 2 fun _ _ ↦ card_le_two, card_univ,
      h_chosen]
  have h_real : (#T : ℝ) ≤ 2 * numInfPlaces E * 2 := mod_cast h_pairs
  linarith [S.numInfPlaces_le_div, S.one_le_b]

/-- Let `S` be an admissible filling with base `b = S.b`, let every place of `T` be a chosen place
of `S` or the conjugate of one, and let `P.integers` be the ring of integers of the product
`LocProd T` of the completions at `T`, with units `P.intUnits`. Then (a) `2 ≤ b ^ 9`, and (b) the
integers that are not units have volume at most `(b ^ 9)⁻¹`. -/
theorem volume_integers_diff_intUnits_le [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible]
    {T : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
    (hT : T ⊆ S.chosenPlacesAndConj) :
    2 ≤ ENNReal.ofReal (S.b ^ 9) ∧
    volume (P.integers \ P.intUnits : Set (LocProd T)) ≤ (ENNReal.ofReal (S.b ^ 9))⁻¹ := by
  -- Almost every element of `LocProd T` is a unit (`P.ae_isUnit`), and an integer that is a unit of
  -- `LocProd T` but not of `P.integers` is divisible by the uniformiser `c w` at some `w`. Each
  -- such set of multiples has volume `1 / q ≤ b⁻¹⁰`, and `T` has at most `4 * numInfPlaces E ≤ b`
  -- places.
  classical
  let c (w : T) : (LocProd T)ˣ :=
    MulEquiv.piUnits.symm (mulSingle w (uniformizer (w : FinPlace E)))
  have hb : 1000 ≤ S.b := S.thousand_le_b
  constructor
  · grw [← hb]
    bound
  have h_sub : (P.integers \ P.intUnits : Set (LocProd T)) ≤ᵐ[volume]
      ⋃ w : T, {x : LocProd T | (c w)⁻¹.val * x ∈ integers} := by
    filter_upwards [P.ae_isUnit]
    rintro _ ⟨y, rfl⟩ ⟨hy_int, hy_nonunit⟩
    -- Some component of `y` lies in the maximal ideal, or `y⁻¹` would be integral.
    obtain ⟨j, hj⟩ : ∃ j : T, v (y.val j) < 1 := by
      by_contra! h_one_le
      refine hy_nonunit ⟨hy_int, y, mem_O_locProd.2 fun j ↦ ?_, rfl⟩
      have h_inv : y⁻¹.val j = (y.val j)⁻¹ := by simp
      rw [h_inv, map_inv₀]
      exact inv_le_one_of_one_le₀ (h_one_le j)
    refine Set.mem_iUnion.2 ⟨j, mem_O_locProd.2 fun i ↦ ?_⟩
    obtain rfl | hij : i = j ∨ i ≠ j := eq_or_ne i j
    · have h_comp : ((c i)⁻¹.val * y.val) i = (uniformizer (i : FinPlace E)).val⁻¹ * y.val i := by
        simp [c]
      rw [h_comp]
      exact v_uniformizer_inv_mul_le_one_iff.2 hj
    · have h_comp : ((c j)⁻¹.val * y.val) i = y.val i := by simp [c, hij]
      rw [h_comp]
      exact mem_O_locProd.1 hy_int i
  have h_vol (w : T) :
      volume {x : LocProd T | (c w)⁻¹.val * x ∈ integers} ≤ ENNReal.ofReal (S.b ^ 10)⁻¹ := by
    have h_q : S.b ^ 10 ≤ (w : FinPlace E).q := b_pow_ten_le_q hT w.prop
    have h_eq : volume {x : LocProd T | (c w)⁻¹.val * x ∈ integers} =
        ENNReal.ofReal ((w : FinPlace E).q : ℝ)⁻¹ := by
      rw [volume_setOf_mul_mem, modulus_eq_inv_genIndex, genIndex_eq_inv_prod_norm,
        Fintype.prod_eq_single w]
      · simp [c, norm_locField_eq_q_zpow]
      · intro i hi
        simp [c, hi]
    rw [h_eq]
    gcongr
  have h_card : (#T : ℝ) ≤ S.b := card_le_b_of_subset_chosenPlacesAndConj hT
  calc volume (P.integers \ P.intUnits : Set (LocProd T))
    _ ≤ ∑ w : T, volume {x : LocProd T | (c w)⁻¹.val * x ∈ integers} :=
      (measure_mono_ae h_sub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : T, ENNReal.ofReal (S.b ^ 10)⁻¹ := sum_le_sum fun w _ ↦ h_vol w
    _ = ENNReal.ofReal (#T * (S.b ^ 10)⁻¹) := by
      rw [sum_const, card_univ, card_coe, ← ofReal_nsmul, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (S.b * (S.b ^ 10)⁻¹) := by gcongr
    _ = (ENNReal.ofReal (S.b ^ 9))⁻¹ := by
      rw [← ofReal_inv_of_pos (by positivity)]
      congr 1
      field_simp

/-! ### One place -/

end OnePlace

/-! ### Restriction to the fibres of a map on places -/

/-! ### Several places -/

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.TopCorrelation
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Scaled orbital integrals of the finite Bessel vector on the floor group

A finite set of finite places is read as one ring (`IntegralPlace`); the docstrings call it a finite
place. This file defines the scaled orbital integrals `PlaceData.scaledOrbitalIntegral`. These are
normalized orbital integrals of the finite Bessel vector at the elements `w_p l⁻¹` with head `p` and
link `l⁻¹`. It also defines the integrand `PlaceData.unfoldedPairing` of their pairing. At a large
lattice datum it shows three things. The scaled orbital integrals are locally constant in the head
and on the floor group G^(ϱ). They vanish off a compact set. Their pairings are integrable over
`besselH`. It also writes the form `F.floorForm 𝔰.ϱ`, with a weight on the last diagonal entry of
`T.frameGram`, as an integral of these pairings. General lemmas give compactly supported step
extensions of locally constant functions and the nonnegativity of sums of integrals against a
matrix.

## Main definitions and results

* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_isCompact_scaledOrbitalIntegral_support`: Let
  `F` be a large lattice datum. The scaled orbital integral `scaledOrbitalIntegral Z p l`, a density
  times `∫ W y ⊗ (W (l w_p⁻¹ y))^*` over the unitary group, with `W` the finite Bessel vector of `Z`
  and `w_p` the Weyl element of the head `p`, vanishes for the `l` in the floor group G^(ϱ) outside
  some compact set.
* `New.Floors.IntegralPlace.IsLargeLatticeData.inner_scaledOrbitalIntegral`: At a large lattice
  datum `F` and for `l` in the floor group G^(ϱ), the pairing of the scaled orbital integrals with
  heads `p`, `q` at `l` is the density `F.headDensity 𝔰.ϱ p q` of the two heads times the integral
  of the integrand `unfoldedPairing Z p q l` over two copies of the group.

Notions from other files:
* `T.floorGroup l`, written G^(l), fixes the basis vectors of the floors below `l` in the unitary
  group `T.G`; `besselH` is `T.floorGroup 𝔰.n` with `𝔰.n = 𝔰.ϱ + 1`, which also fixes the last frame
  vector `z`, in position `𝔰.top`; `orbitPoint 𝔰.top l` is `l⁻¹ z`.
* Place data `F` gives measures on these groups (`F.measureH` on `besselH`) and a congruence
  subgroup `F.congruenceSubgroup`; `P.IsLargeLatticeData F` says that it is large lattice data at a
  finite place `P`.
* `Z` is a group between `F.congruenceSubgroup` and the integral unitary group, and `Z.besselVector`
  is the vector of the finite Bessel functions of the cosets of `F.congruenceSubgroup` in `Z`.
* `weylElem 𝔰.ϱ p` is the Weyl element of a sequence `p` of units. An element `w_p l⁻¹` with `l` in
  the floor group has head `p` and link `l⁻¹`. The sequence is a head for a gauge `Γ` (a family of
  compact bounds on entries) if its inverse partial products are bounded by the gauge.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.ENNReal _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.ComplexOrder _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.PlaceData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

section Correlation


variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} {T : 𝔰.Form A}
  [P : IntegralPlace A] [IsHermitianUnit T.splitGram] [Fintype ι] [DecidableEq ι]
  {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)

/-- The finite Bessel vector of `Z` is a continuous function on the unitary group `T.G`. -/
@[fun_prop] lemma PlaceData.continuous_besselVector : Continuous Z.besselVector := by
  fun_prop [IntermediateGroup.besselVector]

/-- The integrand `unfoldedPairing Z p q l y` is continuous in the inverse link `l` and the pair
`y` of group variables together. -/
@[fun_prop] lemma PlaceData.continuous_unfoldedPairing :
    Continuous fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q z.1 z.2 := by
  fun_prop [unfoldedPairing]

end Correlation

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.GlobalToLocal
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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


/-!
# Class sums as orbit sums, and unfolding at a set of primes

This file links the global sums of the filling argument to the local theory at a finite set `T` of
finite places, stable under conjugation. A finite adelic point is studied through its projection
`New.Filling.toPlaces` to `T` and the condition `New.Filling.IsIntegralOff` of being integral off
`T`. This file writes a class sum as a finite sum of orbit sums over the terms in the big cell. It
compares levels, moduli and characters with those at `T`, and it counts images modulo `M` by
measures. It unfolds each orbit sum to a Kloosterman sum at `T` times an orbital integral at
infinity.

With `h_c` the representative `New.Filling.classRep c` of the class `c`,
`New.Filling.translateByClassReps c c' γ` is `h_c⁻¹ γ h_c'`, `New.Filling.termsOver c s c'` the set
of rational `γ` for which it is integral of reduction `s` modulo `M`, and
`New.Floors.FloorGroups.weylElem ϱ p` the Weyl element `w_p`. `New.Filling.boundedNonzeroIntegers`
is the finite set of bounded nonzero integers that contains the nonzero leading minors of
contributing terms. `New.Filling.entrySet` is the set 𝒯 of quotients of two of its elements. The
number `New.Filling.termDisc γ` is formed from the last two leading minors of the frame products of
`γ`.

## Main definitions and results

* `New.Filling.exists_amplitudeSum_eq_sum_cosetAmplitude`: a class sum for the cut function is a
  finite sum over the heads with entries in the finite set `New.Filling.entrySet`. Let these entries
  be units off `T` and let all terms over `(c, s, c')` lie in the big cell. If the terms with
  `termDisc γ ≠ 0` and one link have a nonzero sum, those that contribute lie in the double cosets
  of the `w_p σ` for one `σ`. These cosets carry the orbit sums `New.Filling.cosetAmplitude`, over
  the `u γ u'⁻¹` with `u`, `u'` in the unipotent group `New.Shape.Form.besselU`.
* `New.Filling.IsFillingData.card_reducedImage_mul_measure_congruenceSubgroup_eq`: let `B` be a
  subgroup of the finite adelic group and `μ` an s-finite measure at `T`, carried by the projections
  of elements of `B` integral off `T` and right invariant under the projections of `B`. Then the
  order of the image of `B ∩ K` modulo `M` times `μ K(M)` is the `μ`-measure of the integral points.
* `New.Filling.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul`: for `γ = w_p σ` with
  `σ ∈ floorGroup ϱ`, and with `h_c⁻¹ γ h_c'` and the inverses of the entries of `p` integral off
  `T`, the orbit sum is a Kloosterman sum at `T` times an orbital integral at infinity. Each double
  coset unfolds to one integral, the double cosets correspond to the pairs in the Kloosterman sum,
  and the values of the extended Bessel character are its terms.
* `New.Filling.IsFillingData.scaledOrbitalIntegral_smul_eq_cosetAmplitude`: so the orbit sum times
  `headDensity` and the mass of `K(M)` is an entry of the integral at `T` times the integral at
  infinity.

Notions from other files:
* `New.Filling.latticeStabilizer`, `New.Filling.principalLevel`: The group `K` of integral points of
  the finite adelic unitary group, and the kernel `K(M)` of its reduction modulo `M`;
  `New.Floors.PlaceData.congruenceSubgroup` is the group `K(M)` at `T`.
* `New.Filling.amplitude`: The integral of β_c(y) β_c'(γ⁻¹y) W(y) ⊗ W(γ⁻¹y)^* over the infinite
  points y, with β_c the cutoff `New.Filling.classCutoff` and W the full or the cut Bessel function
  at infinity, according to the argument `side`.
* `New.Floors.IntegralPlace.extendedBesselChar`: The finite Bessel function, a character of u on u
  K(M) for u in 𝖴 = `New.Shape.Form.besselU`, and 0 off 𝖴 K(M).
* `New.Filling.IsFillingData` (in `New.Spanning.MainTerm.FillingLevel`): the place data at `T` is
  large lattice data for the chosen place structure, with modulus the component of `M` at `T`.
* `New.Filling.cosetAmplitude` (in `New.Spanning.MainTerm.FillingLevel`): the sum of the amplitudes
  of the `u γ u'⁻¹` over the pairs of rational points of 𝖴 for which it is a term over `(c, s, c')`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Function _root_.Function _root_.ComplexOrder _root_.GRHReadable.New.SemilocalField _root_.Measure _root_.MeasureTheory.Measure _root_.Filter _root_.Complex _root_.Function.Complex _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

/-! ### Terms in the big cell and class sums -/

/-! ### Global against local: levels, moduli and characters -/

variable [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). A finite adelic point `x` lies in the principal level `K(M)` exactly when it is integral
off `T` and its projection to `T` lies in the group `K(M) = F.congruenceSubgroup`. -/
theorem IsFillingData.mem_principalLevel_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] :
    x ∈ S.principalLevel ↔ S.IsIntegralOff T x ∧ S.toPlaces T x ∈ F.congruenceSubgroup := by
  rw [principalLevel_eq_unitaryLevel, mem_unitaryLevel_iff hM_inv.out, ← hF.levelUnit_eq]

/-- Let `F` be a filling datum at `T` (`hF`): a large lattice datum on the completions at `T` whose
modulus `F.levelUnit` is the component of `M = p₀p₁ = S.ideleM`. Let `M⁻¹` be integral off `T`
(`hM_inv`). Two elements `k`, `l` of the group `K` of integral points have the same reduction modulo
`M` exactly when their projections to `T` are in the same left coset of
`K(M) = F.congruenceSubgroup`. -/
theorem IsFillingData.reduction_eq_iff [hF : S.IsFillingData T F]
    [hM_inv : Fact (S.ideleM⁻¹.val ∈ integralOff T)] (k l : S.latticeStabilizer) :
    S.reduction k = S.reduction l ↔ (S.toPlaces T k)⁻¹ * S.toPlaces T l ∈ F.congruenceSubgroup := by
  obtain ⟨l, rfl⟩ : ∃ a : S.latticeStabilizer, k * a = l := mul_left_surjective k l
  simpa [principalLevel, mem_latticeStabilizer_iff.mp l.prop] using hF.mem_principalLevel_iff
    (x := l)

/-! ### Counting images modulo `M` by measures -/

/-! ### Double cosets and the Kloosterman sum -/

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Moments
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The second moments of the operators `P* s P`, and good forms

Let `S` be admissible filling data, with size parameter `b = S.b`. The finite group
`Ḡ = S.ResidueGL` has one factor for each of the two level primes `p_i = S.levelPrime i`, and
`R̄₀ = S.reducedImage besselS` is the image of the Bessel subgroup in it. The source is the space of
dimension `D_X = S.sourceDim` with coordinates indexed by the classes and the coordinates of the
Bessel function. For a map `P` from the source to a representation `ρ` of `Ḡ` put `P_s = P* ρ(s) P`;
all norms of operators are Hilbert–Schmidt norms. The file proves the two moment bounds for the
`P_s`, and deduces that `e₀ P` is almost an isometry for the projection `e₀` onto the target forms.
We write `𝒟_id = S.identitySecondMoment` and `𝒟_main = S.mainSecondMoment`.

## Main definitions and results

* `New.Filling.HasAmplitudeBlocks`: the blocks of `P_s` are the conjugates of the amplitude sums,
  divided by the covolume.
* `New.Filling.besselTranslate`: the unitary representation `r_ψ` of `R̄₀` on the source, extended
  by `0`.
* `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le`: over `R̄₀`
  times one factor of `Ḡ`, `∑ ‖P_s - r_ψ(s)‖² ≤ b⁻¹² 𝒟_id`.
* `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le`: `‖P* P - 1‖² ≤ b⁻¹² D_X`.
* `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`: `∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main`
  over `Ḡ`.
* `New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`: `e₀ P` is almost an isometry in
  mean square, with the error `5 b⁻⁴`.

Notions from other files:
* `New.Filling.reduction`: the homomorphism from the stabilizer `K = S.latticeStabilizer` of the
  lattice to `Ḡ` that reduces matrix entries modulo the chosen places above `p₀` and `p₁`.
* `New.Filling.termsOver`: the terms over a block `(c, s, c')`, the rational `γ` such that
  `h_c⁻¹ γ h_c'` lies in `K` and has reduction `s`.
* `New.Filling.amplitudeSum`: the sum of the amplitudes of the terms of a set over a block.
* `New.Filling.identitySecondMoment`, `New.Filling.mainSecondMoment`: the numbers `#R̄₀ · D_X` and
  `D_X² / (deg · mass)`, with `deg = S.besselDegree` and the mass `New.mass` of the genus of the
  standard lattice of rank `r`.

## Relation to the literature

For the normalised Poincaré map `P`, the mean over level translates `s` of `‖P* s P‖²` is at most
nearly `D_X² / D₀`, with `D₀` the expected dimension of the target, and bad types carry little of
`P`. In rank one, Poisson summation on a product of two Kloosterman sides with a sharp diagonal term
is known in the literature. Related work: Herman, Beyond endoscopy for the Rankin–Selberg
L-function, 2011; Iwaniec–Li, The orthogonality of Hecke eigenvalues, 2007;
Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023.

See `New.Spanning.SecondMoment.SpanningTheorem` and `New.Spanning.RemainingTerms.Sum` for related
work.
-/

namespace New.Filling

/-!
## The operators `P_s` and `r_ψ(s)`, and the second moments

In statements about `P`, `ρ` is a representation of `Ḡ`, unitary where stated, on a space of finite
dimension.
-/

/-! ## Good forms: the trace of `r_ψ` against a central idempotent of one factor -/

section BesselTrace

open _root_.NumberField _root_.Pi _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.Finset _root_.Finset _root_.ENNReal _root_.Complex
open scoped _root_.Classical

open scoped _root_.BigOperators

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape}
  (S : Filling E 𝔰) [ok : S.IsAdmissible]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which carries
Weil data, and let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue
fields at the chosen places above the two level primes `p₀`, `p₁`. Let `M = p₀ p₁`, and let `T` be a
finite conjugation-stable set of finite places off which `M⁻¹` is integral, so that `T` contains the
places above `M`. Over the product `LocProd T` of the completions at `T`, let `K` be the group of
integral points of `G` and `K(M)` its principal congruence subgroup of level `M`. Let `F` be a
filling datum (`IsFillingData`): a large lattice datum with `3ϱ + 6` hyperbolic pairs and
`k - (6ϱ + 13)` orthonormal vectors, for the ranks `ϱ = 𝔰.ϱ` and `k = 𝔰.k` of the shape, with
modulus `F.levelUnit = M` and local character `ψ(x) = ψ_f(-x / ϖ)`, where `ϖ` generates the
different. The function `χ_M = extendedBesselChar F.levelUnit` is `ψ(τ(u) / M)` on `u K(M)` for `u`
in the block unitriangular group `𝖴 = besselU`, with `τ(u)` the sum of the entries at the simple
roots, and `0` off `𝖴 K(M)`. Suppose that `T` consists of chosen places and their conjugates, and
put `a z = ∫_K χ_M(y z y⁻¹) dy` for the measure `dy = F.groupMeasure`. For a finite family `σ` in
the stabilizer of the lattice whose members have different reductions in `Ḡ` we have
`∑ |a (σ s)|² ≤ 2 vol(K)²`, where `a` is evaluated at the component of `σ s` at `T`. -/
lemma sum_sq_norm_integral_extendedBesselChar_conjugate_le_oai {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] (hT : T ⊆ S.chosenPlacesAndConj)
    [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) {ι : Type*} [Fintype ι] {σ : ι → S.latticeStabilizer}
    (hσ : Function.Injective fun s : ι ↦ S.reduction (σ s)) :
    ∑ s : ι,
        ‖∫ y : (S.latticeMiddle (LocProd T)).G
            in unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram,
          extendedBesselChar F.levelUnit (y * S.toPlaces T (σ s) * y⁻¹) ∂F.groupMeasure‖ ^ 2 ≤
      2 * F.groupMeasure.real
        (unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram) ^ 2 := by
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  let a (z : (S.latticeMiddle (LocProd T)).G) : ℂ := ∫ y in K,
    extendedBesselChar F.levelUnit (y * z * y⁻¹) ∂F.groupMeasure
  -- `a` is constant on the cosets `C s = σ(s) K(M)`: `K` normalises `K(M)`, and `χ_M` is right
  -- invariant under `K(M)`.
  let C (s : ι) : Set (U (S.latticeMiddle (LocProd T)).splitGram) :=
    ((S.toPlaces T (σ s))⁻¹ * ·) ⁻¹' F.congruenceSubgroup
  have hC_meas (s : ι) : MeasurableSet (C s) := measurable_const_mul _ measurableSet_unitaryLevel
  have ha_const (s : ι) : ∀ z ∈ C s, a z = a (S.toPlaces T (σ s)) := fun z hz ↦
    setIntegral_congr_fun measurableSet_unitaryLevel fun y hy ↦ by
      simpa using extendedBesselChar_mul_of_mem_unitaryLevel (y := y * S.toPlaces T (σ s) * y⁻¹)
        (conj_mem_unitaryLevel hy hz)
  -- The cosets are disjoint, since the `σ s` have different reductions.
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro s t hst
    refine Set.disjoint_left.mpr fun z hs ht ↦ hst <| hσ <| ?_
    simpa [← hF.reduction_eq_iff, eq_comm] using div_mem hs.out ht.out
  -- The integral of `|a|²` over these cosets is at most `massIntegral K = ∫ |a|²`; bound this by
  -- `IsLargeLatticeData.massIntegral_le_main_add_error` with `Q = 2`, and by
  -- `2⁻¹ ^ n ≤ groupMeasure(K)`.
  have h_lintegral :
      (∑ s : ι, ‖a (S.toPlaces T (σ s))‖ₑ ^ 2) * F.groupMeasure F.congruenceSubgroup ≤
        2 * F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup := by
    have h_coset (s : ι) : ∫⁻ z in C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure =
        ‖a (S.toPlaces T (σ s))‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by
      rw [setLIntegral_congr_fun (hC_meas s) fun z hz ↦ by rw [ha_const s z hz]]
      simp [C]
    have h_rank : 𝔰.n + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k := by
      grind [S.pow_chain, Nat.le_self_pow (n := 4) (by norm_num) 𝔰.n]
    calc (∑ s : ι, ‖a (S.toPlaces T (σ s))‖ₑ ^ 2) * F.groupMeasure F.congruenceSubgroup
        = ∑' s : ι, ∫⁻ z in C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure := by
          simp only [h_coset, sum_mul, tsum_fintype]
      _ = ∫⁻ z in ⋃ s, C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure := (lintegral_iUnion hC_meas hC_disj _).symm
      _ ≤ F.massIntegral K := setLIntegral_le_lintegral ..
      _ ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure K + 2⁻¹ ^ 𝔰.n) :=
          hF.massIntegral_le_main_add_error ⟨_, unitaryLevel_le_unitaryLevel_one, le_rfl⟩ le_rfl
            IsLargeLatticeData.modulus_le_half h_rank
      _ ≤ 2 * F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup := by
          grw [hF.inv_two_pow_le_groupMeasure (volume_integers_diff_intUnits_le hT)]
          exact le_of_eq (by ring)
  -- Pass to real numbers and cancel `groupMeasure(K(M)) > 0`.
  have h_pos : 0 < F.groupMeasure.real F.congruenceSubgroup :=
    toReal_pos ((unitaryLevel_open_compact.1 (g := F.levelUnit)).measure_ne_zero _ (by simp))
      (hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)
  refine le_of_mul_le_mul_right ?_ h_pos
  simpa [toReal_sum, Measure.real] using
    toReal_mono (by simp [mul_eq_top, K, hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one])
      h_lintegral

end BesselTrace

/-! ## Good forms: one prime and both primes -/

end New.Filling
end GRHReadable
end

theorem solution.{u_1} : type_of% @GRHReadable.New.Filling.sum_sq_norm_integral_extendedBesselChar_conjugate_le_oai.{u_1} := @GRHReadable.New.Filling.sum_sq_norm_integral_extendedBesselChar_conjugate_le_oai.{u_1}
