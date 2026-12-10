-- Prove2me | solution 1 for GRHReadable.New.Filling.sum_norm_sum_cosetAmplitude_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:57:38.827982+00:00
-- url     : https://prove2.me/submissions/6af60d35-f3e3-4825-aabd-790a7f9f500a

import Mathlib
import Definitions.hex_a9.hex_07.Def_GRHReadableT112
import Definitions.hex_5c.hex_e6.Def_GRHReadableT144
import Definitions.hex_ac.hex_4b.Def_GRHReadableT154
import Theorems.hex_d9.hex_d3.Thm_GRHReadable_New_Filling_IsFillingData_exists_intermediateGroup_norm_floorForm_div_le
import Theorems.hex_51.hex_f2.Thm_GRHReadable_New_Filling_IsFillingData_mul_sum_norm_sum_cosetAmplitude_sq_le
import Theorems.hex_af.hex_e9.Thm_GRHReadable_New_Filling_IsFillingData_norm_floorForm_div_massRatio_le
import Theorems.hex_4f.hex_52.Thm_GRHReadable_New_Filling_exists_isFillingData
import Theorems.hex_98.hex_6a.Thm_GRHReadable_New_Filling_sieve
import Theorems.hex_b2.hex_69.Thm_GRHReadable_New_Floors_IntegralPlace_IsLargeLatticeData_integral_lastEntryDensity
import Theorems.hex_aa.hex_b6.Thm_GRHReadable_New_Floors_IntegralPlace_IsLargeLatticeData_lintegral_formMajorant_ne_top

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.fact_embFin_injective _root_.GRHReadable.New.Space.instDiscreteTopologySubtypeGMemSubgroupMapGeneralLinearGroupUJRatEmbed _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.FinitePlaceDensity
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

section Eichler

variable {u : 𝔰.BesselIndex → A}
  (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
  (hu_last : u (𝔰.besselFrame 𝔰.top) = 0)

include hu_dual hu_last

/-- The matrix of `topEichler` is `topEichlerMatrix`. -/
lemma coe_topEichler : (topEichler hu_dual hu_last e).val.val = topEichlerMatrix T u e := rfl

/-- If the entries of `e` of floor below `𝔰.ϱ` vanish, the scaled Eichler map along `u` attached to
`e` fixes every basis vector of floor below `𝔰.ϱ`. -/
lemma topEichler_mem_floorGroup (he : ∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) :
    topEichler hu_dual hu_last e ∈ T.floorGroup 𝔰.ϱ := by
  -- The basis vectors of floor below `𝔰.ϱ` are orthogonal to `e - z` and to `u`, so they are fixed.
  simp +contextual [mem_floorGroup, coe_topEichler, topEichlerMatrix, hu_dual, vecMulVec_apply, he]

/-- The scaled Eichler map takes `e` to `z` if `e` has the norm of `z` and its coordinate at `z` is
a unit. -/
lemma orbitPoint_topEichler (h_norm : star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z)
    (h_unit : IsUnit (e (𝔰.besselFrame 𝔰.top))) :
    orbitPoint 𝔰.top (topEichler hu_dual hu_last e) = e := by
  have pair_left (y : 𝔰.BesselIndex → A) :
      star u ⬝ᵥ T.splitGram *ᵥ y = y (𝔰.besselFrame 𝔰.top) := by simp [dotProduct_mulVec, hu_dual]
  -- Put `v = e - z`. As `h(e, e) = h(z, z)`, the coefficient of `u` in the image of `e` cancels,
  -- and `e` goes to `e - v = z`.
  refine orbitPoint_eq_iff.2 ?_
  have norm_z : star (Pi.single 𝔰.z 1 : 𝔰.BesselIndex → A) ⬝ᵥ T.splitGram *ᵥ Pi.single 𝔰.z 1 =
      T.splitGram 𝔰.z 𝔰.z := by simp
  -- The rules that would evaluate `h(·, z)` (`mulVec_single`, `Pi.star_single`) are switched off.
  have h_image : topEichlerMatrix T u e *ᵥ e =
      e + inverse (e 𝔰.z) • e 𝔰.z • (Pi.single 𝔰.z 1 - e) := by
    simp [topEichlerMatrix, vecMulVec_mulVec, ← dotProduct_mulVec, ↓op_smul_eq_smul, pair_left,
      -mulVec_single, -Pi.star_single, add_mulVec, smul_mulVec, sub_mulVec, h_norm, norm_z]
    module
  simp [coe_topEichler, h_image, smul_smul, inverse_mul_cancel _ (by simpa using h_unit)]

/-- The scaled Eichler map attached to the last frame vector `z` itself is the identity. -/
lemma topEichler_single : topEichler hu_dual hu_last (Pi.single (𝔰.besselFrame 𝔰.top) 1) = 1 := by
  ext
  simp [coe_topEichler, topEichlerMatrix]

/-- The scaled Eichler map along `u` depends continuously on `e` at every point `e` such that
inversion is continuous at its entry at the last frame vector `z`. -/
lemma continuousAt_topEichler (h_inv : ContinuousAt inverse (e (𝔰.besselFrame 𝔰.top))) :
    ContinuousAt (topEichler hu_dual hu_last) e := by
  rw [isClosedEmbedding_unitary_coe.continuousAt_iff]
  simp only [comp_def, coe_topEichler, topEichlerMatrix]
  exact continuousAt_const.add
    ((h_inv.comp_of_eq (continuousAt_apply _ e) rfl).smul (Continuous.continuousAt (by fun_prop)))

end Eichler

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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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
-- module Solutions.GRHReadable.New.Spanning.Frames.StandardLevel
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

section TailVector

variable {A : Type} {𝔰 : Shape} [CommRing A] [StarRing A]

variable {π : Aˣ} {N t : A} {x : 𝔰.κ → A}

/-- Let `π π̄ = N`, let `h` be the form with Gram matrix `J = (latticeMiddleGram 𝔰 N).splitGram`,
and let `e = vectorOfLastEntry π t x`. Then (a) `h(e, e) = x* x - t t̄ / (π π̄)`, and (b)
`h(z, e) = t`. -/
lemma form_vectorOfLastEntry (hN : π * star ↑π = N) :
    let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := (latticeMiddleGram 𝔰 N).splitGram
    let e : 𝔰.BesselIndex → A := vectorOfLastEntry π t x
    -- (a) the value h(e, e)
    star e ⬝ᵥ J *ᵥ e = star x ⬝ᵥ x - (π * star π)⁻¹.val * t * star t ∧
    -- (b) the pairing h(z, e)
    (J *ᵥ e) 𝔰.z = t := by
  intro J e
  -- in the standard basis `e` has coordinates `v`, and the middle block is `middleGram`
  let B : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := besselLatticeBasis 𝔰 π
  let s : A := (π * star π)⁻¹.val * t
  let v : 𝔰.BesselIndex → A := 0 ⊕ᵥ ((x ⊕ᵥ fun _ : Unit ↦ -s) ⊕ᵥ 0)
  have h_coord : B *ᵥ e = v := by simp [B, e, v, s, vectorOfLastEntry, mulVec_mulVec]
  have h_pair : J *ᵥ e = Bᴴ *ᵥ (𝔰.middleGram N).splitGram *ᵥ v := by
    rw [← h_coord, mulVec_mulVec, mulVec_mulVec, gram_besselLatticeBasis π N hN]
  have h_cancel : N * s = t := by
    rw [← hN, ← mul_assoc, ← Units.coe_star, ← Units.val_mul, Units.mul_inv, one_mul]
  constructor
  · calc star e ⬝ᵥ J *ᵥ e
      _ = star v ⬝ᵥ (𝔰.middleGram N).splitGram *ᵥ v := by
        rw [h_pair, ← star_mulVec_dotProduct, h_coord]
      _ = star x ⬝ᵥ x - star s * (N * s) := by
        simp [v, splitGram, middleGram, mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]
      _ = star x ⬝ᵥ x - (π * star π)⁻¹.val * t * star t := by
        rw [h_cancel]
        simp [s, mul_comm, mul_left_comm]
  · rw [h_pair, ← h_cancel]
    simp [B, v, besselLatticeBasis, splitGram, middleGram, mulVec, dotProduct, Matrix.one_apply]

end TailVector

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
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

/-- The compact set `F.boxSet` of a large lattice datum is the integral unitary group. -/
theorem box_eq : F.boxSet = unitaryLevel integers 1 T.splitGram := by
  obtain ⟨-, h_box, -⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
  exact h_box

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

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.FiberMeasures
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fiber measures of the standard form, and the top quadric by its last entry

At a finite place and in rank at least two, the volume of `κ → A` disintegrates along `ω ↦ ω* ω`
into the fiber measures `Place.normFiberMeasure`. The main result,
`HyperbolicBasis.integral_floorQuadricMeasure_top`, writes the measure of the quadric of vectors of
norm `-N` in `X₀ ⊕ A z` as an integral, over the last entry `t = ⟨z, y⟩` of a vector `y`, of the
fiber measures of the spheres `ω* ω = t t̄ / N - N` in `X₀`.

Notions from other files:

* `Place A`: a locally compact star ring with Haar volume, a multiplicative `modulus`, skew unit
  `δ = skewUnit` and Haar measure `skewMeasure` on the skew elements; `IntegralPlace A` is a finite
  place, or a finite set of finite places read as one ring.
* `P.IsDisintegration μ J l`: the measures `l b`, for skew `b`, are the fiber measures of `μ` on the
  quadrics `x* J x = δ⁻¹ b` and depend continuously on `b`.
* `flatChart S b`, `P.quadricMeasure S b`: coordinates and measure on the quadric of norm `δ⁻¹ b`
  for `planeSumGram S`, the Gram matrix of a hyperbolic plane plus `S`.
* `latticeMiddleGram 𝔰 N`: the Gram matrix of `X₀ ⊕ A z`, where `X₀` has an orthonormal basis `x_i`
  indexed by `𝔰.κ` and `z` has norm `-N`, `N = π π̄`, in the lattice basis `x_i` (`i ≠ k₀`),
  `v = x_{k₀} / π̄ + z / N`, `z`. For such a Gram matrix `T : 𝔰.Form A`, the matrix `T.splitGram`
  is that of the whole space, with hyperbolic planes added.
* `vectorOfLastEntry π t x`: the vector `y = x - (π π̄)⁻¹ t z` of `X₀ ⊕ A z`, in the lattice basis
  of the whole space. Its pairing `⟨z, y⟩` with the last frame vector `z`, called its last entry, is
  `t`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section
namespace New.Floors
open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.GRHReadable.NNReal _root_.NNReal _root_.Sum _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.Function _root_.Function _root_.Filter _root_.Topology

section Place
variable {A ι κ : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [P : Place A] [Fintype ι] [Fintype κ] {𝔰 : Shape} {π : Aˣ} {t : A}

/-- Let the measures `l b`, indexed by the skew elements `b` of the place `A`, disintegrate `μ`
along the form `J`. For a continuous complex function `f` of compact support, the integral of `f`
against `l b` depends continuously on `b`. -/
lemma Place.IsDisintegration.continuous_integral {μ : Measure (ι → A)} {J : Matrix ι ι A}
    {l : skewAdjoint A → Measure (ι → A)} (h : P.IsDisintegration μ J l) {f : (ι → A) → ℂ}
    (hf : Continuous f) (h_supp : HasCompactSupport f) :
    Continuous fun b : skewAdjoint A ↦ ∫ x : ι → A, f x ∂l b := by
  -- Split `f` into real and imaginary parts, and these into positive and negative parts.
  have f_int (b : skewAdjoint A) : Integrable f (l b) :=
    have : IsFiniteMeasureOnCompacts (l b) := h.isFiniteMeasureOnCompacts b
    hf.integrable_of_hasCompactSupport h_supp
  have pos_part (φ : ℂ →L[ℝ] ℝ) :
      Continuous fun b : skewAdjoint A ↦ (∫⁻ x, ENNReal.ofReal (φ (f x)) ∂l b).toReal := by
    have h_supp_pos : HasCompactSupport fun x ↦ (φ (f x)).toNNReal :=
      h_supp.comp_left (g := fun w : ℂ ↦ (φ w).toNNReal) (by simp)
    obtain ⟨h_cont, h_fin⟩ : (Continuous fun b ↦ ∫⁻ x, (φ (f x)).toNNReal ∂l b) ∧
        ∀ b, ∫⁻ x, (φ (f x)).toNNReal ∂l b < ∞ :=
      h.continuous_and_lt_top (by fun_prop) h_supp_pos
    exact continuousOn_toReal.comp_continuous h_cont fun b ↦ (h_fin b).ne
  have real_part (φ : ℂ →L[ℝ] ℝ) : Continuous fun b : skewAdjoint A ↦ ∫ x, φ (f x) ∂l b := by
    have neg_part : Continuous fun b ↦ (∫⁻ x, ENNReal.ofReal (-φ (f x)) ∂l b).toReal := by
      simpa using pos_part (-φ)
    have h_split (b : skewAdjoint A) : ∫ x, φ (f x) ∂l b =
        (∫⁻ x, ENNReal.ofReal (φ (f x)) ∂l b).toReal -
          (∫⁻ x, ENNReal.ofReal (-φ (f x)) ∂l b).toReal :=
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (φ.integrable_comp (f_int b))
    exact ((pos_part φ).sub neg_part).congr fun b ↦ (h_split b).symm
  have h_re : Continuous fun b ↦ ((∫ x, (f x).re ∂l b : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (real_part Complex.reCLM)
  have h_im : Continuous fun b ↦ ((∫ x, (f x).im ∂l b : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (real_part Complex.imCLM)
  exact (h_re.add (h_im.mul_const Complex.I)).congr fun b ↦ integral_re_add_im (f_int b)

/-- For fixed `t`, the map `vectorOfLastEntry π t` is a closed embedding. It sends `x` in
`X₀ = (𝔰.κ → A)` to `x - (π π̄)⁻¹ t z`. -/
lemma isClosedEmbedding_vectorOfLastEntry :
    IsClosedEmbedding (vectorOfLastEntry π t : (𝔰.κ → A) → 𝔰.BesselIndex → A) := by
  -- The coordinates along `X₀` in the standard basis give a continuous left inverse.
  let proj (e : 𝔰.BesselIndex → A) (i : 𝔰.κ) : A :=
    ((besselLatticeBasis 𝔰 π : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ e) (𝔰.indexX₀ i)
  have h_left : LeftInverse proj (vectorOfLastEntry π t) := fun x ↦ by
    have h_std : (besselLatticeBasis 𝔰 π : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ
        vectorOfLastEntry π t x =
          (0 : Fin 𝔰.ϱ → A) ⊕ᵥ ((x ⊕ᵥ fun _ : Unit ↦ -(π * star π)⁻¹ * t) ⊕ᵥ 0) := by
      simp [vectorOfLastEntry]
    ext i
    simp [proj, h_std]
  have h_cont : Continuous proj := by fun_prop
  exact h_left.isClosedEmbedding h_cont (by fun_prop)

end Place

section TailBasis
variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {π : Aˣ} {t : A}

/-- In the basis `middleBasisMatrix`, the orthonormal basis of `X₀` followed by `π⁻¹ z`, the vector
`vectorOfLastEntry π t x = x - (π π̄)⁻¹ t z` has the coordinates `x` on `X₀` and `-π̄⁻¹ t` at
`π⁻¹ z`. The matrix `inclMatrix A (inr ∘ inl)` includes `X₀ ⊕ A z`, the middle block of indices, in
the whole space. -/
lemma vectorOfLastEntry_eq_mulVec (x : 𝔰.κ → A) :
    vectorOfLastEntry π t x =
      inclMatrix A (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ middleBasisMatrix 𝔰 π *ᵥ
        (x ⊕ᵥ fun _ : Unit ↦ (-(star π)⁻¹ : Aˣ) * t) := by
  -- One case for each kind of index: the `e_a`, the basis of `X₀`, the vector `z`, the `e*_a`.
  ext (a | (k | ⟨⟩) | a)
  · simp [vectorOfLastEntry, besselLatticeBasis, inclMatrix, mulVec, dotProduct, one_apply]
  · simp [middleBasisMatrix, vectorOfLastEntry, besselLatticeBasis, inclMatrix, mulVec, dotProduct,
    one_apply]
  · simp [middleBasisMatrix, vectorOfLastEntry, besselLatticeBasis, inclMatrix, mulVec, dotProduct,
    one_apply,
      mul_assoc, mul_left_comm]
  · simp [vectorOfLastEntry, besselLatticeBasis, inclMatrix, mulVec, dotProduct, one_apply]

end TailBasis

variable {A ι κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {𝔰 : Shape} {π : Aˣ} {N : A} {m : ℕ}

/-- At a finite place and in rank at least two, the fiber measures `P.normFiberMeasure κ`
disintegrate the volume of `κ → A` along the standard form `x ↦ x* x`. -/
lemma IntegralPlace.isDisintegration_normFiberMeasure (h_rank : 2 ≤ card κ) :
    P.IsDisintegration volume (1 : Matrix κ κ A) (P.normFiberMeasure κ) := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A, Bᴴ * B = planeSumGram 1 :=
    P.exists_hyperbolic_basis h_rank
  have h_exists : ∃ l : skewAdjoint A → Measure (κ → A),
      P.IsDisintegration volume (1 : Matrix κ κ A) l :=
    ⟨fun b ↦ (P.quadricMeasure 1 b).map (B *ᵥ ·), P.isDisintegration_of_hyperbolic_basis h_rank hB⟩
  unfold Place.normFiberMeasure
  exact Classical.epsilon_spec h_exists

/-- For a basis `B` of the standard form with Gram matrix `planeSumGram 1`, the fiber measure
`P.normFiberMeasure κ b` of `x ↦ x* x` is the image under `B` of the measure `P.quadricMeasure 1 b`
of the flat chart. -/
lemma IntegralPlace.normFiberMeasure_eq_map (h_rank : 2 ≤ card κ)
    {B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) (b : skewAdjoint A) :
    P.normFiberMeasure κ b = (P.quadricMeasure 1 b).map (B *ᵥ ·) :=
  (P.isDisintegration_normFiberMeasure h_rank).unique
    (P.isDisintegration_of_hyperbolic_basis h_rank hB)

/-- At a finite place and in rank at least two, let the columns of `B` have Gram matrix
`planeSumGram 1` for the standard form `x ↦ x* x`: a hyperbolic pair, then orthonormal vectors. In
this basis `flatChart 1 b` sends coordinates `p = ((t, w), a)`, with `a` skew, to a point of the
quadric of norm `δ⁻¹ b` whenever `t` is a unit. The fiber measure `P.normFiberMeasure κ b` of
`x ↦ x* x` is the image under `p ↦ B (flatChart 1 b p)` of the volume in `(t, w)` times
`P.skewMeasure`, the Haar measure of the place on the skew elements. -/
lemma IntegralPlace.normFiberMeasure_eq_map_flatChart (h_rank : 2 ≤ card κ)
    {B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) (b : skewAdjoint A) :
    P.normFiberMeasure κ b = (volume.prod P.skewMeasure).map
      fun p : (A × (Fin (card κ - 2) → A)) × skewAdjoint A ↦ B *ᵥ flatChart 1 b p := by
  have hB_meas : Measurable (B *ᵥ ·) := by fun_prop
  have h_chart_meas : Measurable (flatChart (1 : Matrix (Fin (card κ - 2)) _ A) b) := by fun_prop
  rw [P.normFiberMeasure_eq_map h_rank hB, quadricMeasure, Measure.map_map hB_meas h_chart_meas]
  rfl

/-- At the finite place `P`, if `κ` has at least two elements, the fiber measure
`P.normFiberMeasure κ b` of `x ↦ x* x` on `κ → A` lives on the quadric `x* x = δ⁻¹ b`, where
`δ = P.skewUnit`: almost every `x` satisfies this equation. -/
lemma IntegralPlace.ae_normFiberMeasure_dotProduct_eq (h_rank : 2 ≤ card κ) (b : skewAdjoint A) :
    ∀ᵐ x : κ → A ∂P.normFiberMeasure κ b, star x ⬝ᵥ x = (↑P.skewUnit⁻¹ : A) * b := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A, Bᴴ * B = planeSumGram 1 :=
    P.exists_hyperbolic_basis h_rank
  have h_closed : IsClosed {x : κ → A | star x ⬝ᵥ x = (↑P.skewUnit⁻¹ : A) * b} :=
    isClosed_eq (by fun_prop) continuous_const
  -- The chart takes values on the quadric where the parameter `p.1.1` is a unit, so almost surely.
  have h_unit_pair : ∀ᵐ sw : A × (Fin (card κ - 2) → A), IsUnit sw.1 :=
    quasiMeasurePreserving_fst.ae P.ae_isUnit
  have h_unit : ∀ᵐ p : (A × (Fin (card κ - 2) → A)) × skewAdjoint A ∂volume.prod P.skewMeasure,
      IsUnit p.1.1 :=
    quasiMeasurePreserving_fst.ae h_unit_pair
  rw [P.normFiberMeasure_eq_map_flatChart h_rank hB,
    ae_map_iff (by fun_prop) h_closed.measurableSet]
  filter_upwards [h_unit] with p hp
  calc
    star (B *ᵥ flatChart 1 b p) ⬝ᵥ B *ᵥ flatChart 1 b p
      = star (flatChart 1 b p) ⬝ᵥ planeSumGram 1 *ᵥ flatChart 1 b p := by
        rw [← hB, ← mulVec_mulVec, ← star_mulVec_dotProduct]
    _ = (↑P.skewUnit⁻¹ : A) * b := form_flatChart conjTranspose_one hp

/-- Let `π π̄ = N`, let `X₀ = 𝔰.κ → A` have an orthonormal basis of at least two vectors and let `z`
be orthogonal to it, of norm `-N`; `latticeMiddleGram 𝔰 N` is the form of `X₀ ⊕ A z`. For almost
every `x` for the fiber measure `P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)` of `x ↦ x* x`,
which lives on the sphere `x* x = t t̄ / N - N`, the vector `vectorOfLastEntry π t x = x - N⁻¹ t z`
lies on the top quadric `lastVectorQuadric (latticeMiddleGram 𝔰 N)`, that of the vectors of norm
`-N` in `X₀ ⊕ A z`. -/
lemma IntegralPlace.ae_vectorOfLastEntry_mem_lastVectorQuadric (hN : π * star (π : A) = N)
    (h_rank : 2 ≤ card 𝔰.κ) (t : A) :
    ∀ᵐ x : 𝔰.κ → A ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t),
      vectorOfLastEntry π t x ∈ lastVectorQuadric (latticeMiddleGram 𝔰 N) := by
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := (latticeMiddleGram 𝔰 N).splitGram
  filter_upwards [P.ae_normFiberMeasure_dotProduct_eq h_rank (lastEntrySphereIndex π t)] with x hx
  have h_vanish (i : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) : vectorOfLastEntry π t x i = 0 := by
    -- The indices of `X₀ ⊕ A z` have floor at least `𝔰.ϱ`.
    have h_ne (a : 𝔰.MiddleIndex) : i ≠ inr (inl a) := by
      rintro rfl
      cases a <;> simp [floorOf] at hi
    simp [vectorOfLastEntry_eq_mulVec, inclMatrix, mulVec, dotProduct, one_apply, h_ne]
  have h_sphere : star x ⬝ᵥ x = ↑(π * star π)⁻¹ * t * star t - N := by
    rw [hx, ← hN]
    simp [lastEntrySphereIndex]
  obtain ⟨h_form, -⟩ : star (vectorOfLastEntry π t x) ⬝ᵥ J *ᵥ vectorOfLastEntry π t x =
      star x ⬝ᵥ x - ↑(π * star π)⁻¹ * t * star t ∧ (J *ᵥ vectorOfLastEntry π t x) 𝔰.z = t :=
    form_vectorOfLastEntry hN
  have h_norm : star (vectorOfLastEntry π t x) ⬝ᵥ J *ᵥ vectorOfLastEntry π t x = J 𝔰.z 𝔰.z :=
    calc
      _ = star x ⬝ᵥ x - ↑(π * star π)⁻¹ * t * star t := h_form
      _ = -N := by rw [h_sphere, sub_sub_cancel_left]
      _ = J 𝔰.z 𝔰.z := by simp [J, splitGram, latticeMiddleGram]
  exact ⟨h_vanish, h_norm⟩

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.TopCorrelation
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

lemma sum_sum_mul_integral {X j : Type} [MeasurableSpace X] [Fintype j] {μ : Measure X}
    (R : Matrix j j ℂ) {f : j → j → X → ℂ} (hf : ∀ a b : j, Integrable (f a b) μ) :
    ∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ =
      ∫ x : X, ∑ a : j, ∑ b : j, R a b * f a b x ∂μ := by
  simp (disch := fun_prop) only [← integral_const_mul, ← integral_finsetSum]

/-- Let `R` be a complex matrix and `f a b` integrable functions. If `∑ a b, R a b * f a b x` is a
nonnegative real for every `x`, then `∑ a b, R a b * ∫ f a b` is a nonnegative real. -/
lemma sum_sum_mul_integral_nonneg {X j : Type} [MeasurableSpace X] [Fintype j] {μ : Measure X}
    {R : Matrix j j ℂ} {f : j → j → X → ℂ} (hf : ∀ a b : j, Integrable (f a b) μ)
    (h_nonneg : ∀ x : X, 0 ≤ ∑ a : j, ∑ b : j, R a b * f a b x) :
    0 ≤ ∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ := by
  rw [sum_sum_mul_integral R hf]
  exact integral_nonneg h_nonneg

/-- Let `C` and `L` be compact sets of vectors over `A`, and let `φ` be locally constant along `Q`
at the points of `C`. Then for all scalars `b` near `0` one has `φ (x + b • v) = φ x` whenever
`x ∈ C`, `v ∈ L`, and both `x` and `x + b • v` lie in `Q`. -/
lemma eventually_forall_apply_add_smul_eq {A n : Type} [SemilocalField A] [Fintype n]
    {Q C L : Set (n → A)} (hC : IsCompact C) (hL : IsCompact L) {φ : (n → A) → ℂ}
    (h_loc : ∀ e ∈ C, ∀ᶠ x : n → A in nhds e, x ∈ Q → φ x = φ e) :
    ∀ᶠ b : A in nhds 0, ∀ z ∈ C ×ˢ L,
      z.1 ∈ Q → z.1 + b • z.2 ∈ Q → φ (z.1 + b • z.2) = φ z.1 := by
  refine (hC.prod hL).eventually_forall_of_forall_eventually fun (x, v) ⟨hx, _⟩ ↦ ?_
  -- For `(b, x', v')` near `(0, x, v)`, both `x'` and `x' + b • v'` are close to `x`.
  have h_fst : Tendsto (fun ((_, x', _) : A × (n → A) × (n → A)) ↦ x') (nhds (0, x, v)) (nhds x) :=
    continuousAt_snd.fst
  have h_shift : Tendsto (fun ((b, x', v') : A × (n → A) × (n → A)) ↦ x' + b • v')
      (nhds (0, x, v)) (nhds x) :=
    Continuous.tendsto' (by fun_prop) (0, x, v) x (by simp)
  filter_upwards [h_fst (h_loc x hx), h_shift (h_loc x hx)]
    with ⟨b, x', v'⟩ h_at_fst h_at_shift hQ_fst hQ_shift
  exact (h_at_shift hQ_shift).trans (h_at_fst hQ_fst).symm

/-- Let `C` and `L` be compact sets of vectors over a finite place `A`, and let `φ` be locally
constant along `Q` at the points of `C`. Then for some unit `u` one has `φ x = φ y` whenever
`x ∈ Q`, `y ∈ C ∩ Q` and `x - y` lies in `u • L`. -/
lemma exists_unit_forall_apply_eq_of_inv_smul_sub_mem {A n : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A] [Fintype n] {Q C L : Set (n → A)} (hC : IsCompact C) (hL : IsCompact L)
    {φ : (n → A) → ℂ} (h_loc : ∀ e ∈ C, ∀ᶠ x : n → A in nhds e, x ∈ Q → φ x = φ e) :
    ∃ u : Aˣ, ∀ x ∈ Q, ∀ y ∈ C ∩ Q, u⁻¹ • (x - y) ∈ L → φ x = φ y := by
  -- Units are dense, since almost every element is a unit.
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ : ∃ b : A, IsUnit b ∧ ∀ z ∈ C ×ˢ L,
      z.1 ∈ Q → z.1 + b • z.2 ∈ Q → φ (z.1 + b • z.2) = φ z.1 :=
    (dense_of_ae P.ae_isUnit).inter_nhds_nonempty
      (eventually_forall_apply_add_smul_eq hC hL h_loc)
  refine ⟨u, fun x hx y ⟨hyC, hyQ⟩ hxy ↦ ?_⟩
  have h_point : y + (u : A) • (u⁻¹ • (x - y)) = x := by simp [← Units.smul_def]
  have h_step : y + (u : A) • (u⁻¹ • (x - y)) ∈ Q → φ (y + (u : A) • (u⁻¹ • (x - y))) = φ y :=
    hu (y, u⁻¹ • (x - y)) ⟨hyC, hxy⟩ hyQ
  rw [h_point] at h_step
  exact h_step hx

/-- Let `φ` be a function on vectors over a finite place `A`, supported in `C ∩ Q` with `C` compact,
locally constant along `Q` at the points of `C`, and invariant on its support under a group `H` of
matrices in `GL n R`, where `R = P.integers` is the ring of integers. Then `φ` agrees on `Q` with a
compactly supported function `Φ` that is invariant under small translations and under `H`. -/
theorem exists_step_function_extension {A n : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A] [Fintype n] [DecidableEq n] {G : Subgroup (GL n A)} {H : Subgroup G}
    (hH : H ≤ (intGL n P.integers).subgroupOf G) {Q C : Set (n → A)} (hC : IsCompact C)
    {φ : (n → A) → ℂ} (h_supp : ∀ x : n → A, φ x ≠ 0 → x ∈ C ∩ Q)
    (h_inv : ∀ k ∈ H, ∀ x : n → A, φ x ≠ 0 → φ ((k : GL n A).val *ᵥ x) = φ x)
    (h_loc : ∀ e ∈ C, ∀ᶠ x : n → A in nhds e, x ∈ Q → φ x = φ e) :
    ∃ Φ : (n → A) → ℂ,
      HasCompactSupport Φ ∧
      (∀ᶠ v : n → A in nhds 0, ∀ x : n → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ H, ∀ x : n → A, Φ ((k : GL n A).val *ᵥ x) = Φ x) ∧
      ∀ x ∈ Q, Φ x = φ x := by
  classical
  -- Let `L = R ^ n`. For a small unit `u`, `φ` is constant on `(y + u • L) ∩ Q` for `y` in `C ∩ Q`.
  -- Give `Φ` this value on the class `y + u • L` if `φ y ≠ 0`, and `0` on the other classes.
  obtain ⟨hL_open, hL_compact, -⟩ : IsOpen (intVectors P.integers n : Set (n → A)) ∧
      IsCompact (intVectors P.integers n : Set (n → A)) ∧ volume
        (intVectors P.integers n : Set (n → A)) = 1 :=
    P.isOpen_isCompact_volume_intVectors
  obtain ⟨u, hu⟩ : ∃ u : Aˣ, ∀ x ∈ Q, ∀ y ∈ C ∩ Q,
    u⁻¹ • (x - y) ∈ intVectors P.integers n → φ x = φ y :=
    exists_unit_forall_apply_eq_of_inv_smul_sub_mem hC hL_compact h_loc
  let Near (x y : n → A) : Prop := φ y ≠ 0 ∧ u⁻¹ • (x - y) ∈ intVectors P.integers n
  have const (x y : n → A) (hx : x ∈ Q) (hy : Near x y) : φ x = φ y :=
    hu x hx y (h_supp y hy.1) hy.2
  let Φ (x : n → A) : ℂ := if hx : ∃ y : n → A, Near x y then φ hx.choose else 0
  have Φ_eq (x y : n → A) (hy : Near x y) : Φ x = φ y := by
    have hx : ∃ y : n → A, Near x y := ⟨y, hy⟩
    obtain ⟨h_ne, h_int⟩ : Near x hx.choose := hx.choose_spec
    obtain ⟨hy_ne, hy_int⟩ := hy
    have h_diff : u⁻¹ • (hx.choose - y) ∈ intVectors P.integers n := by
      simpa [smul_sub] using sub_mem hy_int h_int
    exact (dite_eq_left hx).trans (const hx.choose y (h_supp hx.choose h_ne).2 ⟨hy_ne, h_diff⟩)
  have Φ_zero (x : n → A) (hx : ¬∃ y : n → A, Near x y) : Φ x = 0 := dite_eq_right hx
  -- `Φ x'` equals `Φ x` as soon as the near points of `x` and `x'` correspond with equal values.
  have Φ_congr (x x' : n → A) (h : ∀ y : n → A, Near x y → ∃ y' : n → A, Near x' y' ∧ φ y' = φ y)
      (h' : ∀ y' : n → A, Near x' y' → ∃ y : n → A, Near x y) : Φ x' = Φ x := by
    by_cases hx : ∃ y : n → A, Near x y
    · obtain ⟨y, hy⟩ : ∃ y : n → A, Near x y := hx
      obtain ⟨y', hy', h_eq⟩ : ∃ y' : n → A, Near x' y' ∧ φ y' = φ y := h y hy
      rw [Φ_eq x y hy, Φ_eq x' y' hy', h_eq]
    · rw [Φ_zero x hx, Φ_zero x' fun ⟨y', hy'⟩ ↦ hx (h' y' hy')]
  have move (k : G) (hk : k ∈ H) (x y : n → A) (hy : Near x y) :
      Near ((k : GL n A).val *ᵥ x) ((k : GL n A).val *ᵥ y) ∧
        φ ((k : GL n A).val *ᵥ y) = φ y := by
    obtain ⟨hy_ne, hy_int⟩ := hy
    have h_value : φ ((k : GL n A).val *ᵥ y) = φ y := h_inv k hk y hy_ne
    refine ⟨⟨h_value.trans_ne hy_ne, ?_⟩, h_value⟩
    rw [← mulVec_sub, ← mulVec_smul]
    exact (mulVec_mem_intVectors_iff (hH hk)).2 hy_int
  refine ⟨Φ, ?_, ?_, fun k hk x ↦ ?_, fun x hx ↦ ?_⟩
  · -- The support lies in `C + u • L`.
    refine HasCompactSupport.intro (hC.add (hL_compact.smul u)) fun x hx ↦
      Φ_zero x fun ⟨y, hy_ne, hy_int⟩ ↦ hx ?_
    have h_diff : u • (u⁻¹ • (x - y)) = x - y := smul_inv_smul u _
    exact ⟨y, (h_supp y hy_ne).1, x - y, ⟨u⁻¹ • (x - y), hy_int, h_diff⟩, add_sub_cancel y x⟩
  · -- Translation by `u • L` keeps the classes.
    have h_small : ∀ᶠ v : n → A in nhds 0, u⁻¹ • v ∈ intVectors P.integers n :=
      (hL_open.preimage (continuous_const_smul u⁻¹)).mem_nhds (by simp)
    filter_upwards [h_small] with v hv x
    have h_iff (y : n → A) : Near (x + v) y ↔ Near x y := by
      simp [Near, add_sub_right_comm, add_mem_cancel_right hv]
    exact Φ_congr x (x + v) (fun y hy ↦ ⟨y, (h_iff y).2 hy, rfl⟩) fun y hy ↦ ⟨y, (h_iff y).1 hy⟩
  · -- The matrices `k` and `k⁻¹` exchange the near points of `x` and of `k *ᵥ x`.
    refine Φ_congr x ((k : GL n A).val *ᵥ x)
      (fun y hy ↦ ⟨(k : GL n A).val *ᵥ y, move k hk x y hy⟩) fun y hy ↦ ?_
    have h_back : Near (((k⁻¹ : G) : GL n A).val *ᵥ (k : GL n A).val *ᵥ x)
        (((k⁻¹ : G) : GL n A).val *ᵥ y) :=
      (move k⁻¹ (inv_mem hk) ((k : GL n A).val *ᵥ x) y hy).1
    exact ⟨((k⁻¹ : G) : GL n A).val *ᵥ y, by simpa using h_back⟩
  · by_cases h_near : ∃ y : n → A, Near x y
    · obtain ⟨y, hy⟩ : ∃ y : n → A, Near x y := h_near
      rw [Φ_eq x y hy, const x y hx hy]
    · have h_zero : φ x = 0 := by_contra fun h_ne ↦ h_near ⟨x, h_ne, by simp⟩
      rw [Φ_zero x h_near, h_zero]

/-- The coordinate `(i, j)` of the orbital integral tensor `∫ W y ⊗ (W (γ⁻¹ * y))^* ∂μ`. -/
lemma besselOrbitalIntegral_apply {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (W : G → EuclideanSpace ℂ I) (γ : G) (i j : I) :
    besselOrbitalIntegral μ W γ (i, j) = ∫ y : G, W y i * starRingEnd ℂ (W (γ⁻¹ * y) j) ∂μ :=
  rfl

/-- The orbital integral tensor `∫ W y ⊗ (W (γ⁻¹ * y))^* ∂μ` depends only on the values
`W (γ⁻¹ * y)` at the points `y` with `W y ≠ 0`. -/
lemma besselOrbitalIntegral_congr {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    {W : G → EuclideanSpace ℂ I} {γ γ' : G}
    (h_eq : ∀ y : G, W y ≠ 0 → W (γ⁻¹ * y) = W (γ'⁻¹ * y)) :
    besselOrbitalIntegral μ W γ = besselOrbitalIntegral μ W γ' := by
  ext ⟨i, j⟩
  rw [besselOrbitalIntegral_apply, besselOrbitalIntegral_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : W y = 0
  · simp [hy]
  · simp only [h_eq y hy]

/-- If the orbital integral tensor `∫ W y ⊗ (W (γ⁻¹ * y))^* ∂μ` is not zero, then `W y` and
`W (γ⁻¹ * y)` are both nonzero for some `y`. -/
lemma exists_ne_zero_of_besselOrbitalIntegral_ne_zero {G I : Type*} [Group G] [MeasurableSpace G]
    {μ : Measure G} {W : G → EuclideanSpace ℂ I} {γ : G} (h_ne : besselOrbitalIntegral μ W γ ≠ 0) :
    ∃ y : G, W y ≠ 0 ∧ W (γ⁻¹ * y) ≠ 0 := by
  by_contra! h_zero
  refine h_ne (PiLp.ext fun (i, j) ↦ ?_)
  rw [besselOrbitalIntegral_apply]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  by_cases hy : W y = 0
  · simp [hy]
  · simp [h_zero y hy]

/-- Two units of a finite place whose quotient is a unit of the ring of integers `O` (also written
`P.integers`) have the same modulus. -/
lemma IntegralPlace.modulus_eq_of_inv_mul_mem_units {A : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A] {a b : Aˣ} (hab : a⁻¹ * b ∈ (O : Subring A).units) :
    P.modulus b = P.modulus a := by
  obtain ⟨h_int, h_inv_int⟩ : (a⁻¹ * b).val ∈ O ∧ (a⁻¹ * b)⁻¹.val ∈ O :=
    (Submonoid.mem_units_iff _ _).1 hab
  have h_inv_le : (P.modulus (a⁻¹ * b : Aˣ))⁻¹ ≤ 1 :=
    (P.modulus_inv (a⁻¹ * b)).symm.trans_le (modulus_le_one _ h_inv_int)
  have h_one : P.modulus (a⁻¹ * b : Aˣ) = 1 :=
    (modulus_le_one _ h_int).antisymm (ENNReal.inv_le_one.1 h_inv_le)
  calc P.modulus b
    _ = P.modulus a * P.modulus (a⁻¹ * b : Aˣ) := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel_left]
    _ = P.modulus a := by rw [h_one, mul_one]

section Correlation


variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} {T : 𝔰.Form A}
  [P : IntegralPlace A] [IsHermitianUnit T.splitGram] [Fintype ι] [DecidableEq ι]
  {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)

/-- The coordinate of the finite Bessel vector of `Z` at a coset `c` of `F.congruenceSubgroup` in
`Z`, in terms of the chosen representative `c.out`. -/
lemma PlaceData.besselVector_apply (x : T.G) (c : Z.Cosets) :
    Z.besselVector x c = P.extendedBesselChar F.levelUnit (x * (c.out : T.G)⁻¹) :=
  rfl

/-- Let `F` be a place datum of the form `T`, whose Gram matrix `T.splitGram` is hermitian and
invertible, and let `Z` be a group between `F.congruenceSubgroup` and the integral unitary group.
The finite Bessel vector of `Z`, whose coordinates are right translates of the Bessel function
`P.extendedBesselChar F.levelUnit`, is left invariant under the elements of `F.congruenceSubgroup`
in `besselH`, the fixer of the hyperbolic pairs and the last frame vector. -/
lemma PlaceData.besselVector_mul_left {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {k : T.G} (hk : k ∈ besselH ⊓ F.congruenceSubgroup) (x : T.G) :
    Z.besselVector (k * x) = Z.besselVector x := by
  obtain ⟨hk_fix, hk_cong⟩ : k ∈ besselH ∧ k ∈ F.congruenceSubgroup := Subgroup.mem_inf.1 hk
  have h_phase (y : T.G) : P.extendedBesselChar F.levelUnit (k * y) = P.extendedBesselChar
    F.levelUnit y := by
    -- `k` lies in the coset `1 * F.congruenceSubgroup`, and the character of `1` is trivial.
    have h_mul : P.extendedBesselChar F.levelUnit (k * y) =
        P.ψ (F.levelUnit⁻¹.val * simpleRootSum (1 : T.G)) * P.extendedBesselChar F.levelUnit y :=
      P.extendedBesselChar_besselS_mul (mem_partialUnitriangularGroup_of_mem_floorGroup hk_fix)
        (one_mem besselU)
        (by simpa using hk_cong)
    simpa [simpleRootSum_eq_zero_of_mem_besselH (one_mem T.besselH)] using h_mul
  ext c
  rw [besselVector_apply, besselVector_apply, mul_assoc, h_phase]

/-- The finite Bessel vector of `Z`, whose coordinates are translates of the Bessel function
`P.extendedBesselChar F.levelUnit`, is right invariant under the congruence group
`F.congruenceSubgroup`, which `Z` normalises. -/
lemma PlaceData.besselVector_mul_right (x : T.G) {k : T.G} (hk : k ∈ F.congruenceSubgroup) :
    Z.besselVector (x * k) = Z.besselVector x := by
  ext c
  rw [besselVector_apply, besselVector_apply]
  set z : T.G := (c.out : T.G)
  have hZ : (Z : Subgroup T.G) ≤ unitaryLevel P.integers 1 T.splitGram :=
    (Set.mem_Icc.1 Z.property).2
  have h_conj : z * k * z⁻¹ ∈ F.congruenceSubgroup := conj_mem_unitaryLevel (hZ c.out.property) hk
  calc P.extendedBesselChar F.levelUnit (x * k * z⁻¹)
    _ = P.extendedBesselChar F.levelUnit (x * z⁻¹ * (z * k * z⁻¹)) := by simp [mul_assoc]
    _ = P.extendedBesselChar F.levelUnit (x * z⁻¹) :=
      P.extendedBesselChar_mul_of_mem_unitaryLevel h_conj

/-- The finite Bessel vector of `Z` is a continuous function on the unitary group `T.G`. -/
@[fun_prop] lemma PlaceData.continuous_besselVector : Continuous Z.besselVector := by
  fun_prop [IntermediateGroup.besselVector]

/-- The integrand `unfoldedPairing Z p q l y` is continuous in the inverse link `l` and the pair
`y` of group variables together. -/
@[fun_prop] lemma PlaceData.continuous_unfoldedPairing :
    Continuous fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q z.1 z.2 := by
  fun_prop [unfoldedPairing]

namespace IntegralPlace.IsLargeLatticeData

/-- At a large lattice datum `F`, some `Γ : Gauge F` (a scale: a notion of size with a loss
Λ = `Γ.loss`) makes every sequence of units `r` near `p`, and every one near `q`, a head of length
`𝔰.ϱ` (`Γ.IsHead 𝔰.ϱ r`). This means that the inverses of the products `r 0 * ⋯ * r (l-1)`,
`l ≤ 𝔰.ϱ`, have size 1. -/
lemma exists_gauge_isHead {F : PlaceData ι T (m + 1)} (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∃ Γ : Gauge F,
      (∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r) ∧
      ∀ᶠ r : ℕ → Aˣ in nhds q, Γ.IsHead 𝔰.ϱ r := by
  -- Take the gauge of scale `star α * α` for a unit `α` close to `0`: as `O` is open, this scale
  -- absorbs the finitely many inverse products, locally uniformly in the head.
  -- `Bounded a r` says that these products have size `1` for the scale `star a * a`.
  let Bounded (a : A) (r : ℕ → Aˣ) : Prop :=
    ∀ i ≤ 𝔰.ϱ, (star a * a) ^ 1 * (∏ l ∈ range i, r l)⁻¹.val ∈ O
  have near (r₀ : ℕ → Aˣ) : ∀ᶠ a : A in nhds 0, ∀ᶠ r : ℕ → Aˣ in nhds r₀, Bounded a r := by
    refine Eventually.curry_nhds (p := fun z : A × (ℕ → Aˣ) ↦ Bounded z.1 z.2) ?_
    refine (finite_le_nat 𝔰.ϱ).eventually_all.2 fun i _ ↦ ?_
    have h_cont : Continuous fun z : A × (ℕ → Aˣ) ↦
        (star z.1 * z.1) ^ 1 * (∏ l ∈ range i, z.2 l)⁻¹.val := by fun_prop
    -- At `a = 0` the value is `0`, which lies in the open set `O`.
    exact h_cont.continuousAt.eventually_mem (isOpen_O.mem_nhds (by simp))
  -- Units are dense, since almost every element is a unit.
  obtain ⟨_, ⟨α, rfl⟩, hp, hq⟩ : ∃ a : A, IsUnit a ∧
      (∀ᶠ r : ℕ → Aˣ in nhds p, Bounded a r) ∧ ∀ᶠ r : ℕ → Aˣ in nhds q, Bounded a r :=
    (dense_of_ae P.ae_isUnit).inter_nhds_nonempty ((near p).and (near q))
  have hp_zero : (star α.val * α.val) ^ 1 * (∏ l ∈ range 0, p l)⁻¹.val ∈ O :=
    hp.self_of_nhds 0 (Nat.zero_le _)
  have α_int : (star α * α).val ∈ P.integers := by simpa using hp_zero
  have α_star : star (star α * α).val = (star α * α).val := by simp [mul_comm]
  let Γ : Gauge F := gauge (star α * α) α_int α_star
  have isHead_iff (r : ℕ → Aˣ) : Γ.IsHead 𝔰.ϱ r ↔ Bounded α r := Iff.rfl
  exact ⟨Γ, by simpa only [isHead_iff] using hp, by simpa only [isHead_iff] using hq⟩

/-- Let `F` be a large lattice datum. The scaled orbital integral `scaledOrbitalIntegral Z p l` is a
density depending on `p` times `∫ W y ⊗ (W (l w_p⁻¹ y))^*` over the unitary group, with `W` the
finite Bessel vector of `Z` and `w_p` the Weyl element of the head `p`. For `z = (r, s)` near
`(p, 1)` with `s` in the floor group G^(ϱ), it does not change when `p` is replaced by `r` and `l`
by `l * s`, for all `l` in G^(ϱ) at once. -/
lemma eventually_scaledOrbitalIntegral_mul_eq_self {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∀ᶠ z : (ℕ → Aˣ) × T.G in nhds (p, 1), z.2 ∈ T.floorGroup 𝔰.ϱ →
      ∀ l ∈ T.floorGroup 𝔰.ϱ, scaledOrbitalIntegral Z z.1 (l * z.2) = scaledOrbitalIntegral Z p
        l := by
  -- For heads of a gauge, the integrand defining `scaledOrbitalIntegral` vanishes off the compact
  -- set `C` (`Gauge.hasMatrixSize_of_ne_zero`). For `z` near `(p, 1)` the argument changes, for all
  -- `y` in `C`, by a right translation from `F.congruenceSubgroup`.
  obtain ⟨Γ, head_p, -⟩ : ∃ Γ : Gauge F, (∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r) ∧
      ∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r := h.exists_gauge_isHead p p
  let C : Set T.G := {y : T.G | Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y : GL 𝔰.BesselIndex A).val}
  have cong_open : IsOpen (F.congruenceSubgroup : Set T.G) := unitaryLevel_open_compact.1
  have near_cong : ∀ᶠ z : (ℕ → Aˣ) × T.G in nhds (p, 1), ∀ y ∈ C,
      y⁻¹ * weylElem 𝔰.ϱ p * z.2 * (weylElem 𝔰.ϱ z.1)⁻¹ * y ∈ F.congruenceSubgroup :=
    Γ.isCompact_hasMatrixSize.eventually_forall_of_forall_eventually fun y _ ↦
      -- At `(p, 1)` the product is `1`, which lies in the open group `F.congruenceSubgroup`.
      (cong_open.preimage (by fun_prop)).mem_nhds (by simp)
  have near_unit : ∀ᶠ r : ℕ → Aˣ in nhds p, ∀ j ∈ range 𝔰.ϱ, (p j)⁻¹ * r j ∈ O.units := by
    refine (range 𝔰.ϱ).eventually_all.2 fun j _ ↦ ?_
    have h_cont : Continuous fun r : ℕ → Aˣ ↦ (p j)⁻¹ * r j := by fun_prop
    exact h_cont.continuousAt.eventually_mem ((O.isOpen_units isOpen_O).mem_nhds (by simp))
  filter_upwards [near_cong, continuousAt_fst (head_p.and near_unit)]
    with ⟨r, s⟩ h_cong ⟨head_r, h_unit⟩ hs l hl
  have modulus_eq (j : ℕ) (hj : j ∈ range 𝔰.ϱ) : P.modulus (r j) = P.modulus (p j) :=
    modulus_eq_of_inv_mul_mem_units (h_unit j hj)
  have density_eq : F.headDensity 𝔰.ϱ r 1 = F.headDensity 𝔰.ϱ p 1 := by
    unfold headDensity
    exact prod_congr rfl fun j hj ↦ by simp [modulus_eq j hj]
  have W_eq (y : T.G) (hy : Z.besselVector y ≠ 0) :
      Z.besselVector ((weylElem 𝔰.ϱ r * (l * s)⁻¹)⁻¹ * y) =
        Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y) := by
    by_contra h_ne
    -- One of the two values is nonzero; with `Z.besselVector y ≠ 0` this puts `y` in `C`.
    have hC : y ∈ C := by
      obtain h_r | h_p : Z.besselVector ((weylElem 𝔰.ϱ r * (l * s)⁻¹)⁻¹ * y) ≠ 0 ∨
          Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y) ≠ 0 := Ne.ne_or_ne 0 h_ne
      · exact Γ.hasMatrixSize_of_ne_zero (isCut_besselVector Z) head_r (inv_mem (mul_mem hl hs)) hy
          h_r
      · exact Γ.hasMatrixSize_of_ne_zero (isCut_besselVector Z) head_p.self_of_nhds (inv_mem hl) hy
          h_p
    have h_arg : (weylElem 𝔰.ϱ r * (l * s)⁻¹)⁻¹ * y =
        (weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y *
          (y⁻¹ * weylElem 𝔰.ϱ p * s * (weylElem 𝔰.ϱ r)⁻¹ * y) := by
      group
    exact h_ne (by rw [h_arg, besselVector_mul_right Z _ (h_cong y hC)])
  rw [scaledOrbitalIntegral, scaledOrbitalIntegral, density_eq,
    besselOrbitalIntegral_congr F.groupMeasure W_eq]

/-- Let `F` be a large lattice datum. The scaled orbital integral `scaledOrbitalIntegral Z p l`
vanishes for `l` in the floor group `T.floorGroup 𝔰.ϱ` outside some compact set. -/
lemma exists_isCompact_scaledOrbitalIntegral_support {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∃ C : Set T.G, IsCompact C ∧ ∀ l ∈ T.floorGroup 𝔰.ϱ,
      scaledOrbitalIntegral Z p l ≠ 0 → l ∈ C := by
  -- If the integral at `l` is not zero, some `y` and `y' = l w⁻¹ y` lie in the compact set `S`,
  -- where `w` is the Weyl element of `p`, and `l = y' y⁻¹ w`.
  obtain ⟨Γ, hp⟩ : ∃ Γ : Gauge F, Γ.IsHead 𝔰.ϱ p :=
    (h.exists_gauge_isHead p p).imp fun Γ ⟨h_near, _⟩ ↦ h_near.self_of_nhds
  have h_cut : F.IsCut Z.besselVector := isCut_besselVector Z
  let S : Set T.G := {y : T.G | Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y : GL 𝔰.BesselIndex A).val}
  have hS : IsCompact S := Γ.isCompact_hasMatrixSize
  refine ⟨(fun (y, y') ↦ y' * y⁻¹ * weylElem 𝔰.ϱ p) '' S ×ˢ S,
    (hS.prod hS).image (by fun_prop), fun l hl h_ne ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ : ∃ y : T.G, Z.besselVector y ≠ 0 ∧
      Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y) ≠ 0 :=
    exists_ne_zero_of_besselOrbitalIntegral_ne_zero (right_ne_zero_of_smul h_ne)
  have y_mem : y ∈ S := Γ.hasMatrixSize_of_ne_zero h_cut hp (inv_mem hl) hy hy'
  set y' : T.G := (weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y
  -- The two points change roles for the head `star p` and the link `l`.
  have h_back : (weylElem 𝔰.ϱ (star p) * l)⁻¹ * y' = y := by
    simp [y', mul_assoc, (weylElem_mul_left_comm hl).1]
  have y'_mem : y' ∈ S := Γ.hasMatrixSize_of_ne_zero h_cut hp.star_head hl hy' (by rwa [h_back])
  exact ⟨(y, y'), ⟨y_mem, y'_mem⟩, by simp [y', mul_assoc]⟩

/-- At a large lattice datum `F` and for `l` in the floor group G^(ϱ), the pairing of the scaled
orbital integrals with heads `p`, `q` at `l` is the density `F.headDensity 𝔰.ϱ p q` of the two heads
times the integral of the integrand `unfoldedPairing Z p q l` over two copies of the group. -/
lemma inner_scaledOrbitalIntegral {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ⟪scaledOrbitalIntegral Z p l, scaledOrbitalIntegral Z q l⟫_ℂ = (F.headDensity 𝔰.ϱ p q).toReal *
      ∫ y : T.G × T.G, unfoldedPairing Z p q l y ∂F.groupMeasure.prod F.groupMeasure := by
  obtain ⟨Γ, hp, hq⟩ : ∃ Γ : Gauge F, (∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r) ∧
      ∀ᶠ r : ℕ → Aˣ in nhds q, Γ.IsHead 𝔰.ϱ r := h.exists_gauge_isHead p q
  have h_density : ((F.headDensity 𝔰.ϱ p q).toReal : ℂ) =
      (F.headDensity 𝔰.ϱ p 1).toReal * (F.headDensity 𝔰.ϱ q 1).toReal := by
    simp [headDensity, mul_rpow_of_nonneg, mul_pow, prod_mul_distrib]
  have h_inner : ⟪besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ p * l⁻¹),
      besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ q * l⁻¹)⟫_ℂ =
        ∫ y : T.G × T.G, unfoldedPairing Z p q l y ∂F.groupMeasure.prod F.groupMeasure := by
    simpa only [unfoldedPairing, inner_conj_symm] using
      Γ.inner_besselOrbitalIntegral (μ := F.groupMeasure) (isCut_besselVector Z)
        (continuous_besselVector Z) hp.self_of_nhds hq.self_of_nhds (inv_mem hl)
  rw [scaledOrbitalIntegral, scaledOrbitalIntegral, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul, h_inner,
    h_density]
  simp [mul_assoc]

/-- Let `p` and `q` be heads for a gauge `Γ` of a large lattice datum, and let `l` lie in the floor
group G^(ϱ). If the integrand `unfoldedPairing Z p q l` of the pairing of the scaled orbital
integrals is nonzero at `(y₁, y₂)`, then the entries of `y₁` and `y₂` have size `60 * 𝔰.n ^ 2` for
`Γ`. -/
lemma hasMatrixSize_of_unfoldedPairing_ne_zero {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {p q : ℕ → Aˣ} [h : P.IsLargeLatticeData F] {Γ : Gauge F} (hp : Γ.IsHead 𝔰.ϱ p)
      (hq : Γ.IsHead 𝔰.ϱ q)
    {l y₁ y₂ : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) (h_ne : unfoldedPairing Z p q l (y₁, y₂) ≠ 0) :
    Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y₁ : GL 𝔰.BesselIndex A).val ∧
      Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y₂ : GL 𝔰.BesselIndex A).val := by
  -- Both inner products in the integrand are nonzero, hence so are all four vectors.
  have h_cut : F.IsCut Z.besselVector := isCut_besselVector Z
  have h₁ : Z.besselVector y₁ ≠ 0 := fun h_zero ↦ h_ne (by simp [unfoldedPairing, h_zero])
  have h₂ : Z.besselVector y₂ ≠ 0 := fun h_zero ↦ h_ne (by simp [unfoldedPairing, h_zero])
  have h₁' : Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y₁) ≠ 0 := fun h_zero ↦
    h_ne (by simp only [unfoldedPairing, h_zero, inner_zero_right, mul_zero])
  have h₂' : Z.besselVector ((weylElem 𝔰.ϱ q * l⁻¹)⁻¹ * y₂) ≠ 0 := fun h_zero ↦
    h_ne (by simp only [unfoldedPairing, h_zero, inner_zero_left, mul_zero])
  exact ⟨Γ.hasMatrixSize_of_ne_zero h_cut hp (inv_mem hl) h₁ h₁',
    Γ.hasMatrixSize_of_ne_zero h_cut hq (inv_mem hl) h₂ h₂'⟩

/-- At a large lattice datum `F` there is a finite constant `C` such that the integral over `k` of
the norm of the integrand `unfoldedPairing Z p q (k * l) (y₁, y₂)` is at most `C` times the norm of
`⟪W y₁, W y₂⟫`, with `W` the finite Bessel vector of `Z`. Here `k` is integrated against
`F.quotientMeasureFrom i`, the convolution of the measures of the floors from `i` on. -/
lemma exists_lintegral_enorm_unfoldedPairing_le {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] (i : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ l y₁ y₂ : T.G,
      ∫⁻ k : T.G, ‖unfoldedPairing Z p q (k * l) (y₁, y₂)‖ₑ ∂F.quotientMeasureFrom i ≤
        ‖⟪Z.besselVector y₁, Z.besselVector y₂⟫_ℂ‖ₑ * C := by
  obtain ⟨Γ, -⟩ := h.exists_gauge_isHead p q
  let W : T.G → EuclideanSpace ℂ Z.Cosets := Z.besselVector
  -- The integrals `∫ ‖⟪W (k * a), W (k * b)⟫_ℂ‖` over these floors are at most `C < ∞`.
  obtain ⟨C, hC, h_bd⟩ : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ a b : T.G,
      ∫⁻ k, ‖frameCorrelation W 1 (k * a) (k * b)‖ₑ ∂F.quotientMeasureFrom i ≤ C :=
    (Γ.isPairingKernel_frameCorrelation_one (isCut_besselVector Z) 0).exists_lintegral_le i
  refine ⟨C, hC, fun l y₁ y₂ ↦ ?_⟩
  let a : T.G := l * ((weylElem 𝔰.ϱ q)⁻¹ * y₂)
  let b : T.G := l * ((weylElem 𝔰.ϱ p)⁻¹ * y₁)
  have h_pair : ∫⁻ k, ‖⟪W (k * a), W (k * b)⟫_ℂ‖ₑ ∂F.quotientMeasureFrom i ≤ C := by
    simpa [W, frameCorrelation] using h_bd a b
  calc ∫⁻ k, ‖unfoldedPairing Z p q (k * l) (y₁, y₂)‖ₑ ∂F.quotientMeasureFrom i
    _ = ‖⟪W y₁, W y₂⟫_ℂ‖ₑ * ∫⁻ k, ‖⟪W (k * a), W (k * b)⟫_ℂ‖ₑ ∂F.quotientMeasureFrom i := by
      simp [W, a, b, unfoldedPairing, mul_assoc, ← ofReal_norm, lintegral_const_mul']
    _ ≤ ‖⟪W y₁, W y₂⟫_ℂ‖ₑ * C := by gcongr

/-- Let `F` be a large lattice datum, `i ≥ 𝔰.ϱ`, and `l` in the floor group `T.floorGroup 𝔰.ϱ`. The
integrand `unfoldedPairing Z p q (k * l) (y₁, y₂)` of the pairing of the scaled orbital integrals at
`k * l` is integrable in `(k, y₁, y₂)`. Here `k` is integrated against `F.quotientMeasureFrom i`,
the convolution of the measures of the floors from `i` on. -/
lemma integrable_unfoldedPairing {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] {i : ℕ} (hi : 𝔰.ϱ ≤ i) {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    Integrable (fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q (z.1 * l) z.2)
      ((F.quotientMeasureFrom i).prod (F.groupMeasure.prod F.groupMeasure)) := by
  -- The integral of the norm over `k` is bounded by a continuous function of the two group
  -- variables, and it vanishes off a compact set.
  obtain ⟨Γ, hp, hq⟩ : ∃ Γ : Gauge F, (∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r) ∧
      ∀ᶠ r : ℕ → Aˣ in nhds q, Γ.IsHead 𝔰.ϱ r := h.exists_gauge_isHead p q
  let Φ (k : T.G) (y : T.G × T.G) : ℂ := unfoldedPairing Z p q (k * l) y
  let B (y : T.G × T.G) : ℂ := ⟪Z.besselVector y.1, Z.besselVector y.2⟫_ℂ
  have : BorelSpace (T.G × T.G) := Prod.borelSpace
  have hΦ : Measurable (uncurry Φ) := Continuous.measurable (by fun_prop)
  have hB : Continuous B := by fun_prop
  let M₂ : Measure (T.G × T.G) := F.groupMeasure.prod F.groupMeasure
  obtain ⟨C, hC, h_le⟩ : ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ y : T.G × T.G, ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i ≤ ‖B y‖ₑ * C :=
    (exists_lintegral_enorm_unfoldedPairing_le Z p q i).imp
      fun C ⟨hC, h_bd⟩ ↦ ⟨hC, fun (y₁, y₂) ↦ h_bd l y₁ y₂⟩
  let S : Set T.G := {y : T.G | Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y : GL 𝔰.BesselIndex A).val}
  have hS : IsCompact S := Γ.isCompact_hasMatrixSize
  have h_supp : support (fun y : T.G × T.G ↦ ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i) ⊆ S ×ˢ S := by
    rintro ⟨y₁, y₂⟩ hy
    obtain ⟨k, hk, h_ne⟩ : ∃ k ∈ T.floorGroup i, ‖Φ k (y₁, y₂)‖ₑ ≠ 0 :=
      exists_ne_zero_of_ae (ae_descConv_mem ae_floorMeasure_mem) hy
    exact hasMatrixSize_of_unfoldedPairing_ne_zero Z hp.self_of_nhds hq.self_of_nhds
      (mul_mem (floorGroup_anti hi hk) hl) (enorm_ne_zero.1 h_ne)
  have hB_int : IntegrableOn B (S ×ˢ S) M₂ := hB.continuousOn.integrableOn_compact (hS.prod hS)
  refine ⟨hΦ.aestronglyMeasurable, ?_⟩
  calc ∫⁻ z, ‖uncurry Φ z‖ₑ ∂(F.quotientMeasureFrom i).prod M₂
    _ = ∫⁻ y, ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i ∂M₂ :=
      lintegral_prod_symm _ hΦ.enorm.aemeasurable
    _ = ∫⁻ y in S ×ˢ S, ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i ∂M₂ :=
      (setLIntegral_eq_of_support_subset h_supp).symm
    _ ≤ ∫⁻ y in S ×ˢ S, ‖B y‖ₑ * C ∂M₂ := lintegral_mono h_le
    _ = (∫⁻ y in S ×ˢ S, ‖B y‖ₑ ∂M₂) * C := lintegral_mul_const' C _ hC.ne
    _ < ∞ := ENNReal.mul_lt_top hB_int.hasFiniteIntegral hC

/-- If `F` is a large lattice datum and `l` lies in `T.floorGroup 𝔰.ϱ`, the group fixing every basis
vector of floor below `𝔰.ϱ`, then the inner product of `scaledOrbitalIntegral Z p (k * l)` and
`scaledOrbitalIntegral Z q (k * l)` is integrable in `k` for `F.measureH`. -/
lemma integrable_inner_scaledOrbitalIntegral {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    Integrable (fun k : T.G ↦ ⟪scaledOrbitalIntegral Z p (k * l),
      scaledOrbitalIntegral Z q (k * l)⟫_ℂ) F.measureH := by
  have h_mem : ∀ᵐ k : T.G ∂F.measureH, k ∈ besselH := F.ae_measureH_mem_besselH
  have h_top : F.quotientMeasureFrom 𝔰.ϱ.succ = F.measureH := by simp [descConv]
  have h_int : Integrable (fun k : T.G ↦ ∫ y : T.G × T.G, unfoldedPairing Z p q (k * l) y
      ∂F.groupMeasure.prod F.groupMeasure) F.measureH := by
    rw [← h_top]
    exact (integrable_unfoldedPairing Z p q 𝔰.ϱ.le_succ hl).integral_prod_left
  refine (h_int.const_mul (F.headDensity 𝔰.ϱ p q).toReal).congr ?_
  filter_upwards [h_mem] with k hk
  exact (inner_scaledOrbitalIntegral Z p q (mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hk) hl)).symm

end IntegralPlace.IsLargeLatticeData

end Correlation

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.TopFloor
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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
# The density at the last entry

A finite set of finite places is read as one ring (`IntegralPlace`); the docstrings call it a finite
place. This file defines the pairing over a fibre and the density at the last entry. The pairing of
the scaled orbital integrals over the fixer of `z` in G^(ϱ), `PlaceData.fiberPairing`, is a function
of `e = l⁻¹ z` on the last vector quadric. At a large lattice datum it agrees there with a step
function. Its integral over the vectors `e` with a given pairing `⟨z, e⟩` is the density
`PlaceData.lastEntryDensity`. The file proves four things. This density is continuous. Its sums
against positive semidefinite matrices, over heads with one common last entry, are nonnegative. Its
Fourier transform in the last entry is the form of floor `𝔰.ϱ`. Finally, the file bounds, by the
fiber pairing at a point, the sums of the pairings of scaled orbital integrals over the congruence
cosets of the links that lie over that point.

## Main definitions and results

* `New.Floors.IntegralPlace.IsLargeLatticeData.sum_fiberPairing_nonneg`: At a large lattice datum
  `F` and at every vector `e`, the sum of the fiber pairings of the heads `ω a` against a positive
  semidefinite matrix `R` is a nonnegative real.
* `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral_floorQuadric`: At a large
  lattice datum `F`, the form `F.floorForm 𝔰.ϱ` with the weight `ψ (ξ θ)` on the last diagonal entry
  `θ` of the frame Gram matrix is the integral, over the points `e` of the last vector quadric, of
  `ψ (ξ ⟨z, e⟩)` (`z` the last frame vector) times any continuous function `Φ` that extends the
  fiber pairing.

Notions from other files:
* `T.floorGroup l`, written G^(l), fixes the basis vectors of the floors below `l` in the unitary
  group `T.G`; `besselH` is `T.floorGroup 𝔰.n` with `𝔰.n = 𝔰.ϱ + 1`, which also fixes the last frame
  vector `z`, in position `𝔰.top`; `orbitPoint 𝔰.top l` is `l⁻¹ z`.
* Place data `F` give measures on these groups (`F.measureH` on `besselH`) and a congruence subgroup
  `F.congruenceSubgroup`; `P.IsLargeLatticeData F` says that they are large lattice data at a finite
  place `P`.
* `Z` is a group between `F.congruenceSubgroup` and the integral unitary group, and `Z.besselVector`
  is the vector of the finite Bessel functions of the cosets of `F.congruenceSubgroup` in `Z`.
* `weylElem 𝔰.ϱ p` is the Weyl element of a sequence `p` of units. An element `w_p l⁻¹` with `l` in
  the floor group has head `p` and link `l⁻¹`. The sequence is a head for a gauge `Γ` (a family of
  compact bounds on entries) if its inverse partial products are bounded by the gauge.
* `PlaceData.scaledOrbitalIntegral` (in `New.Spanning.Frames.TopCorrelation`) is the normalized
  orbital integral of the finite Bessel vector of `Z` at `w_p l⁻¹`, indexed by pairs of cosets.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.ENNReal _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.ComplexOrder _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.PlaceData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

section FiberPairing

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} {T : 𝔰.Form A}
  [P : IntegralPlace A] [IsHermitianUnit T.splitGram] [Fintype ι] [DecidableEq ι]
  {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) {j : Type} [Fintype j]

/-- Two elements `l`, `l'` of the floor group G^(ϱ) with `l'⁻¹ z = l⁻¹ z` differ on the left by an
element of `besselH`, the fixer in G^(ϱ) of the last frame vector `z`. -/
lemma mul_inv_mem_besselH_of_orbitPoint_eq {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {l l' : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ)
    (hl' : l' ∈ T.floorGroup 𝔰.ϱ) (h_point : orbitPoint 𝔰.top l' = orbitPoint 𝔰.top l) :
    l' * l⁻¹ ∈ T.besselH := by
  simpa only [inv_inv] using partialUnitriangularGroup_inf_floorGroup_last.le
    (inv_mul_mem_of_orbitPoint_eq (inv_mem hl') (inv_mem hl) (by simpa using h_point))

/-- For `l` in the floor group G^(ϱ) = `T.floorGroup 𝔰.ϱ`, the fixer of the hyperbolic pairs,
`fiberPairing Z p q` at `orbitPoint 𝔰.top l = l⁻¹ z` is the integral over `k` of the pairing of
`scaledOrbitalIntegral Z p (k * l)` and `scaledOrbitalIntegral Z q (k * l)`. Here `k` is integrated
against `F.measureH`, the measure of the place datum on `besselH`, the fixer of `z` in G^(ϱ). -/
lemma PlaceData.fiberPairing_orbitPoint {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    fiberPairing Z p q (orbitPoint 𝔰.top l) =
      ∫ k : T.G, ⟪scaledOrbitalIntegral Z p (k * l),
        scaledOrbitalIntegral Z q (k * l)⟫_ℂ ∂F.measureH := by
  -- The chosen element is `l` up to `besselH` on the left, and `F.measureH` is right invariant.
  have h_ex : ∃ l' ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l' = orbitPoint 𝔰.top l := ⟨l, hl, rfl⟩
  let l' : T.G := h_ex.choose
  obtain ⟨hl', h_point⟩ : l' ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top l' = orbitPoint 𝔰.top l :=
    h_ex.choose_spec
  have h_fix : l' * l⁻¹ ∈ T.besselH := mul_inv_mem_besselH_of_orbitPoint_eq hl hl' h_point
  have h_pres : MeasurePreserving (fun k : T.G ↦ k * (l' * l⁻¹)) F.measureH F.measureH :=
    ⟨measurable_mul_const _, by rw [← mconv_dirac, F.measureH_mconv_dirac h_fix]⟩
  let f (g : T.G) : ℂ := ⟪scaledOrbitalIntegral Z p g, scaledOrbitalIntegral Z q g⟫_ℂ
  calc fiberPairing Z p q (orbitPoint 𝔰.top l)
    _ = ∫ k, f (k * l') ∂F.measureH := dite_eq_left h_ex
    _ = ∫ k, f (k * (l' * l⁻¹) * l) ∂F.measureH := by simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = ∫ k, f (k * l) ∂F.measureH :=
      h_pres.integral_comp (measurableEmbedding_mulRight _) fun k ↦ f (k * l)

/-- Every `l` in `T.floorGroup 𝔰.ϱ` maps `lastVectorQuadric T` into itself. Here
`lastVectorQuadric T` is the set of vectors with no component along the hyperbolic pairs and with
the norm of the last frame vector `z`. -/
lemma mulVec_mem_lastVectorQuadric {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A}
    [IsHermitianUnit T.splitGram] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) {e : 𝔰.BesselIndex → A}
    (he : e ∈ lastVectorQuadric T) : (l : GL 𝔰.BesselIndex A).val *ᵥ e ∈ lastVectorQuadric T := by
  obtain ⟨h_floor, h_norm⟩ : (∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) ∧
      star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z := he
  refine ⟨fun i hi ↦ ?_, (U.form_mulVec_mulVec l e e).trans h_norm⟩
  -- The row `i` of `l` is that of the identity matrix.
  have h_row (a : 𝔰.BesselIndex) :
      (l : GL 𝔰.BesselIndex A) i a = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) i a :=
    apply_eq_one_apply_of_mem_floorGroup hl i a (.inl ⟨hi, hi⟩)
  simp [mulVec, dotProduct, h_row, Matrix.one_apply, h_floor i hi]

/-- Let `F` be a place datum and `Z` a group between the congruence subgroup `F.congruenceSubgroup`
and the integral unitary group. The sum `headSumNormSq Z R ω l` against `R` of the pairings of the
scaled orbital integrals with heads `ω a` splits over the coordinates `x` of these integrals, which
are pairs of cosets of `F.congruenceSubgroup` in `Z`: the term of `x` is `v^* R v` for the vector
`v a = scaledOrbitalIntegral Z (ω a) l x`. -/
lemma PlaceData.headSumNormSq_eq_sum {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {j : Type} [Fintype j] (R : Matrix j j ℂ) (ω : j → ℕ → Aˣ) (l : T.G) :
    headSumNormSq Z R ω l = ∑ x : Z.Cosets × Z.Cosets,
      star (fun a : j ↦ scaledOrbitalIntegral Z (ω a) l x) ⬝ᵥ R *ᵥ fun a : j ↦
        scaledOrbitalIntegral Z (ω a) l x := by
  let c (a : j) : EuclideanSpace ℂ (Z.Cosets × Z.Cosets) := scaledOrbitalIntegral Z (ω a) l
  calc headSumNormSq Z R ω l
    _ = ∑ a : j, ∑ b : j, ∑ x : Z.Cosets × Z.Cosets, star (c a x) * (R a b * c b x) := by
      simp [c, headSumNormSq, inner, mul_sum, mul_comm, mul_assoc]
    _ = ∑ x : Z.Cosets × Z.Cosets, ∑ a : j, ∑ b : j, star (c a x) * (R a b * c b x) := by
      simp only [sum_comm (γ := Z.Cosets × Z.Cosets)]
    _ = _ := by simp [c, mulVec, dotProduct, mul_sum]

/-- The pairings of the scaled orbital integrals of `Z` at `l` for the heads `ω a`, summed against a
positive semidefinite matrix `R`, give a nonnegative real. -/
lemma PlaceData.headSumNormSq_nonneg {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    (l : T.G) : 0 ≤ headSumNormSq Z R ω l := by
  rw [headSumNormSq_eq_sum]
  exact sum_nonneg fun x _ ↦ hR.dotProduct_mulVec_nonneg _

/-- For `l` in the floor group `T.floorGroup 𝔰.ϱ`, the vector `orbitPoint 𝔰.top l = l⁻¹ z` lies in
`lastVectorQuadric T`: it has no component along the hyperbolic pairs and has the norm of the last
frame vector `z`. -/
lemma orbitPoint_mem_lastVectorQuadric {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    orbitPoint 𝔰.top l ∈ lastVectorQuadric T := by
  have hz : Pi.single (𝔰.besselFrame 𝔰.top) 1 ∈ lastVectorQuadric T := by
    refine ⟨fun i hi ↦ Pi.single_eq_of_ne ?_ 1, by simp⟩
    rintro rfl
    simp at hi
  exact mulVec_mem_lastVectorQuadric (inv_mem hl) hz

namespace IntegralPlace.IsLargeLatticeData

/-- If the form `T` of shape `𝔰` has a large lattice datum `F`, the index set `𝔰.κ` of the basis
vectors outside the hyperbolic pairs and the last frame vector has at least two elements. -/
lemma two_le_card {F : PlaceData ι T (m + 1)} [_h : P.IsLargeLatticeData F] :
    2 ≤ Fintype.card 𝔰.κ := by
  have h_rank : Fintype.card 𝔰.κ + 1 = Fintype.card ι + 2 * (m + 1) + 2 := F.card_eq
  omega

/-- If `F` is a large lattice datum (`P.IsLargeLatticeData F`) and `R` is positive semidefinite,
then for every vector `e` the sum `∑ a b, R a b * fiberPairing Z (ω a) (ω b) e` is a nonnegative
real. -/
lemma sum_fiberPairing_nonneg {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) {j : Type}
    [Fintype j] [h : P.IsLargeLatticeData F] {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    (e : 𝔰.BesselIndex → A) : 0 ≤ ∑ a : j, ∑ b : j, R a b * fiberPairing Z (ω a) (ω b) e := by
  by_cases h_orbit : ∃ l ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e
  · -- At `l⁻¹ z` the sum is the integral over `besselH` of `headSumNormSq Z R ω (g * l) ≥ 0`.
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e := h_orbit
    have h_int (a b : j) : Integrable
        (fun g : T.G ↦ ⟪scaledOrbitalIntegral Z (ω a) (g * l),
          scaledOrbitalIntegral Z (ω b) (g * l)⟫_ℂ) F.measureH :=
      integrable_inner_scaledOrbitalIntegral Z (ω a) (ω b) hl
    simpa only [fiberPairing_orbitPoint Z _ _ hl] using
      sum_sum_mul_integral_nonneg (R := R) h_int fun g ↦ headSumNormSq_nonneg Z hR ω (g * l)
  · simp [fiberPairing, h_orbit]

/-- At a large lattice datum `F`, the fiber pairing, as a function on the orbit of the last frame
vector `z` under the floor group G^(ϱ), is invariant under the matrices of
`besselH ⊓ F.congruenceSubgroup`, the fixer of the hyperbolic pairs and `z` in the congruence
subgroup. -/
lemma fiberPairing_mulVec {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] {k : T.G} (hk : k ∈ besselH ⊓ F.congruenceSubgroup) {l : T.G}
    (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    fiberPairing Z p q ((k : GL 𝔰.BesselIndex A).val *ᵥ orbitPoint 𝔰.top l) =
      fiberPairing Z p q (orbitPoint 𝔰.top l) := by
  obtain ⟨hk_fix, -⟩ : k ∈ besselH ∧ k ∈ F.congruenceSubgroup := Subgroup.mem_inf.1 hk
  have hk' : k ∈ T.floorGroup 𝔰.ϱ := floorGroup_anti 𝔰.ϱ.le_succ hk_fix
  have h_point : (k : GL 𝔰.BesselIndex A).val *ᵥ orbitPoint 𝔰.top l =
      orbitPoint 𝔰.top (l * k⁻¹) := by
    rw [orbitPoint, orbitPoint, mulVec_mulVec, _root_.mul_inv_rev, inv_inv]
    rfl
  -- Substitute `k * y` for `y` in the scaled orbital integral; `k` commutes with the Weyl element.
  have h_corr (r : ℕ → Aˣ) (g : T.G) :
      scaledOrbitalIntegral Z r (g * (l * k⁻¹)) = scaledOrbitalIntegral Z r (g * l) := by
    let w : T.G := weylElem 𝔰.ϱ r
    unfold scaledOrbitalIntegral
    refine congrArg ((F.headDensity 𝔰.ϱ r 1).toReal • ·) (PiLp.ext fun i ↦ ?_)
    change ∫ y : T.G, Z.besselVector y i.1 * starRingEnd ℂ
          (Z.besselVector ((w * (g * (l * k⁻¹))⁻¹)⁻¹ * y) i.2) ∂F.groupMeasure =
      ∫ y : T.G, Z.besselVector y i.1 * starRingEnd ℂ
          (Z.besselVector ((w * (g * l)⁻¹)⁻¹ * y) i.2) ∂F.groupMeasure
    rw [← integral_mul_left_eq_self _ k]
    simp [w, mul_assoc, (weylElem_mul_left_comm hk').2, besselVector_mul_left Z hk]
  rw [h_point, fiberPairing_orbitPoint Z p q hl,
    fiberPairing_orbitPoint Z p q (mul_mem hl (inv_mem hk'))]
  simp only [h_corr]

/-- At a large lattice datum `F` there is a compact subset `C` of the floor group `T.floorGroup 𝔰.ϱ`
such that `fiberPairing Z p q e` vanishes unless `e` is in the image of `C` under
`orbitPoint 𝔰.top`. -/
lemma exists_isCompact_fiberPairing_support {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∃ C : Set T.G, IsCompact C ∧
      C ⊆ T.floorGroup 𝔰.ϱ ∧
      ∀ e : 𝔰.BesselIndex → A, fiberPairing Z p q e ≠ 0 → e ∈ orbitPoint 𝔰.top '' C := by
  obtain ⟨C, hC, h_supp⟩ : ∃ C : Set T.G, IsCompact C ∧
      ∀ l ∈ T.floorGroup 𝔰.ϱ, scaledOrbitalIntegral Z p l ≠ 0 → l ∈ C :=
    exists_isCompact_scaledOrbitalIntegral_support Z p
  refine ⟨C ∩ T.floorGroup 𝔰.ϱ, hC.inter_right (isClosed_of_entries_eq_one mem_floorGroup),
    inter_subset_right, fun e he ↦ ?_⟩
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e :=
    by_contra fun h_off ↦ he (dite_eq_right h_off)
  -- Some `k * l` with `k` in `besselH` has a nonzero scaled orbital integral; its point is the
  -- same.
  obtain ⟨k, hk, h_ne⟩ : ∃ k ∈ T.besselH, scaledOrbitalIntegral Z p (k * l) ≠ 0 := by
    by_contra! h_zero
    refine he ((fiberPairing_orbitPoint Z p q hl).trans (integral_eq_zero_of_ae ?_))
    filter_upwards [F.ae_measureH_mem_besselH] with k hk
    simp [h_zero k hk]
  obtain ⟨hk_tri, hk_floor⟩ : k ∈ partialUnitriangularGroup 𝔰.n ∧ k ∈ T.floorGroup 𝔰.ϱ :=
    partialUnitriangularGroup_inf_floorGroup_last.ge hk
  have hkl : k * l ∈ T.floorGroup 𝔰.ϱ := mul_mem hk_floor hl
  have k_fix : orbitPoint 𝔰.top k = Pi.single (𝔰.besselFrame 𝔰.top) 1 :=
    (mem_partialUnitriangularGroup_succ_iff hk_floor).1 hk_tri
  refine ⟨k * l, ⟨h_supp _ hkl h_ne, hkl⟩, ?_⟩
  calc orbitPoint 𝔰.top (k * l)
    _ = ((l⁻¹ : T.G) : GL 𝔰.BesselIndex A).val *ᵥ orbitPoint 𝔰.top k := by
      rw [orbitPoint, orbitPoint, mulVec_mulVec, _root_.mul_inv_rev]
      rfl
    _ = orbitPoint 𝔰.top l := by rw [k_fix, orbitPoint]

/-- Let the form `T` have a large lattice datum `F`, let the units of `A` be open, and let `z` be
the last frame vector. The map `l ↦ orbitPoint 𝔰.top l = l⁻¹ z` has local sections on
`lastVectorQuadric T`, the vectors without components in the hyperbolic planes that have the norm of
`z`. For `l` in `T.floorGroup 𝔰.ϱ`, there is a map `σ` tending to `1` at `l⁻¹ z`. Every point `x` of
the quadric near `l⁻¹ z` then has `σ x` in `T.floorGroup 𝔰.ϱ` and
`orbitPoint 𝔰.top (l * σ x) = x`. -/
lemma exists_section_orbitPoint {F : PlaceData ι T (m + 1)} [h : P.IsLargeLatticeData F]
    [IsOpenUnits A] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ∃ σ : (𝔰.BesselIndex → A) → T.G, Tendsto σ (nhds (orbitPoint 𝔰.top l)) (nhds 1) ∧
      ∀ᶠ x : 𝔰.BesselIndex → A in nhds (orbitPoint 𝔰.top l), x ∈ lastVectorQuadric T →
        σ x ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top (l * σ x) = x := by
  -- Conjugate by `l` the Eichler map that takes `l x` to `z`.
  obtain ⟨u, hu_dual, hu_last⟩ : ∃ u : 𝔰.BesselIndex → A,
      star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 ∧ u (𝔰.besselFrame 𝔰.top) = 0 :=
    h.exists_isotropic
  have h_open : Topology.IsOpenEmbedding (Units.val : Aˣ → A) :=
    IsOpenUnits.isOpenEmbedding_unitsVal
  let z : 𝔰.BesselIndex → A := Pi.single (𝔰.besselFrame 𝔰.top) 1
  have h_move : Tendsto (fun x : 𝔰.BesselIndex → A ↦ (l : GL 𝔰.BesselIndex A).val *ᵥ x)
      (nhds (orbitPoint 𝔰.top l)) (nhds z) :=
    Continuous.tendsto' (by fun_prop) _ _ (orbitPoint_eq_iff.1 rfl)
  have h_inv : ContinuousAt Ring.inverse (z (𝔰.besselFrame 𝔰.top)) := by
    have hz_one : z (𝔰.besselFrame 𝔰.top) = (1 : Aˣ) := Pi.single_eq_same _ _
    have h_units : Continuous fun a : Aˣ ↦ Ring.inverse (a : A) :=
      Units.continuous_coe_inv.congr (by simp)
    rw [hz_one]
    exact h_open.continuousAt_iff.1 h_units.continuousAt
  have h_eichler : Tendsto (topEichler hu_dual hu_last) (nhds z) (nhds 1) := by
    rw [← topEichler_single hu_dual hu_last]
    exact continuousAt_topEichler hu_dual hu_last h_inv
  have h_unit : ∀ᶠ e in nhds z, IsUnit (e (𝔰.besselFrame 𝔰.top)) :=
    (h_open.isOpen_range.preimage (by fun_prop)).mem_nhds ⟨1, by simp [z]⟩
  refine ⟨fun x : 𝔰.BesselIndex → A ↦
    l⁻¹ * topEichler hu_dual hu_last ((l : GL 𝔰.BesselIndex A).val *ᵥ x) * l, ?_, ?_⟩
  · simpa using ((h_eichler.comp h_move).const_mul l⁻¹).mul_const l
  · filter_upwards [h_move.eventually h_unit] with x hx_unit hx
    let e : 𝔰.BesselIndex → A := (l : GL 𝔰.BesselIndex A).val *ᵥ x
    obtain ⟨h_floor, h_norm⟩ : (∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) ∧
        star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z := mulVec_mem_lastVectorQuadric hl hx
    refine ⟨mul_mem (mul_mem (inv_mem hl) (topEichler_mem_floorGroup _ _ h_floor)) hl, ?_⟩
    -- The Eichler map of `e = l x` sends `e` to `z`.
    have h_sends : (topEichler hu_dual hu_last e : GL 𝔰.BesselIndex A).val *ᵥ e = z :=
      orbitPoint_eq_iff.1 (orbitPoint_topEichler hu_dual hu_last h_norm hx_unit)
    rw [orbitPoint_eq_iff]
    simpa [e, z, mul_assoc, ← mulVec_mulVec] using h_sends

/-- At a large lattice datum `F`, the fiber pairing `fiberPairing Z p q` is locally constant along
the last vector quadric `lastVectorQuadric T` at the points `orbitPoint 𝔰.top l = l⁻¹ z`, for `l` in
the floor group `T.floorGroup 𝔰.ϱ` and `z` the last frame vector. Near such a point it takes the
same value at every point of the quadric. -/
lemma eventually_fiberPairing_eq {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] [IsOpenUnits A] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ∀ᶠ x : 𝔰.BesselIndex → A in nhds (orbitPoint 𝔰.top l), x ∈ lastVectorQuadric T →
      fiberPairing Z p q x = fiberPairing Z p q (orbitPoint 𝔰.top l) := by
  obtain ⟨σ, σ_tendsto, σ_spec⟩ : ∃ σ : (𝔰.BesselIndex → A) → T.G,
      Tendsto σ (nhds (orbitPoint 𝔰.top l)) (nhds 1) ∧
      ∀ᶠ x : 𝔰.BesselIndex → A in nhds (orbitPoint 𝔰.top l), x ∈ lastVectorQuadric T →
        σ x ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top (l * σ x) = x :=
    h.exists_section_orbitPoint hl
  -- The scaled orbital integrals do not see `σ x` when it is near `1`.
  have h_near (r : ℕ → Aˣ) : ∀ᶠ x in nhds (orbitPoint 𝔰.top l), σ x ∈ T.floorGroup 𝔰.ϱ →
      ∀ g ∈ T.floorGroup 𝔰.ϱ, scaledOrbitalIntegral Z r (g * σ x) = scaledOrbitalIntegral Z r g :=
    σ_tendsto (eventually_scaledOrbitalIntegral_mul_eq_self Z r).curry_nhds.self_of_nhds
  filter_upwards [σ_spec, h_near p, h_near q] with x hσ hp hq hx
  obtain ⟨σ_mem, h_point⟩ : σ x ∈ T.floorGroup 𝔰.ϱ ∧ orbitPoint 𝔰.top (l * σ x) = x := hσ hx
  rw [← h_point, fiberPairing_orbitPoint Z p q hl, fiberPairing_orbitPoint Z p q (mul_mem hl σ_mem)]
  refine integral_congr_ae (F.ae_measureH_mem_besselH.mono fun k hk ↦ ?_)
  have hkl : k * l ∈ T.floorGroup 𝔰.ϱ := mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hk) hl
  have hp_eq : scaledOrbitalIntegral Z p (k * (l * σ x)) = scaledOrbitalIntegral Z p (k * l) := by
    rw [← mul_assoc, hp σ_mem _ hkl]
  have hq_eq : scaledOrbitalIntegral Z q (k * (l * σ x)) = scaledOrbitalIntegral Z q (k * l) := by
    rw [← mul_assoc, hq σ_mem _ hkl]
  simp only [hp_eq, hq_eq]

/-- At a large lattice datum `F`, the fiber pairing agrees on the last vector quadric with a
function `Φ` of compact support that is invariant under small translations and under
`besselH ⊓ F.congruenceSubgroup`, the fixer of the hyperbolic pairs and the last frame vector in the
congruence subgroup. -/
lemma exists_step_function_eqOn_fiberPairing {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] [IsOpenUnits A] :
    ∃ Φ : (𝔰.BesselIndex → A) → ℂ,
      HasCompactSupport Φ ∧
      (∀ᶠ v : 𝔰.BesselIndex → A in nhds 0, ∀ x : 𝔰.BesselIndex → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → A,
        Φ ((k : GL 𝔰.BesselIndex A).val *ᵥ x) = Φ x) ∧
      ∀ e ∈ lastVectorQuadric T, Φ e = fiberPairing Z p q e := by
  obtain ⟨C, hC, hC_floor, h_supp⟩ : ∃ C : Set T.G, IsCompact C ∧ C ⊆ T.floorGroup 𝔰.ϱ ∧
      ∀ e : 𝔰.BesselIndex → A, fiberPairing Z p q e ≠ 0 → e ∈ orbitPoint 𝔰.top '' C :=
    exists_isCompact_fiberPairing_support Z p q
  have h_integral : besselH ⊓ F.congruenceSubgroup ≤ (intGL 𝔰.BesselIndex P.integers).subgroupOf
    T.G := by
    intro k hk
    obtain ⟨-, h_int, -⟩ : k ∈ besselH ∧ (k : GL 𝔰.BesselIndex A) ∈ intGL 𝔰.BesselIndex P.integers ∧
        IsIntMatrix P.integers (F.levelUnit⁻¹ • ((k : GL 𝔰.BesselIndex A).val - 1)) :=
      Subgroup.mem_inf.1 hk
    exact h_int
  refine exists_step_function_extension h_integral (hC.image (continuous_orbitPoint (b := 𝔰.top)))
    ?_ ?_ ?_
  · -- the support lies in the image of `C`, which is on the quadric
    intro x hx
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ C, orbitPoint 𝔰.top l = x := h_supp x hx
    exact ⟨mem_image_of_mem _ hl, orbitPoint_mem_lastVectorQuadric (hC_floor hl)⟩
  · intro k hk x hx
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ C, orbitPoint 𝔰.top l = x := h_supp x hx
    exact fiberPairing_mulVec Z p q hk (hC_floor hl)
  · rintro _ ⟨l, hl, rfl⟩
    exact eventually_fiberPairing_eq Z p q (hC_floor hl)

end IntegralPlace.IsLargeLatticeData

end FiberPairing

section TopDensity

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {j : Type} [Fintype j] {N : A}

variable {π : Aˣ} [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]

namespace IntegralPlace.IsLargeLatticeData

/-- Let `π` be a unit with `π * star π = N`, and let `F` be a large lattice datum of the lattice
form `latticeMiddleGram 𝔰 N`, whose last frame vector `z` has norm `-N`. Then the density
`lastEntryDensity π Z p q` is continuous as a function of the pair `(p, q)`. -/
lemma continuous_lastEntryDensity {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N) :
    Continuous (lastEntryDensity π Z).uncurry := by
  classical
  -- Near `(p, q)` the fiber pairing does not change, and its step function `Φ` does not see the
  -- change of the last entry. What moves is the sphere; the fiber measures are weakly continuous.
  refine continuous_iff_continuousAt.2 fun (p, q) ↦ ?_
  obtain ⟨Φ, Φ_supp, Φ_unif, -, Φ_eq⟩ : ∃ Φ : (𝔰.BesselIndex → A) → ℂ, HasCompactSupport Φ ∧
      (∀ᶠ v : 𝔰.BesselIndex → A in nhds 0, ∀ x : 𝔰.BesselIndex → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → A,
        Φ ((k : GL 𝔰.BesselIndex A).val *ᵥ x) = Φ x) ∧
      ∀ e ∈ lastVectorQuadric (latticeMiddleGram 𝔰 N), Φ e = fiberPairing Z p q e :=
    exists_step_function_eqOn_fiberPairing Z p q
  have Φ_cont : Continuous Φ := (isLocallyConstant_of_eventually_add Φ_unif).continuous
  have h_emb : Topology.IsClosedEmbedding
      (vectorOfLastEntry π (p 𝔰.ϱ) : (𝔰.κ → A) → 𝔰.BesselIndex → A) :=
    isClosedEmbedding_vectorOfLastEntry
  have h_weak : Continuous fun b ↦ ∫ x, Φ (vectorOfLastEntry π (p 𝔰.ϱ) x) ∂P.normFiberMeasure 𝔰.κ
    b :=
    (isDisintegration_normFiberMeasure h.two_le_card).continuous_integral
      (Φ_cont.comp h_emb.continuous)
      (Φ_supp.comp_isClosedEmbedding h_emb)
  have h_level : Continuous fun z : (ℕ → Aˣ) × (ℕ → Aˣ) ↦ lastEntrySphereIndex π (z.1 𝔰.ϱ : A) := by
    fun_prop
  refine ((h_weak.comp h_level).const_mul ((P.modulus π)⁻¹.toReal : ℂ)).continuousAt.congr ?_
  have h_corr (r : ℕ → Aˣ) : ∀ᶠ r' in nhds r, ∀ l ∈ (latticeMiddleGram 𝔰 N).floorGroup 𝔰.ϱ,
      scaledOrbitalIntegral Z r' l = scaledOrbitalIntegral Z r l := by
    filter_upwards [(Continuous.prodMk_left 1).continuousAt
      (eventually_scaledOrbitalIntegral_mul_eq_self Z r)]
      with r' h_eq l hl
    simpa only [mul_one] using h_eq (one_mem _) l hl
  have h_shift : Tendsto (fun z : (ℕ → Aˣ) × (ℕ → Aˣ) ↦
      vectorOfLastEntry π ((z.1 𝔰.ϱ : A) - p 𝔰.ϱ) (0 : 𝔰.κ → A)) (nhds (p, q)) (nhds 0) :=
    Continuous.tendsto' (by fun_prop) (p, q) 0 (by simp [vectorOfLastEntry, ← Pi.zero_def])
  filter_upwards [prod_mem_nhds (h_corr p) (h_corr q), h_shift.eventually Φ_unif]
    with z ⟨hp, hq⟩ hΦ
  -- `z` is a pair of heads near `(p, q)`; the density at `z` is the integral of `Φ` on its sphere
  have h_pairing (e : 𝔰.BesselIndex → A) : fiberPairing Z z.1 z.2 e = fiberPairing Z p q e := by
    by_cases h_orbit : ∃ l ∈ (latticeMiddleGram 𝔰 N).floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e
    · obtain ⟨l, hl, rfl⟩ : ∃ l ∈ (latticeMiddleGram 𝔰 N).floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e :=
        h_orbit
      rw [fiberPairing_orbitPoint Z z.1 z.2 hl, fiberPairing_orbitPoint Z p q hl]
      refine integral_congr_ae (F.ae_measureH_mem_besselH.mono fun k hk ↦ ?_)
      have hkl : k * l ∈ floorGroup 𝔰.ϱ := mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hk) hl
      simp only [hp _ hkl, hq _ hkl]
    · simp [fiberPairing, h_orbit]
  have h_add (x : 𝔰.κ → A) :
      vectorOfLastEntry π (p 𝔰.ϱ) x + vectorOfLastEntry π ((z.1 𝔰.ϱ : A) - p 𝔰.ϱ) (0 : 𝔰.κ → A) =
        vectorOfLastEntry π (z.1 𝔰.ϱ) x := by
    rw [vectorOfLastEntry, vectorOfLastEntry, vectorOfLastEntry, ← mulVec_add]
    congr 1
    simp [funext_iff, mul_sub]
  change (P.modulus π)⁻¹.toReal * ∫ x, Φ (vectorOfLastEntry π (p 𝔰.ϱ) x)
      ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π (z.1 𝔰.ϱ : A)) = lastEntryDensity π Z z.1 z.2
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [ae_vectorOfLastEntry_mem_lastVectorQuadric hN h.two_le_card _] with x hx
  rw [h_pairing, ← Φ_eq _ hx, ← h_add, hΦ]

/-- Let `π * star π = N`, and let `F` be a large lattice datum of `latticeMiddleGram 𝔰 N`. The fiber
pairing at `vectorOfLastEntry π t x = x - N⁻¹ t z` is integrable in `x` for
`P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)`, the fiber measure `dx / d⟨x, x⟩` of the sphere
`x* x = t t̄ / N - N`. -/
lemma integrable_fiberPairing_vectorOfLastEntry {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] [IsOpenUnits A]
    (hN : π * star ↑π = N) (t : A) :
    Integrable (fun x : 𝔰.κ → A ↦ fiberPairing Z p q (vectorOfLastEntry π t x))
      (P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)) := by
  -- On the sphere the pairing agrees with a continuous function of compact support.
  let μ : Measure (𝔰.κ → A) := P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)
  have : IsFiniteMeasureOnCompacts μ :=
    (isDisintegration_normFiberMeasure h.two_le_card).isFiniteMeasureOnCompacts _
  have h_emb : Topology.IsClosedEmbedding (vectorOfLastEntry π t : (𝔰.κ → A) → 𝔰.BesselIndex → A) :=
    isClosedEmbedding_vectorOfLastEntry
  obtain ⟨Φ, Φ_supp, Φ_unif, -, Φ_eq⟩ : ∃ Φ : (𝔰.BesselIndex → A) → ℂ, HasCompactSupport Φ ∧
      (∀ᶠ v : 𝔰.BesselIndex → A in nhds 0, ∀ x : 𝔰.BesselIndex → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ besselH ⊓ F.congruenceSubgroup, ∀ x : 𝔰.BesselIndex → A,
        Φ ((k : GL 𝔰.BesselIndex A).val *ᵥ x) = Φ x) ∧
      ∀ e ∈ lastVectorQuadric (latticeMiddleGram 𝔰 N), Φ e = fiberPairing Z p q e :=
    exists_step_function_eqOn_fiberPairing Z p q
  have Φ_cont : Continuous Φ := (isLocallyConstant_of_eventually_add Φ_unif).continuous
  have Φ_int : Integrable (Φ ∘ vectorOfLastEntry π t) μ :=
    (Φ_cont.comp h_emb.continuous).integrable_of_hasCompactSupport
      (Φ_supp.comp_isClosedEmbedding h_emb)
  exact Φ_int.congr ((ae_vectorOfLastEntry_mem_lastVectorQuadric hN h.two_le_card _).mono fun _ ↦
    Φ_eq _)

/-- For heads `ω a` with a common last entry `t`, the sum of the densities against a matrix `R` is
`(modulus π)⁻¹` times the sum against `R` of the integrals of the fiber pairings over the sphere of
`t`. -/
lemma _root_.GRHReadable.New.Floors.PlaceData.sum_lastEntryDensity_eq
    {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) (R : Matrix j j ℂ) (ω : j → ℕ → Aˣ)
    {t : Aˣ} (ht : ∀ a : j, ω a 𝔰.ϱ = t) :
    ∑ a : j, ∑ b : j, R a b * lastEntryDensity π Z (ω a) (ω b) =
      (P.modulus π)⁻¹.toReal * ∑ a : j, ∑ b : j, R a b * ∫ x : 𝔰.κ → A,
        fiberPairing Z (ω a) (ω b) (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
          (lastEntrySphereIndex π t) := by
  simp only [lastEntryDensity, ht, mul_sum, mul_left_comm (R _ _)]

/-- Let `π * star π = N`, and let `F` be a large lattice datum of `latticeMiddleGram 𝔰 N`. Suppose
the heads `ω a` have a common last entry `ω a 𝔰.ϱ = t`, and `R` is a positive semidefinite matrix.
Then the sum `∑ a, ∑ b, R a b * lastEntryDensity π Z (ω a) (ω b)` is a nonnegative real. -/
lemma sum_lastEntryDensity_nonneg {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)}
    (Z : F.IntermediateGroup) [h : P.IsLargeLatticeData F] [IsOpenUnits A] (hN : π * star ↑π = N)
    {R : Matrix j j ℂ} (hR : R.PosSemidef) (ω : j → ℕ → Aˣ)
    {t : Aˣ} (ht : ∀ a : j, ω a 𝔰.ϱ = t) :
    0 ≤ ∑ a : j, ∑ b : j, R a b * lastEntryDensity π Z (ω a) (ω b) := by
  have h_sphere : 0 ≤ ∑ a : j, ∑ b : j, R a b * ∫ x : 𝔰.κ → A,
      fiberPairing Z (ω a) (ω b) (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
        (lastEntrySphereIndex π t) :=
    sum_sum_mul_integral_nonneg (fun a b ↦
      integrable_fiberPairing_vectorOfLastEntry Z (ω a) (ω b) hN t)
      fun x ↦ sum_fiberPairing_nonneg Z hR ω (vectorOfLastEntry π t x)
  rw [sum_lastEntryDensity_eq Z R ω ht]
  exact mul_nonneg (Complex.zero_le_real.2 toReal_nonneg) h_sphere

end IntegralPlace.IsLargeLatticeData

end TopDensity

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.GlobalSieve
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.isHaarMeasure_groupMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One-sided Poisson summation, sums over frequencies, and the sieve over all places

The sieve over the infinite places of the CM field `E` and a finite set `T` of finite places, which
bounds the main term.

* `New.Filling.charOnPlaces`, `New.Filling.globalChar`: the character of the product of the
  completions at `T`, and its product with the characters at the infinite places.
* `New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le`: one-sided Poisson summation over the
  infinite places and `T`, at rational points integral off `T`.
* `New.Filling.entryDensity`, `New.Filling.densitySum`: the sum of densities at a common next entry,
  and the sums of densities in which the first `i` entries are summed over `A`.
* `New.Filling.densitySum_succ_le_mul_densitySum_add`: each sum of densities is bounded by the one
  before plus an error, up to the constant of Poisson summation (`New.Filling.poissonConst`).
* `New.Filling.densitySum_le`: the bound after all entries are removed in turn.
* `New.Filling.sieve`: the sieve for the product of one system for each infinite place and one
  system at `T`, read at rational points (`New.Filling.ratPoint`).

Conventions: `𝔰.k` and `𝔰.n = 𝔰.ϱ + 1` are parameters of the shape `𝔰`; in
`New.Filling.frequency_term_le` and `New.Filling.sum_frequencies_le`, `k` is any natural number.
`Φ v` is the chosen embedding of `E` at the infinite place `v`.

Notions from other files:
* `New.Filling`: the data `S`, among them the size parameter `b = S.b`, the level `M = S.M`, the
  prime `N = S.N` and a generator `ϖ = S.deltaE` of the different of `E`.
* `New.Filling.IsAdmissible`: the standing hypotheses on `S`, among them `1 ≤ |S.realM v| ≤ b ^ 23`
  and `N ≤ b ^ (60 n)`.
* `New.ψf E`, written `ψ_f`: the character of the finite adeles with `ψ_f(x) = exp (2πi Tr a)` for
  any `a ∈ E` with `x - a` integral. `New.stdAddChar E` is the standard character of the adeles, and
  `New.Filling.selfDualChar` is `x ↦ ψ_f(-x / ϖ)`.
* `New.LocProd T`: the product of the completions at `T`, with integers `New.SemilocalField.O`;
  `New.evalPlaces T` and `New.ratToPlaces T` map the finite adeles and `E` to it.
* `New.integralOff T`, `New.Filling.ratIntegralOff T`: the finite adeles and the elements of `E`
  (the `T`-integers) that are integral at every finite place outside `T`.
* `New.genIndex a`, `New.denomIndex O a`: the generalised index `[O : a O]` and the denominator
  `[O : O ∩ a⁻¹ O]`.
* `New.SieveSystem`: the axioms of the sieve for a family of forms `J i` on pairs of heads, at a
  place or a product of places.

## Relation to the literature

A system of positive kernels, of one kind at archimedean and finite places, has each kernel the
integral of the next over a common last entry. Systems multiply over places, and one-sided Poisson
summation, entry by entry, bounds the sum over rational points by the mass times a factor near 1, up
to the constants of summation and a small error, as the main term of the second moment requires.
Inductive Fourier transforms of Kloosterman integrals and spectral large sieves losing a constant or
X^ε are known in the literature. Related work: Jacquet, Smooth transfer of Kloosterman integrals,
2003; Jacquet, Kloosterman identities over a quadratic extension, 2004; Blomer–Buttcane, Global
decomposition of GL(3) Kloosterman sums and the spectral large sieve, 2015; Deshouillers–Iwaniec,
Kloosterman sums and Fourier coefficients of cusp forms, 1982.
-/

namespace New.Filling

open _root_.NumberField _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Real _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.GRHReadable.New.SemilocalField _root_.Complex

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape} (S : Filling E 𝔰)
  (T : Finset (FinPlace E)) [T.StarStable]

section

omit [WeilData E]

/-- The product of the absolute values of the numbers `κ_v = M Φ v ϖ / (2πi)` over the infinite
places is `(M rd / (2π)) ^ f`, because `ϖ` generates the different. Here `rd` is the root
discriminant of `E`, and `f` is the number of infinite places. -/
lemma prod_abs_realM : ∏ v : InfinitePlace E, |S.realM v| =
    (S.M * rootDiscr E / (2 * π)) ^ numInfPlaces E := by
  -- The square of `∏ ‖Φ v ϖ‖` is the norm of the different, that is `|discr E| = rd ^ (2 f)`.
  have h_absNorm : Ideal.absNorm (Ideal.span {S.deltaE}) = (discr E).natAbs := by
    rw [← S.span_deltaE, absNorm_differentIdeal E]
  have h_norm : |(Algebra.norm ℚ S.deltaE.val : ℝ)| = |(discr E : ℝ)| := by
    simpa [← Algebra.coe_norm_int] using congrArg (Nat.cast : ℕ → ℝ) h_absNorm
  have h_varpi : ∏ v : InfinitePlace E, v S.deltaE.val = rootDiscr E ^ numInfPlaces E := by
    rw [← sq_eq_sq₀ (by positivity) (pow_pos (rootDiscr_pos E) _).le,
      ← abs_discr_eq_rootDiscr_pow, ← h_norm]
    simpa [prod_pow] using InfinitePlace.prod_eq_abs_norm S.deltaE.val
  simp only [abs_realM_eq, ← InfinitePlace.apply, mk_Φ, Finset.prod_div_distrib,
    prod_mul_distrib, prod_const, card_univ, h_varpi, div_pow, mul_pow]

end

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Terms
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.isHaarMeasure_groupMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Near terms in the filling theorem: frames, cell ranks, nearness and integrality

The terms `γ` of the count in the filling theorem are rational elements of the unitary group.
The data are `S : New.Filling E 𝔰` for a shape `𝔰`, with the size hypotheses
`New.Filling.IsAdmissible`, which compare all constants with powers of the large parameter `b`.
For the frame `(e₁, …, e_ϱ, z)`, `New.frameImage γ` is the matrix of its image under `γ`, and
`S.frameProducts γ` is the Gram matrix of the frame against its image, with leading minors
`New.leadingMinor`. This file describes how the flags of the frame and of its image under `γ` meet,
defines the cell rank and nearness of `γ`, proves a norm identity for `S.termDisc γ`, bounds the
Gram entries of near terms by powers of `S.b`, and shows that the Gram entries of terms are
algebraic integers.

## Main definitions and results

* `New.Filling.CharsAgree`, `New.PairOccursAt`, `New.Filling.HasCellRank`: the terms that respect
  the unipotent character, the vectors common to the two flags of a term, and its cell rank.
* `New.Filling.IsNear`: `γ` is near if some boxed point `y` (`New.Filling.boxedPoints`) has `γ⁻¹ y`
  boxed.
* `New.Filling.norm_sq_middle_part_eq`, `New.Filling.map_termDisc_eq_norm`: a norm identity, which
  makes `S.termDisc γ` real and nonnegative at every infinite place. So `S.termDisc γ` is totally
  positive or zero (`New.Filling.termDisc_pos_or_eq_zero`).
* `New.Filling.IsNear.norm_frameProducts_le`, `New.Filling.IsNear.norm_map_leadingMinor_sq_le`: for
  a near term, the Gram entries and the leading minors are bounded by powers of the size parameter
  `S.b`.

Notions from other files:
* `New.Filling.G`: for a commutative ring R with involution, the unitary group over R of ϱ
  hyperbolic pairs and the middle Gram matrix diag(1, …, 1, −N) on X₀ ⊕ Ez, in the basis e₁, …, e_ϱ;
  x_i (i in κ), z; e*₁, …, e*_ϱ.
* `New.Filling.termDisc`: 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|², with D_l the leading minors of
  `New.Filling.frameProducts γ`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselU0`: the Bessel unipotent group 𝖴 of isometries
  that are block upper unitriangular and trivial on the middle block, and its elements that fix each
  vector of the frame.
* `New.Filling.mainSecondMoment`, `New.Filling.identitySecondMoment`: the numbers
  sourceDim² / (besselDegree · mass), with the mass of the genus of the standard lattice, and
  sourceDim times the order of the reduced image of the Bessel subgroup `besselS`.
-/

noncomputable section

namespace New.Filling

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Real _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.Complex _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G}
  {E : Type} [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c c' : S.Classes}
  {r : S.ResidueGL} {x y : Fin (𝔰.ϱ + 1) → E}

/-! ### Frames and the Bessel subgroup -/

/-! ### Vectors shared by two frames and the norm identity -/

/-! ### Passing to the infinite and the finite places; the Bessel group; sizes of constants -/

lemma two_le_M : 2 ≤ S.M := by simp [two_le_iff, Nat.Prime.ne_one, Nat.Prime.ne_zero]

lemma two_le_b : 2 ≤ S.b := by linarith [S.thousand_le_b]

lemma identitySecondMoment_nonneg : 0 ≤ S.identitySecondMoment := by simp [identitySecondMoment]

lemma mainSecondMoment_nonneg : 0 ≤ S.mainSecondMoment :=
  div_nonneg (sq_nonneg _) (mul_pos S.besselDegree_pos (mass_pos ..)).le

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.SiegelTopBound
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData end GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Siegel's formula as an upper bound, and domination of class sums by the density at the last entry

Finite-place estimate of the filling theorem: global sums are bounded by integrals over the product
of the completions at a finite set `T` of places, stable under conjugation.

* `New.Filling.adelicFrequency`, `New.Filling.localFrequency`: passage between skew-adjoint
  frequencies at `T` and self-adjoint finite adeles, through multiplication by `-ϖ⁻¹` and `-ϖ`,
  where `ϖ = S.deltaE` generates the different.
* `New.Filling.normDensity_indicator_eq_mul`: the density of a test function that is `Ψ` at `T` and
  the indicator of the lattice off `T` splits into an integral of Gauss sums of the lattice and the
  density of `Ψ` at `T`.
* `New.Filling.IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure`: this density is
  at most `1 + b⁻⁶` times the volume of the lattice times the integral of `Ψ` over the sphere of `β`
  at `T`.
* `New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere`: Siegel's formula bounds the sum of a
  step function over rational points with last entry `t` by a constant times its integral over the
  sphere of `t`.
* `New.Filling.IsFillingData.exists_step_sum_fiberPairing`: for any matrix `R`, the positive part of
  the real part of the sum of the fiber pairings against `R` is, on the top quadric, the restriction
  of a compactly supported invariant step function.
* `New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`: the squared
  norms of class sums with one last entry `t` are bounded by `(1 + b⁻⁶) * S.scaledSiegelConst` times
  archimedean densities and densities at `T`, divided by the normalized mass.

The `IsFillingData` results assume `S` admissible, `S.ideleM⁻¹` integral off `T` and `F` filling
data. Conventions: `Φ v` is the embedding of the CM type at `v`. The last entry of `γ` is the
product of the last frame vector with its image under `γ`.

Notions from other files:
* `New.Floors.IntegralPlace`: A structure on `LocProd T`, the product of the completions at `T`: an
  open compact self-dual subring `R` of volume one, a character `ψ`, a trace-one element `τ`, a skew
  unit and the modulus `modulus`.
* `New.Filling.IsAdmissible`: The standing hypotheses: `sourceLevel` is the preimage of K(M),
  `reduction` is onto, and size inequalities hold between b and ϖ, κ_v, N, `besselDegree`, the
  second moments, the number of Bessel coordinates, an index and the mass.
* `New.Filling.latticeStabilizer`: The group `K` of integral points of the finite adelic unitary
  group; `New.Floors.PlaceData.congruenceSubgroup` is the group `K(M)` at `T`, the kernel of
  reduction modulo `M`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling


open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.GRHReadable.NNReal _root_.NNReal _root_.Fintype _root_.Filter _root_.Topology _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.OpenAddSubgroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Complex _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData _root_.ComplexOrder

section

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable]

lemma piNAt_mul_star : S.piNAt T * star (S.piNAt T).1 = (S.N : LocProd T) := by
  simpa [star_evalPlaces] using congrArg (evalPlaces T) S.piN_mul_star

end

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.FiniteSieveSystem
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData end GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The sieve system at the finite places

The finite half of the input of the sieve `New.Filling.sieve`.

* `New.Filling.IsFillingData.exists_intermediateGroup_sieveSystem`: read the completions at a finite
  set `T` of places as one ring `LocProd T`. There is a subgroup `Z` of the unitary group over it
  that contains the components at `T` of the integral elements fixing given vectors at a set `Sg` of
  chosen places, and for which the forms `New.Floors.PlaceData.floorForm` and the density
  `New.Floors.PlaceData.lastEntryDensity`, divided by `Z.massRatio`, satisfy `New.SieveSystem`.

The subgroup is that of `New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le`,
which bounds the form of floor `0`: it saves the power `b ^ (6 * 𝔰.k)` of the base `b` of the
filling for each place in a given set `Sg` of chosen places.

Notions from other files:
* `New.Filling.IsAdmissible`: the standing hypotheses on the level and the sizes of a filling `S`.
* `New.Filling.IsFillingData`: `F` is a large lattice datum over `LocProd T`, its modulus
  `g = F.levelUnit` is the component at `T` of `S.ideleM` (the product `S.M` of the two level primes
  as a finite idele), and the character is that of `S` at `T`.
* `New.Floors.PlaceData.massIntegral`: `ϰ(Z) = ∫ |∫_Z phase(y x y⁻¹) dy| ^ 2 dx`.
* `New.Floors.PlaceData.IntermediateGroup.massRatio`: `vol(Z) vol(K(g)) / unipotentMass ^ 2`, where
  `vol` is `New.Floors.PlaceData.groupMeasure` and `Z` lies between `K(g)` and the integral points.
* `New.SieveSystem`: the recursion, positivity, continuity and bounds that the sieve asks of a
  family of forms at a place.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `F` be a filling datum on the unitary group over the completions at `T`, and let `Z` lie
between its congruence subgroup and the integral points. Let `S.piNAt T` be the component at `T` of
the idele `π_N` with `π π̄ = N`, where `N = S.N` is the split rational prime of `S`. For sequences
of units `p`, `q`, the density `F.lastEntryDensity (S.piNAt T) Z p q` integrates the pairing of the
scaled orbital integrals of `p` and `q` over the vectors of the top quadric with last entry `p ϱ`.
On finitely many sequences `a i` with the same entry `t` at position `ϱ = 𝔰.ϱ`, the number of
hyperbolic planes, it is a positive semidefinite matrix. -/
lemma IsFillingData.posSemidef_lastEntryDensity {E : Type} {𝔰 : Shape} [Field E] [CMType E]
    [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
    {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Z : F.IntermediateGroup) {κ : Type} [Fintype κ]
    (a : κ → ℕ → (LocProd T)ˣ) (t : (LocProd T)ˣ) (ha : ∀ i : κ, a i 𝔰.ϱ = t) :
    (Matrix.of fun i j : κ ↦ F.lastEntryDensity (S.piNAt T) Z (a i) (a j)).PosSemidef := by
  classical
  refine ⟨.ext fun i j ↦ ?_, fun x ↦ ?_⟩
  · -- the pairing is Hermitian
    simp [lastEntryDensity, fiberPairing, ← integral_conj, apply_dite, ha]
  · -- the quadratic form of `x` is the integral of a nonnegative function
    have h_nonneg : 0 ≤ ∑ i : κ, ∑ j : κ,
        Matrix.vecMulVec (star ⇑x) ⇑x i j * F.lastEntryDensity (S.piNAt T) Z (a i) (a j) :=
      sum_lastEntryDensity_nonneg Z piNAt_mul_star (Matrix.posSemidef_vecMulVec_star_self x) a ha
    simpa [x.sum_fintype, Matrix.vecMulVec_apply, mul_right_comm] using h_nonneg

/-- Let `F` be a filling datum of admissible data `S` on the unitary group over `LocProd T`, the
product of the completions at the finite places `T`. Its modulus `g = F.levelUnit` is the component
at `T` of `S.ideleM`, the product `M = S.M` of the two level primes as a finite idele; let
`S.ideleM⁻¹` be integral off `T`. Let `Sg` be a set of chosen places above the first level prime and
`d w` a nonzero vector of the span of the frame modulo `w` or its conjugate. There is a subgroup `Z`
between the congruence subgroup `K(g)` and the integral points such that (a) `Z` contains the
component at `T` of each integral adelic element whose reduction lies in `S.fixer Sg d`, that is,
fixes `d w` for all `w ∈ Sg`; (b) the forms `J j p q` in two sequences of units, given by the
orbital integral `F.floorForm j` for `j ≤ ϱ` (the number of hyperbolic planes) and by the density
`F.lastEntryDensity` at the prime `S.piNAt T` above `S.N` for `j > ϱ`, divided by the ratio of
volumes `Z.massRatio`, are a `SieveSystem`. That is: `J j` is the integral of `J (j + 1)` over a
common entry `unitOrOne c` at position `j ≤ ϱ`; the same integral twisted by `ψ (ξ * c)` at a unit
`ξ`, and also `J (j + 1) p q` if `j < ϱ` and `ξ = M⁻¹ (p j)⁻¹ - M⁻¹ (q j)⁻¹` is a unit, are bounded
by `S.frequencyDecay T ξ` times the weights `finHeadWeight (n ^ 6)` of `p` and `q`; `J (ϱ + 1)` is
continuous, and positive semidefinite on sequences with a common entry at `ϱ`; and
`‖J 0 p q‖ ≤ (1 + b⁻¹ ^ 6) / (b ^ (6 k)) ^ #Sg`. Here `ψ = S.charOnPlaces T` is the additive
character of `S` restricted to `T`, `b = S.b` is the size parameter, `n = 𝔰.n = ϱ + 1` and `k = 𝔰.k`
is the rank of the definite summand. -/
lemma IsFillingData.exists_intermediateGroup_sieveSystem {E : Type} {𝔰 : Shape} [Field E] [CMType E]
    [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
    {P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (Sg : Finset (S.chosenPlaces 0))
    (d : ∀ w : S.chosenPlaces 0, S.FrameVector w) [Fact (↑S.ideleM⁻¹ ∈ integralOff T)] :
    ∃ Z : F.IntermediateGroup,
      -- (a)
      (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val) ∧
      -- (b)
      SieveSystem unitOrOne (fun u : (LocProd T)ˣ ↦ ratToPlaces T S.M⁻¹ * ↑u⁻¹) 𝔰.ϱ
        (fun (j : ℕ) (p q : ℕ → (LocProd T)ˣ) ↦ (if j ≤ 𝔰.ϱ then F.floorForm j p q Z.besselVector 1
          else F.lastEntryDensity (S.piNAt T) Z p q) / Z.massRatio.toReal)
        (S.charOnPlaces T) ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg)
        (finHeadWeight (𝔰.n ^ 6)) (S.frequencyDecay T) := by
  -- `Z` and the bottom bound come from the bound of floor `0`; the steps are the descent of the
  -- floors below the top and `integral_lastEntryDensity` at the top.
  obtain ⟨Z, h_mem, h_floor_zero⟩ := hF.exists_intermediateGroup_norm_floorForm_div_le Sg d
  obtain ⟨pow_four_le, half_pow_le_inv_pow_six, pow_seven_le⟩ : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 ∧
    3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7 ∧ 𝔰.n ^ 7 ≤ 𝔰.k := S.pow_chain
  rw [← hF.psi_eq]
  refine ⟨Z, h_mem, by simp, fun j p q ξ hj ↦ ?step, fun a t ha ↦ ?posSemidef, ?continuous,
    fun p q ↦ ?bottom, fun j p q hj hξ ↦ ?off_diagonal⟩
  case step =>
    -- floor `j` is the integral of floor `j + 1`
    simp_rw [← mul_div_assoc, integral_div, ite_eq_left hj]
    split_ifs with hj'
    · obtain ⟨h_int, h_eq⟩ := hF.gauge.integral_psi_mul_floorForm_succ (p := p) (q := q)
        (isCut_besselVector Z) ⟨j, hj'⟩ 1 ξ (hF.lintegral_formMajorant_ne_top Z 0 hj (by omega))
      simp only [one_mul] at h_int h_eq
      rw [h_eq]
      exact ⟨h_int.div_const _, fun hξ ↦ by simp [hξ, Pi.one_def],
        fun hξ ↦ hF.norm_floorForm_div_massRatio_le Z hj hξ (.inl rfl)⟩
    · obtain rfl : j = 𝔰.ϱ := by omega
      obtain ⟨h_int, h_eq⟩ := integral_lastEntryDensity Z p q piNAt_mul_star ξ
      rw [h_eq]
      exact ⟨h_int.div_const _, fun hξ ↦ by simp [hξ, Pi.one_def],
        fun hξ ↦ hF.norm_floorForm_div_massRatio_le Z hj hξ (.inl rfl)⟩
  case posSemidef =>
    simp only [Nat.not_succ_le_self, ↓reduceIte, div_eq_inv_mul]
    exact .smul (α := ℂ) (hF.posSemidef_lastEntryDensity Z a t ha) (by positivity)
  case continuous =>
    simpa [Function.uncurry_def] using (continuous_lastEntryDensity Z piNAt_mul_star).div_const _
  case bottom => simpa only [ite_eq_left zero_le] using (h_floor_zero p q).2
  case off_diagonal =>
    -- the second case of `norm_floorForm_div_massRatio_le`
    rw [ite_eq_left (Nat.succ_le_of_lt hj)]
    refine hF.norm_floorForm_div_massRatio_le Z hj hξ (.inr ⟨j, rfl, rfl, ?_⟩)
    rw [hF.levelUnit_eq, mul_sub]
    rfl

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.EnergyEstimate
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Main-term bound for the second moment over open reductions fixing given vectors

This file proves the main-term estimate of the filling theorem. The subgroup
`New.Filling.fixer Sg D` consists of the reductions s that fix the given vectors `D w` modulo w or
its conjugate, at the chosen places `w ∈ Sg` above the first prime. It shows that every term over an
open reduction lies in the big cell. It then proves Siegel's step and uses it to bound the sum over
the open reductions that fix the vectors at `Sg`.

## Main definitions and results

* `New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le`: Siegel's step, which bounds the
  squared norms of finitely many class sums by densities at finite places weighted by the local
  bounds.
* `New.Filling.sum_norm_sum_cosetAmplitude_sq_le`: the estimate for finitely many distinct classes
  whose reductions fix the vectors at `Sg`. The bound is (1 + b⁻⁴) b^(−6 𝔰.k |Sg|) times the main
  second moment times `unipotentCovolume`².
* `New.Filling.linkSecondMoment_isOpenElement_le`: the squared norms of the class sums of the cut
  function add up to at most the same bound. The sum runs over all links, pairs of classes and
  reductions s that are open and fix the vectors at `Sg`; only terms with `termDisc γ ≠ 0` enter.

Notions from other files:
* `New.Filling.IsAdmissible`: The standing hypotheses: `sourceLevel` is the preimage of K(M),
  `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the constant
  `scaledSiegelConst`, the second moments, the number of Bessel coordinates and an index.
* `New.Filling.mainSecondMoment`: The real number `sourceDim`² / (`besselDegree` · mass), with the
  mass `New.mass` of the genus of the standard lattice of rank dim V.
* `New.Filling.termsOver` c s c': The terms over (c, s, c'): rational γ such that h_c⁻¹ γ h_c' lies
  in the stabiliser K of the lattice and has reduction s.

## Relation to the literature

In the unfolded second moment of the Poincaré series, the summed main terms are dominated by the
quadratic form of a positive kernel of local Bessel (orbital) integrals at a finite set of primes,
with a constant close to one. With the sieve this bounds the main term above. Kloosterman sums as
local orbital integrals, normal forms for Bessel double cosets and Siegel's formula are known in the
literature. Related work: Jacquet–Ye, Germs of Kloosterman integrals for GL(3), 1999; Y. Liu,
Relative trace formulae toward Bessel and Fourier–Jacobi periods, 2014; Siegel, Über die analytische
Theorie der quadratischen Formen, 1935.
-/

section MainTermEstimate

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Filter _root_.Fintype _root_.GRHReadable.RingHom _root_.RingHom _root_.Real.RingHom _root_.Complex

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- With `f` the number of infinite places, the factor `(1 + S.b⁻¹ ^ 10) ^ f` of the sieve is at
most `1 + S.b⁻¹ ^ 9`, because `f ≤ S.b / 1000` by the hypothesis `S.IsAdmissible`. -/
lemma one_add_inv_pow_ten_pow_le [S.IsAdmissible] :
    (1 + S.b⁻¹ ^ 10) ^ Core.numInfPlaces E ≤ 1 + S.b⁻¹ ^ 9 := by
  have hb_one : 1 ≤ S.b := le_trans (by norm_num) S.thousand_le_b
  set u : ℝ := S.b⁻¹ ^ 9 / 1000 with hu_def
  have hu : 0 ≤ u := by positivity
  have h_le_one : S.b⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb_one)
  have h_exp : |rexp u - 1| ≤ 2 * |u| := abs_exp_sub_one_le (abs_le.2 ⟨by linarith, by linarith⟩)
  calc (1 + S.b⁻¹ ^ 10) ^ Core.numInfPlaces E
      ≤ rexp (S.b⁻¹ ^ 10) ^ Core.numInfPlaces E := by grw [add_comm, add_one_le_exp]
    _ = rexp (Core.numInfPlaces E * S.b⁻¹ ^ 10) := (Real.exp_nat_mul _ _).symm
    _ ≤ rexp (S.b / 1000 * S.b⁻¹ ^ 10) := by grw [S.numInfPlaces_le_div]
    _ = rexp u := by simp [u, field]
    _ ≤ 1 + S.b⁻¹ ^ 9 := by linarith [le_abs_self (rexp u - 1), abs_of_nonneg hu]

/-- For `0 ≤ u ≤ 1 / 1000` one has `(1 + u⁶) ((1 + u⁹)² (1 + u⁶) + u¹⁰) ≤ 1 + u⁴`. With `u = b⁻¹`
this collects the error factors in `sieve_constant_le`. -/
lemma one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four {u : ℝ} (hu : 0 ≤ u)
    (hu_le : u ≤ 1 / 1000) :
    (1 + u ^ 6) * ((1 + u ^ 9) * (1 + u ^ 9) * (1 + u ^ 6) + u ^ 10) ≤ 1 + u ^ 4 := by
  -- All powers on the left are at most `s = u ^ 4 / 100`.
  have hu_one : u ≤ 1 := by linarith
  set s : ℝ := u ^ 4 / 100 with hs_def
  have hs : 0 ≤ s := by positivity
  have hs_one : s ≤ 1 := by linarith [pow_le_one₀ hu hu_one (n := 4)]
  have h_six : u ^ 6 ≤ s := by
    have h_sq : u ^ 2 ≤ 1 / 100 := by nlinarith
    calc u ^ 6 = u ^ 4 * u ^ 2 := by ring
      _ ≤ u ^ 4 * (1 / 100) := by gcongr
      _ = s := by ring
  have h_nine : u ^ 9 ≤ s := (pow_le_pow_of_le_one hu hu_one (by norm_num)).trans h_six
  have h_ten : u ^ 10 ≤ s := (pow_le_pow_of_le_one hu hu_one (by norm_num)).trans h_six
  calc
    _ ≤ (1 + s) * ((1 + s) * (1 + s) * (1 + s) + s) := by gcongr
    _ = 1 + s * (5 + 7 * s + 4 * s ^ 2 + s ^ 3) := by ring
    _ ≤ 1 + s * (5 + 7 * 1 + 4 * 1 ^ 2 + 1 ^ 3) := by gcongr
    _ ≤ 1 + u ^ 4 := by linarith

/-- Assume `S.IsAdmissible` and `𝔰.k = kPred + 1`. The product of the Poisson summation constants
`S.poissonConst i` over `i < 𝔰.n` is `S.normalizingConst kPred ^ 2` times
`volÔ E ^ 𝔰.n (dim / Λ) ^ 2 / c_G ^ f`, where `dim = Fintype.card S.BesselCoord` is the number of
Bessel coordinates, `Λ = S.frameScaleProd`, `c_G = 𝔰.openCellConst` and `f` is the number of
infinite places. -/
lemma prod_poissonConst_eq [S.IsAdmissible] {kPred : ℕ} (hk : 𝔰.k = kPred + 1) :
    ∏ i ∈ Finset.range 𝔰.n, S.poissonConst i =
      S.normalizingConst kPred ^ 2 *
        (volÔ E ^ 𝔰.n * (Fintype.card S.BesselCoord / S.frameScaleProd) ^ 2 /
          𝔰.openCellConst ^ Core.numInfPlaces E) := by
  have h_scale (v : NumberField.InfinitePlace E) (a : ℕ) : S.frameScaleSq v a ≠ 0 :=
    (S.frameScaleSq_pos v a).ne'
  have h_cell : 𝔰.openCellConst ≠ 0 := 𝔰.openCellConst_pos.ne'
  -- one factor `S.frameScaleSq v a` splits off each power in `S.frameScaleProd`
  have h_prod : S.frameScaleProd =
      (∏ v : NumberField.InfinitePlace E, ∏ a : Fin 𝔰.n,
        S.frameScaleSq v a ^ (kPred + 2 * a.rev)) *
        ∏ a : Fin 𝔰.n, ∏ v : NumberField.InfinitePlace E, S.frameScaleSq v a := by
    rw [Finset.prod_comm (s := univ) (t := univ) (f := fun (a : Fin 𝔰.n) v ↦ S.frameScaleSq v a)]
    simp only [frameScaleProd, hk, ← prod_mul_distrib, ← pow_succ, Fin.val_rev, Nat.succ_sub_succ,
      add_right_comm kPred 1]
  simp only [poissonConst, normalizingConst, prod_range, prod_div_distrib, prod_const, card_univ,
    card_range, prod_mul_distrib, prod_pow, h_prod, div_pow, mul_pow, ← pow_mul, mul_comm _ 2]
  rw [pow_mul √𝔰.openCellConst, sq_sqrt 𝔰.openCellConst_pos.le]
  field [prod_eq_zero_iff, h_scale]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- The error is measured against the identity second moment. Let `f` be the number of infinite
places, `n = 𝔰.n = ϱ + 1` the number of frame vectors, `k = 𝔰.k` and `dim` the number of Bessel
coordinates. The left side has three factors: the constant `scaledSiegelConst` of Siegel's step; the
quotient `vol(Ô) ^ n (dim / Λ)² / c_G ^ f` of the constants of Poisson summation by the squared
normalising constant, where `Λ = frameScaleProd` is a product of powers of the squared scales of the
frame vectors and `c_G = openCellConst = vol U(k)² / (vol U(k + 2ϱ + 1) vol U(k - 1))`; and
`decayConst`, the product over the infinite places `v` of a volume ratio of the shape times
`(|κ_v| ^ (2ϱ + 1) / (M N)) ^ (k - n⁷)` with `κ_v = S.realM v`. It is at most `b ^ (n⁹ f)` times
`dim * identitySecondMoment * unipotentCovolume²`. Here `identitySecondMoment` is the order of the
reduction of the Bessel subgroup times the number of classes times `dim`. -/
lemma scaledSiegelConst_mul_decayConst_le [S.IsAdmissible] :
    S.scaledSiegelConst * (volÔ E ^ 𝔰.n * (Fintype.card S.BesselCoord / S.frameScaleProd) ^ 2 /
        𝔰.openCellConst ^ Core.numInfPlaces E) * S.decayConst ≤
      S.b ^ (𝔰.n ^ 9 * Core.numInfPlaces E) *
        (Fintype.card S.BesselCoord * S.identitySecondMoment * S.unipotentCovolume ^ 2) := by
  -- Apart from the common factor `c`, both sides are `f`-th powers, of `A` and of `b ^ n⁹ * B`.
  have hb : 1 ≤ S.b := S.one_le_b
  have hM : (1 : ℝ) ≤ S.M := mod_cast one_le_two.trans two_le_M
  have hN : (1 : ℝ) ≤ S.N := mod_cast S.N_prime.pos
  obtain ⟨s, hs, hs_sq⟩ : ∃ s : ℝ, 1 ≤ s ∧ NumberField.rootDiscr E = s ^ 2 :=
    ⟨√(NumberField.rootDiscr E), Real.one_le_sqrt.2 (one_le_rootDiscr E),
      (sq_sqrt (rootDiscr_pos E).le).symm⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 𝔰.k = 𝔰.n ^ 7 + K := exists_add_of_le (by
    grw [← S.pow_le_k, Nat.pow_le_pow_right 𝔰.ϱ.succ_pos (by norm_num : 7 ≤ 9)]
    lia)
  -- `Q ^ f` is the product of the `|κ_v|` and `x` the base of the decay at one place. The power
  -- `S.M ^ D` is an explicit factor of `A`, and its square is a factor of `B`.
  let Q : ℝ := S.M * s ^ 2 / (2 * π)
  let x : ℝ := Q ^ (2 * 𝔰.ϱ + 1) / (S.M * S.N)
  let D : ℕ := 𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1)
  let A : ℝ := S.M ^ D * (π ^ 𝔰.k / (𝔰.k - 1).factorial / S.N ^ 𝔰.k * s * (2 / s ^ 2) ^ 𝔰.k) *
    ((2 / s ^ 2) ^ 𝔰.n / 𝔰.openCellConst) * (𝔰.scaledVolumeRatio * x ^ K)
  let B : ℝ := (S.M ^ D / S.N ^ 𝔰.k * (s ^ 2 / 2) ^ (𝔰.ϱ * (𝔰.k + 𝔰.ϱ)) * s ^ 𝔰.ϱ) ^ 2
  let c : ℝ := Nat.card (S.reducedImage besselS) * card S.Classes *
    (card S.BesselCoord / S.frameScaleProd) ^ 2
  have h_kappa : ∏ v, |S.realM v| = Q ^ Core.numInfPlaces E := by rw [prod_abs_realM, hs_sq]
  have h_disc : √√|(NumberField.discr E : ℝ)| = s ^ Core.numInfPlaces E := by
    rw [abs_discr_eq_rootDiscr_pow, sqrt_sq (pow_pos (rootDiscr_pos E) _).le, hs_sq,
      pow_right_comm, sqrt_sq (by positivity)]
  have h_vol : (volÔ E : ℝ) = (2 / s ^ 2) ^ Core.numInfPlaces E := by
    rw [volÔ_eq, hs_sq, ← inv_pow, inv_div]
  have h_left : S.scaledSiegelConst * (volÔ E ^ 𝔰.n * (card S.BesselCoord / S.frameScaleProd) ^ 2 /
      𝔰.openCellConst ^ Core.numInfPlaces E) * S.decayConst = c * A ^ Core.numInfPlaces E := by
    rw [scaledSiegelConst, unipotentOrder, Nat.cast_pow]
    simp only [siegelConst, decayConst, show 𝔰.k - 𝔰.n ^ 7 = K by lia, prod_mul_distrib, prod_pow,
      prod_div_distrib, prod_const, card_univ, h_kappa, h_disc, h_vol, A, c, x, D, mul_pow, div_pow]
    ring
  have h_right : card S.BesselCoord * S.identitySecondMoment * S.unipotentCovolume ^ 2 =
      c * B ^ Core.numInfPlaces E := by
    have h_sum : ∑ a ∈ range 𝔰.ϱ, (a + (𝔰.k + 1) + a) = 𝔰.ϱ * (𝔰.k + 𝔰.ϱ) := by
      induction 𝔰.ϱ with
      | zero => simp
      | succ n ih => grind [sum_range_succ]
    simp only [identitySecondMoment, sourceDim, unipotentCovolume, h_sum, h_disc, h_vol,
      Nat.cast_mul, B, c, D, mul_pow, div_pow, div_div_eq_mul_div]
    ring
  -- At one place, `A` is `B` times factors that do not depend on `k`.
  have hQ : 1 ≤ Q :=
    (one_le_pow_iff_of_nonneg (by positivity) Fintype.card_ne_zero).1
      ((Finset.one_le_prod fun v _ ↦ S.one_le_abs_realM v).trans_eq h_kappa)
  have h_place : A = B * ((2 / s ^ 2) ^ (𝔰.n + 2 * 𝔰.ϱ ^ 2) * (s / s ^ (2 * 𝔰.ϱ)) /
      (2 * S.M ^ (𝔰.ϱ * (2 * 𝔰.ϱ + 1))) * x⁻¹ ^ 𝔰.n ^ 7) := by
    have h_x : x ^ K = x ^ 𝔰.k * x⁻¹ ^ 𝔰.n ^ 7 := by
      simp [hK, pow_add, field]
    simp only [A, B, h_x]
    generalize x⁻¹ ^ 𝔰.n ^ 7 = y
    simp only [x, Q, D, Shape.openCellConst, Shape.scaledVolumeRatio, sphereDensity, one_pow,
      mul_pow, div_pow]
    field_simp [(volU_pos _).ne']
    ring
  -- Those factors are at most `b ^ n⁹`: `2 / s²` is at most `b`, `s / s^(2ϱ)` at most `1` and
  -- `x⁻¹` at most a power of `b`.
  have h_factor : (2 / s ^ 2) ^ (𝔰.n + 2 * 𝔰.ϱ ^ 2) * (s / s ^ (2 * 𝔰.ϱ)) /
      (2 * S.M ^ (𝔰.ϱ * (2 * 𝔰.ϱ + 1))) * x⁻¹ ^ 𝔰.n ^ 7 ≤ S.b ^ 𝔰.n ^ 9 := by
    have h_two : 2 / s ^ 2 ≤ S.b := (div_le_self zero_le_two (one_le_pow₀ hs)).trans two_le_b
    have h_s : s / s ^ (2 * 𝔰.ϱ) ≤ 1 :=
      div_le_one_of_le₀ (le_self_pow₀ hs (by grind [S.ten_pow_five_le_varrho])) (by positivity)
    have h_inv : x⁻¹ ≤ S.b ^ 23 * S.b ^ (60 * 𝔰.n) := by
      grw [inv_div, div_le_self (by positivity) (one_le_pow₀ hQ), S.M_le_b_pow, S.N_le]
    grw [div_le_self (by positivity) (by bound), h_two, h_s, h_inv, mul_one, ← pow_add, ← pow_mul,
      ← pow_add]
    refine pow_le_pow_right₀ hb ?_
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 𝔰.ϱ = 10 ^ 5 + m := exists_add_of_le S.ten_pow_five_le_varrho
    simp only [Shape.n, hm]
    lia
  rw [h_left, h_right, pow_mul, mul_left_comm, ← mul_pow, h_place, mul_comm B]
  gcongr

/-- Let `S` be admissible with size parameter `b`, `kPred = 𝔰.k - 1`, and let the number `numSieved`
of places at which vectors are fixed be at most `f`, the number of infinite places. The theorem
`sieve` bounds a sum of last entry densities over pairs of heads by `(∏ i, poissonConst i) * ((∏ v,
(1 + b⁻¹⁰) / deg v) * m + ε)`. Here `poissonConst i`, the constant of Poisson summation in entry
`i`, is vol(Ô) over the Jacobian of the scaling at the infinite places; `deg v` is the degree of the
Bessel system at `v`; `m` bounds the mass at the finite places; and
`ε = b^(2403 𝔰.n⁹ f) * decayConst` is the error, `decayConst` being the product of the constants in
the decay at the infinite places. For `m = (1 + b⁻⁶) / b^(6 𝔰.k numSieved)`, this bound times the
constant `(1 + b⁻⁶) * scaledSiegelConst` of Siegel's step is at most `r² (1 + b⁻⁴) b^(-6 𝔰.k
numSieved) * mainSecondMoment * unipotentCovolume²`, where `r = S.normalizingConst kPred` and
`mainSecondMoment = sourceDim² / ((∏ v, deg v) * mass)`, with the mass of the genus of the standard
Hermitian lattice of rank `𝔰.r`. -/
lemma sieve_constant_le [S.IsAdmissible] {kPred numSieved : ℕ} (hk : 𝔰.k = kPred + 1)
    (h_numSieved : numSieved ≤ Core.numInfPlaces E) :
    (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst *
        ((∏ i ∈ Finset.range 𝔰.n, S.poissonConst i) *
          ((∏ v : NumberField.InfinitePlace E, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
              ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved) +
            S.b ^ (2403 * 𝔰.n ^ 9 * Core.numInfPlaces E) * S.decayConst)) ≤
      S.normalizingConst kPred ^ 2 *
        ((1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.mainSecondMoment *
          S.unipotentCovolume ^ 2) := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_main : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_deg : 0 < S.besselDegree := S.besselDegree_pos
  have h_cell : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  rw [prod_poissonConst_eq hk]
  set f : ℕ := Core.numInfPlaces E
  set r : ℝ := S.normalizingConst kPred
  set w : ℝ := volÔ E ^ 𝔰.n * (card S.BesselCoord / S.frameScaleProd) ^ 2 / 𝔰.openCellConst ^ f
  set y : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.mainSecondMoment * S.unipotentCovolume ^ 2
  -- The masses: the constants make up the main second moment.
  have h_const : S.scaledSiegelConst * w ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree * S.unipotentCovolume ^ 2 := by
    have h_scale : 0 < S.frameScaleProd :=
      prod_pos fun v _ ↦ prod_pos fun a _ ↦ pow_pos (S.frameScaleSq_pos v a) _
    grw [IsAdmissible.scaledSiegelConst_le]
    refine le_of_eq ?_
    simp only [w, f]
    field_simp [volÔ_ne_zero (E := E)]
  have h_mass : S.scaledSiegelConst * w * ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
      ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved)) ≤
        (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 6) * y := by
    grw [prod_div_distrib, prod_const, card_univ, ← besselDegree, h_const,
      one_add_inv_pow_ten_pow_le]
    refine le_of_eq ?_
    simp only [y, inv_pow (S.b ^ (6 * 𝔰.k))]
    field_simp
  -- The errors: they are at most `b ^ (O(n⁹ f))` times `dim` times the identity second moment,
  -- which is at most `b ^ (-11 𝔰.k f)` times the main second moment.
  have h_error : S.scaledSiegelConst * w * (S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.decayConst) ≤
      S.b⁻¹ ^ 10 * y := by
    have h_exp : 2403 * 𝔰.n ^ 9 * f + 𝔰.n ^ 9 * f + 2 * 𝔰.k * f + (10 + 6 * 𝔰.k * numSieved) ≤
        11 * (𝔰.k * f) := by
      have h_rank : 512000 * 𝔰.n ^ 9 ≤ 𝔰.k := S.pow_le_k.trans_eq' (by ring)
      linarith [Nat.mul_le_mul_right f h_rank, Nat.mul_le_mul_left 𝔰.k h_numSieved,
        show 0 < 𝔰.n ^ 9 * f from Nat.mul_pos (by positivity) Fintype.card_pos]
    calc
      _ = S.b ^ (2403 * 𝔰.n ^ 9 * f) * (S.scaledSiegelConst * w * S.decayConst) := by ring
      _ ≤ S.b ^ (2403 * 𝔰.n ^ 9 * f) * (S.b ^ (𝔰.n ^ 9 * f) *
          (S.b ^ (2 * 𝔰.k * f) * S.identitySecondMoment * S.unipotentCovolume ^ 2)) := by
        grw [scaledSiegelConst_mul_decayConst_le, IsAdmissible.card_besselCoord_le]
      _ = S.b ^ (2403 * 𝔰.n ^ 9 * f + 𝔰.n ^ 9 * f + 2 * 𝔰.k * f + (10 + 6 * 𝔰.k * numSieved)) *
          S.identitySecondMoment *
          (S.b⁻¹ ^ 10 * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.unipotentCovolume ^ 2) := by
        simp only [pow_add, inv_pow, ← pow_mul]
        field_simp
      _ ≤ S.mainSecondMoment *
          (S.b⁻¹ ^ 10 * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.unipotentCovolume ^ 2) := by
        grw [h_exp, IsAdmissible.mul_identitySecondMoment_le]
      _ = _ := by ring
  calc
    _ = r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        (S.scaledSiegelConst * w * ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
          ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved)) +
        S.scaledSiegelConst * w * (S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.decayConst))) := by ring
    _ ≤ r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        ((1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 6) + S.b⁻¹ ^ 10) * y) := by
      grw [h_mass, h_error]
      exact le_of_eq (by ring)
    _ ≤ r ^ 2 * ((1 + S.b⁻¹ ^ 4) * y) := by
      grw [one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four (by positivity)
        (by simpa using inv_anti₀ (by simp) S.thousand_le_b)]
    _ = _ := by ring

/-- The square of the normalising constant is positive. -/
lemma normalizingConst_sq_pos [S.IsAdmissible] (kPred : ℕ) :
    0 < S.normalizingConst kPred ^ 2 := by
  have h_prod : 0 < ∏ v : NumberField.InfinitePlace E,
      √𝔰.openCellConst * ∏ a : Fin 𝔰.n, S.frameScaleSq v a ^ (kPred + 2 * a.rev) :=
    prod_pos fun v _ ↦ mul_pos (Real.sqrt_pos.2 𝔰.openCellConst_pos)
      (prod_pos fun a _ ↦ pow_pos (S.frameScaleSq_pos v a) _)
  unfold normalizingConst
  positivity

variable [WeilData E]

/-- Let `S` be an admissible filling of shape `𝔰` over a CM field `E` with Weil data, with size
parameter `b = S.b`, and `Sg` a set of chosen places above the first level prime p₀
(`S.chosenPlaces 0`). Take finitely many distinct classes `(c i, S.reduction (n i), c' i, σ i)`
whose last entries `t i` lie in a finite set `T₀` of units off `T`, whose positions are integral off
`T` and whose reductions are in `S.fixer Sg D`. Here `σ i` is in the floor group, its last frame
product is `t i`, and ‖t i‖² > N² at every infinite place; `1 / M`, `1 / N`, the lattice basis and
its inverse are integral off `T`. The double coset sum `S.cosetAmplitude .cut c s c' γ` adds the
amplitudes of the cut Bessel function at `u γ u'⁻¹` over the rational unipotent `u`, `u'` for which
this element lies over `(c, s, c')`. These sums, added over the heads with entries in `T₀`, have
total square norm at most `(1 + b⁻⁴) b^(-6 𝔰.k |Sg|)` times
`mainSecondMoment = sourceDim² / (besselDegree * mass)` times `unipotentCovolume²`. -/
lemma sum_norm_sum_cosetAmplitude_sq_le_oai [S.IsAdmissible] (Sg : Finset (S.chosenPlaces 0))
    (D : ∀ w : S.chosenPlaces 0, S.FrameVector w) {ι : Type} [Fintype ι] {c c' : ι → S.Classes}
    {σ : ι → S.G E} {n : ι → S.latticeStabilizer} {t : ι → Eˣ}
    (h_inj : (fun i : ι ↦ (c i, c' i, S.reduction (n i), σ i)).Injective)
    (hσ : ∀ i : ι, σ i ∈ Shape.Form.floorGroup 𝔰.ϱ)
    (h_tail : ∀ i : ι, S.frameProducts (σ i) 𝔰.top 𝔰.top = t i)
    (h_large : ∀ (i : ι) (v : NumberField.InfinitePlace E), S.N ^ 2 < ‖Φ v (t i).val‖ ^ 2)
    (hn_fix : ∀ i : ι, S.reduction (n i) ∈ S.fixer Sg D)
    {T₀ : Finset Eˣ} (ht : ∀ i : ι, t i ∈ T₀) {T : Finset (FinPlace E)} [T.StarStable]
    (hT₀ : ∀ x ∈ T₀, x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T)
    [hT_M : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (σ i))) :
    ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀, S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) (t i)) *
          σ i)‖ ^ 2 ≤
      (1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2 := by
  classical
  -- Siegel's step bounds the sum by the top densities, `sieve` bounds these, and
  -- `sieve_constant_le` evaluates the constant.
  obtain ⟨kPred, hk⟩ : ∃ kPred : ℕ, 𝔰.k = kPred + 1 := ⟨𝔰.k - 1, by grind [S.thousand_mul_le_k]⟩
  -- at `T`: a filling datum `G`, and a group `Y` that contains the components of the `n i` and
  -- whose normalised forms are a system for the sieve, with the density at the last entry as top
  -- form
  obtain ⟨P, G, hG⟩ := S.exists_isFillingData T
  obtain ⟨Y, hY_mem, hY_sys⟩ := hG.exists_intermediateGroup_sieveSystem Sg D
  -- the heads at the infinite place `v` and at `T`, and the weighted sum of the top densities
  let x (v : NumberField.InfinitePlace E) (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) (a : ℕ) : ℂˣ :=
    unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b ↦ (p b).val) t a).val)
  let y (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) : ℕ → (LocProd T)ˣ :=
    Units.map (ratToPlaces T) ∘ padTuple (fun a ↦ (p a).val) t
  let topSum : ℝ := (∑ t' ∈ univ.image t, ∑ p : Fin 𝔰.ϱ → T₀, ∑ q : Fin 𝔰.ϱ → T₀,
    (∏ v, (S.besselSystem v).bandLimit 𝔰.n (x v p t') (x v q t')) *
      (G.lastEntryDensity (S.piNAt T) Y (y p t') (y q t') / Y.massRatio.toReal)).re
  have h_siegel : S.normalizingConst kPred ^ 2 * ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀,
      S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).val) (t i)) * σ i)‖ ^ 2 ≤
      (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst * topSum :=
    hG.mul_sum_norm_sum_cosetAmplitude_sq_le Y hk h_inj hσ h_tail h_large
      (fun i ↦ hY_mem (n i) (hn_fix i)) hT₀ hT_basis hT_N h_off
  have h_sieve : topSum ≤ (∏ i ∈ range 𝔰.n, S.poissonConst i) *
      ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
          ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg) +
        S.b ^ (2403 * 𝔰.n ^ 9 * Core.numInfPlaces E) * S.decayConst) := by
    have h_top_index : ¬𝔰.n ≤ 𝔰.ϱ := Nat.not_succ_le_self 𝔰.ϱ
    simpa only [ite_eq_right h_top_index] using
      S.sieve T hT₀ hT_M.out hY_sys (U := univ.image t) (image_subset_iff.2 fun i _ ↦ ht i)
  have h_coeff : 0 ≤ (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst := by
    unfold scaledSiegelConst siegelConst
    positivity
  have hSg : #Sg ≤ Core.numInfPlaces E := Sg.card_le_univ.trans_eq (S.card_chosenPlaces 0)
  refine le_of_mul_le_mul_left (h_siegel.trans ?_) (normalizingConst_sq_pos kPred)
  exact (mul_le_mul_of_nonneg_left h_sieve h_coeff).trans (sieve_constant_le hk hSg)

end New.Filling

end MainTermEstimate
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Filling.sum_norm_sum_cosetAmplitude_sq_le_oai := @GRHReadable.New.Filling.sum_norm_sum_cosetAmplitude_sq_le_oai
