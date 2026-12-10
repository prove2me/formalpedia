-- Prove2me | solution 1 for GRHReadable.New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:55:12.086083+00:00
-- url     : https://prove2.me/submissions/d736e841-a06a-439c-bdda-4eb2ffa472f2

import Mathlib
import Definitions.hex_81.hex_33.Def_GRHReadableT133
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139
import Definitions.hex_f3.hex_80.Def_GRHReadableT143
import Theorems.hex_1a.hex_85.Thm_GRHReadable_New_Filling_hasSum_amplitudeSum_of_cutoff
import Theorems.hex_1e.hex_9b.Thm_GRHReadable_New_Filling_tsum_lintegral_classCutoff_mul_majorant_le

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-!
## A duality step for common vectors of two flags

`New.exists_mulVec_eq_of_annihilator`: a duality statement. If every linear form that kills certain
columns of two matrices `P`, `P'` takes the same value on `P X` and `P' Y`, then `X` and `Y` can be
changed in the coordinates of those columns so that the two vectors become equal. It is used to pass
from a vector common to two flags at one level to a common vector one level higher.
-/

section ClimbStep

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Pi

/-- Let `s`, `s'` be sets of column indices. Suppose that every row vector `l` such that `l P`
vanishes on `s` and `l P'` vanishes on `s'` has `l P X = l P' Y`. Then `P x = P' y` for some `x`
equal to `X` outside `s` and some `y` equal to `Y` outside `s'`. -/
lemma New.exists_mulVec_eq_of_annihilator {F ι α : Type*} [Field F] [Fintype ι] [Fintype α]
    (P P' : Matrix ι α F) (s s' : Set α) (X Y : α → F)
    (h_agree : ∀ l : ι → F,
      (∀ b ∈ s, (l ᵥ* P) b = 0) → (∀ b ∈ s', (l ᵥ* P') b = 0) → l ᵥ* P ⬝ᵥ X = l ᵥ* P' ⬝ᵥ Y) :
    ∃ x y : α → F, P *ᵥ x = P' *ᵥ y ∧
      (∀ b : α, b ∉ s → x b = X b) ∧ ∀ b : α, b ∉ s' → y b = Y b := by
  classical
  -- By duality `P *ᵥ X - P' *ᵥ Y` lies in the span `W` of the columns of `P` in `s` and of `P'` in
  -- `s'`: otherwise a linear form killing `W` would separate `P *ᵥ X` from `P' *ᵥ Y`. Here `W` is
  -- written as the space of the `P' *ᵥ u - P *ᵥ v` with `u` zero off `s'` and `v` zero off `s`.
  let W : Submodule F (ι → F) :=
    map (P'.toLin'.coprod (-P).toLin') ((spanSubset F s').prod (spanSubset F s))
  have h_mem : P *ᵥ X - P' *ᵥ Y ∈ W := by
    by_contra h_not
    obtain ⟨f, hf_ne, hf_ker⟩ := exists_le_ker_of_notMem h_not
    -- The form `f` is the product with a row vector `l`.
    obtain ⟨l, rfl⟩ := (dotProductEquiv F ι).surjective f
    obtain ⟨hl', hl⟩ : (∀ b ∈ s', (l ᵥ* P') b = 0) ∧ ∀ b ∈ s, (l ᵥ* P) b = 0 := by
      simpa [W, map_span_le, spanSubset, dotProduct_mulVec] using hf_ker
    exact hf_ne (by simpa [dotProduct_mulVec, sub_eq_zero] using h_agree l hl hl')
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ := h_mem
  have hu_zero : ∀ b ∉ s', u b = 0 := mem_spanSubset_iff.1 hu
  have hv_zero : ∀ b ∉ s, v b = 0 := mem_spanSubset_iff.1 hv
  replace huv : P' *ᵥ u - P *ᵥ v = P *ᵥ X - P' *ᵥ Y := by simpa [sub_eq_add_neg] using huv
  refine ⟨v + X, u + Y, ?_, fun b hb ↦ by simp [hv_zero b hb], fun b hb ↦ by simp [hu_zero b hb]⟩
  simp only [mulVec_add]
  linear_combination -huv

end ClimbStep

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt's theorem over fields and over Ô; quasi-reflections, Eichler maps, frames

`J` is a hermitian matrix over a commutative ring with involution, with form
`h(u, v) = star u ⬝ᵥ J *ᵥ v`, and `New.U J` is the group of invertible `g` with `gᴴ * J * g = J`.
For invertible such `J`, Witt's theorem says that left invertible matrices with equal Gram matrices
differ by an element of `New.U J`. It is proved over a field with nontrivial involution using
quasi-reflections. Let `E` be a CM field that contains a primitive root of unity of order 5040
(`New.HasPrimitiveRoot5040 E`). Over its integral finite adeles `New.Ô E`, invertible hermitian
matrices have orthonormal bases, units fixed by conjugation are norms, and Witt's theorem is proved
for the standard hermitian form and primitive matrices, with an integral unitary matrix. For the
split form `T.splitGram` with `ϱ` hyperbolic planes and middle block `T`, the file then studies the
frame `f = (e₁, …, e_ϱ, z)` (`𝔰.besselFrame`, whose last entry `𝔰.besselFrame 𝔰.top` is `z`) and the
action of the unipotent group `New.Shape.Form.besselU` on it.

## Main definitions and results

* `New.quasiReflection`: the quasi-reflection along `v`, for a unit `σ` with `σ + star σ = h(v, v)`.
* `New.witt_of_quasiReflection_mem`: left invertible `X`, `Y` with the same Gram matrix satisfy
  `g * X = Y` for some `g` in any subgroup of `New.U J` that contains all quasi-reflections.
* `New.witt`: the same with `g` in `New.U J`.
* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.witt_Ô`: Witt's theorem for primitive `n × k` matrices over `Ô`.
* `New.exists_unitary_eq_eichlerMap`: for hermitian `J`, the Eichler map
  `v ↦ v + h(u, v) x - h(x, v) (u + ς x)` (`New.eichlerMap`) is an isometry if `x` is isotropic, `u`
  is orthogonal to `x` and `ς + star ς = h(u, u)`.

Notions from other files:
* `New.Shape`: the data `𝔰` of a number `ϱ` of hyperbolic planes and a finite index set `κ`. A
  `T : 𝔰.Form A` is a square matrix indexed by `κ` and one more index `z`.
* `New.Shape.Form.splitGram`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero. Its unitary group is `T.G`.
* `New.Shape.Form.frameGram`: the (ϱ+1) × (ϱ+1) matrix of the products h(f_j, γ f_l) of the frame f
  with its image under γ, where h is the form `New.Shape.Form.splitGram T`.
* `New.frameMatrix`: the submatrix of γ on the rows and columns of the frame.
* `New.intGL`: for a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.DiscreteSeries.Bruhat.FloorGroups` and
`Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

/-!
## Left invertible and primitive matrices, quasi-reflections

* `New.IsPrimitiveMatrix`: a matrix and some left inverse of it have entries in a subring.
-/

/-!
## Orthonormal bases and norms over Ô

Two consequences of `E` containing a primitive root of unity of order `7! = 5040`
(`New.HasPrimitiveRoot5040`), for the ring `New.Ô` of integral finite adeles of a CM field `E`. This
hypothesis is stronger than `E/E⁺` being unramified at the finite places. It is used through an
element `z` of `Ô E` with `z - star z` a unit (`New.exists_isUnit_sub_star_Ô`), which gives
orthonormal frames over the profinite ring `Ô E` (`New.exists_fixed_orthonormal_frame`).

* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.exists_unit_star_mul_self_eq`: a conjugation-invariant unit of `Ô` is a norm `star x * x`;
  this is the case of `1 × 1` matrices.
-/

/-!
## Witt's theorem over Ô

Witt's theorem for the standard hermitian form over the integral finite adeles `New.Ô E` of a CM
field `E`: primitive matrices with the same Gram matrix differ by an integral unitary matrix.

* `New.isPrimitiveMatrix_iff`: a square matrix is primitive over `O` iff it lies in `New.intGL n O`.

The proof finds an invertible `a` with `a * X = Y` and `aᴴ * Y = X`. It then makes `a` unitary with
an orthonormal frame of `aᴴ * a` (`New.exists_orthonormal_frame_Ô`).
-/

/-!
## The unipotent Bessel group acting on the frame

The basis indices `New.Shape.BesselIndex` are `e₁, …, e_ϱ`, then the middle indices (those of `κ`
and `z`), then `e*₁, …, e*_ϱ`.

* `New.eq_one_of_mem_besselU_of_fix`: an element of `New.Shape.Form.besselU` that fixes ϱ vectors
  whose coordinates at `e*₁, …, e*_ϱ` form the identity matrix is trivial.
-/

/-!
## Eichler isometries and leading minors of the frame matrix

Eichler maps in the unitary group `New.U J`, and the matrix `Z(γ) = T.frameGram γ` of the products
of the frame with its image under `γ`.

* `New.Filling.frameGram_inv`: `Z(γ⁻¹) = Z(γ)ᴴ` when the split form is hermitian and invertible.
-/

section EichlerMaps

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Fin _root_.Matrix.Fin

namespace New

variable {A : Type*} [CommRing A] [StarRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

variable {𝔰 : Shape} {T : 𝔰.Form A} {γ : T.G}

omit [StarRing A] in
/-- Cramer's rule for the last basis vector: for an `(m + 1) × (m + 1)` matrix `Z` over a
commutative ring, some `y` has `Z y = det Z` times the last basis vector, and the last coordinate
of `y` is the leading `m × m` minor of `Z`. -/
lemma exists_mulVec_eq_single_det {m : ℕ} (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) A) :
    ∃ y : Fin (m + 1) → A,
      Z *ᵥ y = Pi.single (last m) Z.det ∧ y (last m) = leadingMinor Z (last m).castSucc := by
  -- Take the last column of the adjugate; its last entry is the cofactor of the corner entry.
  refine ⟨Z.adjugate.col (last m), funext fun i ↦ ?_, ?_⟩
  · change (Z * Z.adjugate) i (last m) = (Pi.single (last m) Z.det : Fin (m + 1) → A) i
    simp [mul_adjugate, Matrix.one_apply, Pi.single_apply]
  · change Z.adjugate (last m) (last m) = (Z.submatrix castSucc castSucc).det
    simp [adjugate_fin_succ_eq_det_submatrix]

end New

end EichlerMaps
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorGroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Floor groups, Weyl elements and the Bessel subgroup of a split unitary group

We study the unitary group of the form `T.splitGram` over a commutative ring with involution. This
form has `𝔰.ϱ` hyperbolic planes and a middle block `T`. We define the floor groups `H_l`, `𝒩_l`,
`Q_l` and Weyl elements exchanging `e_a` and `e*_a`. These serve a descent through the hyperbolic
pairs, one pair at a time. We then study the Bessel subgroup `S` (`New.Shape.Form.besselS`),
generated by the block unitriangular isometries `𝖴` (`New.Shape.Form.besselU`) and the isometries
`H` (`New.Shape.Form.besselH`) that fix all basis vectors outside `κ`.

## Main definitions and results

* `New.Shape.Form.floorGroup`: the fixer `H_l` of the floors below `l`. It decreases from `⊤` at
  `l = 0` to `⊥` for `l ≥ ϱ + 2`.
* `New.Shape.Form.unipotentBelow`, `New.Floors.FloorGroups.floorUnipotent`,
  `New.Shape.Form.partialUnitriangularGroup`: the groups `𝒩_{<l}`, `𝒩_l = H_l ∩ 𝒩_{<l+1}` and `Q_l`.
  The first increases to `New.Shape.Form.besselU` and the third decreases to it.
* `New.Floors.FloorGroups.leadingMinor_frameGram_partialUnitriangularGroup_mul`,
  `New.Filling.leadingMinor_frameGram_besselU_mul`: the leading minors of order at most `l` of the
  matrix of the products `h(f_a, γ f_b)` depend only on the double coset of `γ` under `Q_l`, and all
  of them only on the double coset under `𝖴`.
* `New.besselS_le_normalizer_besselU`: `S` normalises `𝖴`.
* `New.div_mem_unitaryLevel_of_besselU_mul`: the `h` in `H` with `h y` in `𝖴 K`, for a principal
  congruence subgroup `K`, lie in one right coset of `H ∩ K`.
* `New.simpleRootSum`, `New.simpleRootSum_mul`, `New.simpleRootSum_eq_zero_of_mem_besselH`: the sum
  of the entries just above the diagonal on the frame is additive on `S` and zero on `H`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix `J` of ϱ hyperbolic planes and a middle space with
  Gram matrix `T`: identity blocks pair the first and last ϱ indices, `T` is the middle block, all
  else is zero. `T.G` is its unitary group.
* `New.Shape.BesselIndex`: the basis indices. `inl a` is `e_a`, `eStar a` = `inr (inr a)` is `e*_a`;
  the middle indices are those in `κ` and one more, `z`. `𝔰.n` is `ϱ + 1`.
* `New.BesselIndex.level`: `a` at `e_a`, `ϱ` on the middle block, `2ϱ - a` at `e*_a`.
* `New.Shape.besselFrame`: the frame `f = (e_0, …, e_{ϱ-1}, z)`; `𝔰.top` is the position of `z`.
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for the levels.

## Relation to the literature

The file belongs to two known theories: isotropic flags in unitary groups (see
`Lib.DiscreteSeries.Bruhat.ComplexPlace`), and Poincaré series along a Bessel subgroup with their
unfolding, for which it supplies the groups. Sources: A. Borel, Introduction to automorphic forms,
Proc. Sympos. Pure Math. 9 (1966) (Poincaré series); V. Platonov, A. Rapinchuk, Algebraic groups and
number theory (1994) §7.1; for the set-up, W. T. Gan, B. Gross, D. Prasad, Astérisque 346 (2012).
-/

noncomputable section

/-!
## Floor groups and Weyl elements over a ring with involution

`New.Floors.FloorGroups.floorOf` is the floor of a basis index: `a` on the pair `e_a, e*_a`, `ϱ` on
`z`, and `ϱ + 1` on `κ`.
-/

namespace New.Floors.FloorGroups

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex _root_.Sum _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Ring _root_.Fintype

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} (l : ℕ) {a : Fin 𝔰.ϱ}

/-! ### Floors, the opposite basis vector and the Weyl elements -/

/-! ### The subgroups and their entries -/

export Shape.Form (floorGroup unipotentBelow partialUnitriangularGroup)

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

attribute [grind .] level_besselFrame

/-! ### Inclusions, monotonicity and extreme cases -/

/-! ### Conjugation and projections -/

/-! ### Leading minors of the products of the frame vectors -/

/-- The leading minors of the matrix `T.frameGram γ` of the products `h(f_a, γ f_b)` of the frame
vectors do not change when `γ` is multiplied on either side by elements of the unipotent group
`New.Shape.Form.besselU`. -/
lemma _root_.GRHReadable.New.Filling.leadingMinor_frameGram_besselU_mul {γ u u' : T.G} (hu : u ∈ T.besselU)
    (hu' : u' ∈ T.besselU) (j : Fin (𝔰.ϱ + 1 + 1)) :
    leadingMinor (T.frameGram (u⁻¹ * γ * u').val) j = leadingMinor (T.frameGram γ) j :=
  leadingMinor_frameGram_partialUnitriangularGroup_mul
    (mem_partialUnitriangularGroup_of_mem_besselU hu)
    (mem_partialUnitriangularGroup_of_mem_besselU hu') γ le_rfl

/-! ### Action on coordinates of vectors -/

end New.Floors.FloorGroups

/-!
## The Bessel subgroup, its unipotent part and the simple root sum

`New.frameMatrix` is the square block of a matrix on the frame.
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups

export Shape.Form (besselH besselS)

/-! ### Elements of `H` and the frame -/

/-! ### `S` normalises `𝖴` -/

/-! ### The additive character on `S` -/

/-! ### Principal congruence subgroups and the factor `H` -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselLevelStructure
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel data: level subgroup, Eichler maps and strong approximation for the unipotent group

The file works with filling data `S : New.Filling E 𝔰` and the unitary group `S.G` of the form
`T.splitGram`, where `T` is the middle Gram matrix, at rational points, finite adeles and
archimedean points. The middle space is X₀ ⊕ E z, with X₀ spanned by the basis vectors indexed by
`κ`. Write 𝖴 for the Bessel unipotent group `New.Shape.Form.besselU`. Write H for
`New.Shape.Form.besselH`, the unitary group U(X₀), acting only on the basis vectors indexed by `κ`.
Write `New.Shape.Form.besselS` for the group they generate. Write σ = `New.simpleRootSum` for the
sum of the entries just above the diagonal on the frame. The level is `S.M = p₀ p₁` with
`pᵢ = S.levelPrime i`, and `S.chosenPlaces i` are the chosen places of norm `pᵢ`. K(M) is
`S.principalLevel`. For a class c, h_c = `S.classRep c` is its representative in H. For classes c,
d, `S.translateByClassReps c d γ` is h_c⁻¹ γ h_d, and `S.termsOver c s d` is the set of rational γ
with `S.translateByClassReps c d γ` integral of reduction s.

## Main definitions and results

* `New.Filling.besselFn_adelicToInf_mul_eq_prod_wave_smul`, `New.Filling.besselFn_ratToInf_mul`: how
  the Bessel function `New.Filling.besselFn` transforms under left translation by `𝖴`.
* `New.exists_mem_besselU_eq_eichlerMap`: for a hermitian invertible form, if x is a combination of
  the frame vectors of index below a and v is orthogonal to these vectors, then the Eichler map
  along x and v, with ς = τ h(v, v), lies in the unipotent group `New.Shape.Form.besselU`; the lemma
  also computes its `New.simpleRootSum`.
* `New.besselU_dense`, `New.Filling.exists_besselU_approx`: strong approximation for 𝖴.
* `New.Filling.mem_reducedImage_besselU_iff_exists_termsOver`,
  `New.Filling.prod_wave_eq_star_unipotentChar`: the rational points of 𝖴 that are integral for a
  class map onto the reduction of the integral points of 𝖴(𝔸_f), and on them the character at
  infinity is the conjugate of the finite character at an integral point with the same reduction.
* `New.Filling.exists_besselS_mem_termsOver`: each reduction `s` of an integral element of
  `New.Shape.Form.besselS` is reached from each class c by a rational element of
  `New.Shape.Form.besselS`.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Filling.selfDualChar`: The additive character x ↦ ψ_f(−x/ϖ) of the finite adeles.
* `New.Filling.IsAdmissible`: The standing hypotheses on the data: among them, `sourceLevel` is the
  preimage of K(M), `reduction` is onto, and some size inequalities hold.
* `S.GFin`: The finite adelic points of the unitary group in the lattice basis.
* `New.Filling.unipotentChar`: The value of the additive character `S.selfDualChar` at M⁻¹ σ(u),
  where σ(u) = `New.simpleRootSum u` sums the entries of u at the simple roots.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.FloorGroups` for sources.
-/

noncomputable section

/-!
## Bessel groups at rational, finite adelic and archimedean points

* `New.Filling.termsOver.mul`, `New.Filling.termsOver.inv`: the sets `New.Filling.termsOver` compose
  like a groupoid.
* `New.Filling.prod_wave_simpleRootSum_adelicToInf`, `New.Filling.prod_wave_simpleRootSum_ratToInf`:
  the character of `𝖴` at infinity in terms of the finite character.
-/

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.New.Floors _root_.GRHReadable.Finset _root_.Finset

-- `Type _`: the universe is `0` in the statements about `simpleRootSum`, arbitrary in the others.
variable {A : Type _} [CommRing A]
  {R : Subring A} {𝔰 : Shape} {T : Shape.Form 𝔰 A}

/-- The combination of the frame vectors e₁, …, e_ϱ, z with coefficients `x` has `e`-coordinates
`init x`, `z`-coordinate the last coefficient, and all other coordinates zero. -/
lemma frameImage_one_mulVec {x : Fin (𝔰.ϱ + 1) → A} :
    frameImage (R := A) (𝔰 := 𝔰) 1 *ᵥ x = init x ⊕ᵥ ((0 ⊕ᵥ fun _ : Unit ↦ x 𝔰.top) ⊕ᵥ 0) :=
  funext (by simp [init, mulVec_eq_sum, sum_univ_castSucc, Matrix.one_apply])

/-- The combination of the columns of `γ` at the frame indices with coefficients `x` is the image
under `γ` of the same combination of the frame vectors. -/
lemma frameImage_mulVec (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (x : Fin (𝔰.ϱ + 1) → A) :
    frameImage (R := A) (𝔰 := 𝔰) γ *ᵥ x = γ *ᵥ frameImage 1 *ᵥ x := by simp [← mul_inclMatrix]

variable [StarRing A]

/-- For an invertible hermitian matrix `J`, every row vector is `vᴴ J` for some `v`. -/
lemma exists_star_vecMul_eq (J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) [hJ : IsHermitianUnit J]
    (l : 𝔰.BesselIndex → A) : ∃ v : 𝔰.BesselIndex → A, star v ᵥ* J = l := by
  refine ⟨star (l ᵥ* ↑hJ.isUnit.unit⁻¹), ?_⟩
  -- `-coe_units_inv` keeps the inverse as a unit, so that it cancels `J`.
  simp [-coe_units_inv]

/-- Let `J = T.splitGram` be hermitian and invertible, and `h(y, y') = yᴴ J y'`, conjugate-linear in
`y`. Let `f j = frameImage 1 *ᵥ j` be the combination of the frame vectors e₁, …, e_ϱ, z with
coefficients `j`, and put `x = r • f j`. Suppose `j b = 0` for `b ≥ a`, and that `v` is orthogonal
to the frame vectors of index below `a`. Let `τ = TraceOne.element` be the chosen element with
`τ + τ̄ = 1`, and `ς = τ h(v, v)`. Then the Eichler map `eichlerMap J x v ς : y ↦ y + h(v, y) x -
h(x, y) (v + ς x)` is an element `u` of the unipotent group `besselU`. Its `simpleRootSum`, the sum
of the entries just above the diagonal on the frame, is `r h(v, f j')`, where `j' = cons 0 (init j)`
is `j` shifted by one place. -/
lemma exists_mem_besselU_eq_eichlerMap {v : 𝔰.BesselIndex → A} [hJ : IsHermitianUnit T.splitGram]
    [TraceOne A] (a : Fin (𝔰.ϱ + 1)) (j : Fin (𝔰.ϱ + 1) → A) (r : A) {m : 𝔰.BesselIndex → A}
    (hm : star v ᵥ* T.splitGram = m) (hj : ∀ b : Fin (𝔰.ϱ + 1), a ≤ b → j b = 0)
    (hm_low : ∀ b : Fin (𝔰.ϱ + 1), b < a → m (𝔰.besselFrame b) = 0) :
    ∃ u : T.G, u ∈ T.besselU ∧
      -- (a) the sum of the entries of `u` at the simple roots
      simpleRootSum u = r * m ∘ 𝔰.besselFrame ⬝ᵥ Fin.cons 0 (init j) ∧
      -- (b) `u` is the Eichler map
      u.val.val = eichlerMap T.splitGram (r • frameImage 1 *ᵥ j) v
          (TraceOne.element * star v ⬝ᵥ T.splitGram *ᵥ v) := by
  -- The vector `x = r • frameImage 1 *ᵥ j` has only `e`-coordinates, as `hj` kills the one at `z`.
  -- So the form `h(x, ·)` reads only `e*`-coordinates, and vanishes at `x` and on the frame.
  set x : 𝔰.BesselIndex → A := r • frameImage 1 *ᵥ j
  set ς : A := TraceOne.element * star v ⬝ᵥ T.splitGram *ᵥ v
  have hx : x = (fun b ↦ r * j b.castSucc) ⊕ᵥ 0 := by
    simp [x, frameImage_one_mulVec, funext_iff, init, hj _ (le_last a)]
  have hx_form : star x ᵥ* T.splitGram =
      (0 ⊕ᵥ (0 ⊕ᵥ fun b ↦ star (r * j b.castSucc)) : 𝔰.BesselIndex → A) := by
    simp [hx, funext_iff, splitGram, vecMul, dotProduct, Matrix.one_apply]
  -- `m (besselFrame c)` is the conjugate of the `e*_c`-coordinate of `v`. For `c ≤ b` either
  -- `a ≤ b`, and `j b = 0`, or `c < a`, and that coordinate is `0`.
  have h_low (b c : Fin 𝔰.ϱ) (hcb : c ≤ b) : j b.castSucc = 0 ∨ v (inr (inr c)) = 0 := by
    refine (le_or_gt a b.castSucc).imp (hj _) fun hb ↦ ?_
    simpa [← hm, splitGram, vecMul, dotProduct, Matrix.one_apply] using hm_low c.castSucc (by grind)
  have hxx : star x ⬝ᵥ T.splitGram *ᵥ x = 0 := by
    simp [hx, splitGram, mulVec, dotProduct]
  have hvx : star v ⬝ᵥ T.splitGram *ᵥ x = 0 := by
    have h_term (b : Fin 𝔰.ϱ) : star (v (inr (inr b))) * (r * j b.castSucc) = 0 := by
      obtain h | h := h_low b b le_rfl <;> simp [h]
    simp [hx, splitGram, mulVec, dotProduct, Matrix.one_apply, h_term]
  have hς : ς + star ς = star v ⬝ᵥ T.splitGram *ᵥ v := by
    simp [ς, star_dotProduct_mulVec_comm hJ.conjTranspose_eq, ← add_mul]
  obtain ⟨u, hu⟩ := exists_unitary_eq_eichlerMap hJ.conjTranspose_eq hxx hvx hς
  refine ⟨u, ?_, ?_, hu⟩
  · -- block by block, the entries on and below the diagonal are those of `1`, by `h_low`
    suffices h_below : ∀ p q : 𝔰.BesselIndex, BesselIndex.level q ≤ BesselIndex.level p →
        eichlerMap T.splitGram x v ς p q = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) p q by
      simpa [mem_besselU, hu] using h_below
    simp [eichlerMap, hx, vecMulVec, BesselIndex.level, splitGram, vecMul, dotProduct,
      Matrix.one_apply, sub_eq_zero]
    -- each product left contains `j b` and `v (e*_c)` with `c ≤ b`, so one factor is zero
    grind [star_zero]
  · have h_entry (b : Fin 𝔰.ϱ) : u.val (𝔰.besselFrame b.castSucc) (𝔰.besselFrame b.succ) =
        r * m (𝔰.besselFrame b.succ) * j b.castSucc := by
      rw [hu, eichlerMap, hx_form, hx, hm]
      -- `b.succ` is the index of `z` or of some `e_c`.
      cases hb : b.succ using lastCases <;> simp [vecMulVec, Matrix.one_apply] <;> grind
    simp only [simpleRootSum, h_entry]
    simp [dotProduct, sum_univ_succ, mul_sum, init, mul_assoc]

end New

/-!
## The idele M, the self-dual character and the level subgroup K(M)

The global data `S` are translated into the terms of the abstract local theory over the pair
`Ô E ⊆ 𝔸f E` of integral and all finite adeles.
-/

/-!
## Strong approximation for 𝖴, rational terms of given reduction, and freeness

* `New.Filling.unipotentChar_eq_of_mem_principalLevel`,
  `New.Filling.exists_rat_approx_unipotentChar_eq`: approximation keeps the character
  `S.unipotentChar`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Terms
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- A unitary γ preserves the form on combinations of frame vectors: γf · y has the same product
with itself as f · y. -/
lemma form_frameImage_mulVec (γ : S.G E) (y : Fin (𝔰.ϱ + 1) → E) :
    star (frameImage γ.val.val *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage γ.val.val *ᵥ y =
      star (frameImage 1 *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage 1 *ᵥ y := by
  rw [frameImage_mulVec γ.val.val, U.form_mulVec_mulVec γ]

/-! ### Vectors shared by two frames and the norm identity -/

/-- If `f · x = γ f · y`, then the `z`-coefficients of `x` and `y` have the same norm. -/
lemma star_mul_last_eq_of_frameImage_eq
    (hxy : frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x =
      frameImage γ.val.val *ᵥ y) :
    star (x 𝔰.top) * x 𝔰.top = star (y 𝔰.top) * y 𝔰.top := by
  -- `γ` is unitary, so `frameImage 1 *ᵥ x` and `frameImage 1 *ᵥ y` have the same norm
  have h_norm := form_frameImage_mulVec γ y
  rw [← hxy] at h_norm
  -- on the span of the frame only the `z`-coordinate contributes, with the factor `-N`
  have h_scaled :
      (S.N : E) * (star (x 𝔰.top) * x 𝔰.top) = S.N * (star (y 𝔰.top) * y 𝔰.top) := by
    simpa [↓frameImage_one_mulVec, middleGram, dotProduct, mulVec, splitGram, mul_left_comm,
      mul_assoc] using h_norm
  exact mul_left_cancel₀ (by simp [Nat.Prime.ne_zero]) h_scaled

/-- If `γ f · y = f · x`, then its products with the frame vanish except the one with `z`, which
is `-N` times the `z`-coefficient of `x`. -/
lemma frameProducts_mulVec_of_frameImage_eq
    (hxy : frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x =
      frameImage γ.val.val *ᵥ y) :
    S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-S.N * x 𝔰.top) := by
  -- the products of `γ f · y = f · x` with the frame are read off from the Gram matrix
  simp only [frameGram_eq_frameImage, ← mulVec_mulVec, ← hxy]
  simp [middleGram, splitGram, frameImage_one_mulVec, funext_iff, mulVec, dotProduct,
    Matrix.one_apply, forall_fin_succ', -mulVec_mulVec]

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then it has no
`e*`-part. -/
lemma frameImage_mulVec_eStar_eq_zero {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (a : Fin 𝔰.ϱ) :
    (frameImage γ.val.val *ᵥ y) (eStar a) = 0 := by
  -- the product with the isotropic vector `e_a` reads off the dual coordinate
  have h_row : (S.frameProducts γ *ᵥ y) a.castSucc = 0 := by simp [h_prod, castSucc_ne_last]
  rw [frameProducts, frameGram_eq_frameImage, ← mulVec_mulVec, ← mulVec_mulVec] at h_row
  generalize frameImage γ.val.val *ᵥ y = t at h_row
  simpa [splitGram, mulVec, dotProduct, Matrix.one_apply, apply_ite star] using h_row

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then `-N` times
its `z`-coordinate is `D`. -/
lemma neg_mul_frameImage_mulVec_z_eq {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) :
    -(S.N * (frameImage γ.val.val *ᵥ y) 𝔰.z) = D := by
  -- the product with `z` reads off the `z`-coordinate, with the factor `-N`
  have h_row : (S.frameProducts γ *ᵥ y) 𝔰.top = D := by simp [h_prod]
  rw [frameProducts, frameGram_eq_frameImage, ← mulVec_mulVec, ← mulVec_mulVec] at h_row
  generalize frameImage γ.val.val *ᵥ y = t at h_row
  simpa [middleGram, splitGram, mulVec, dotProduct, Matrix.one_apply] using h_row

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then at each
infinite place `N` times the squared length of its `X₀`-part is `|D|² - N² |y_z|²`. -/
lemma mul_sum_norm_sq_frameImage_mulVec_eq {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (v : InfinitePlace E) :
    S.N * ∑ i : 𝔰.κ, ‖Φ v ((frameImage γ.val.val *ᵥ y) (𝔰.indexX₀ i))‖ ^ 2 =
      ‖Φ v D‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 := by
  set t : 𝔰.BesselIndex → E := frameImage γ.val.val *ᵥ y
  have h_dual : ∀ a : Fin 𝔰.ϱ, t (eStar a) = 0 := frameImage_mulVec_eStar_eq_zero h_prod
  -- `γ` is unitary, so `t` has the same norm as `frameImage 1 *ᵥ y`. Write this out at the place
  -- `v`; the hyperbolic terms vanish by `h_dual`.
  have h_norm : ∑ i : 𝔰.κ, ‖Φ v (t (𝔰.indexX₀ i))‖ ^ 2 - S.N * ‖Φ v (t 𝔰.z)‖ ^ 2 =
      -(S.N * ‖Φ v (y 𝔰.top)‖ ^ 2) := by
    have h_unitary : star t ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ t =
        star (frameImage 1 *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage 1 *ᵥ y :=
      form_frameImage_mulVec γ y
    rw [frameImage_one_mulVec] at h_unitary
    simpa [middleGram, h_dual, ← ofReal_inj, conj_mul', mul_left_comm _ (S.N : ℂ), sub_eq_add_neg,
      dotProduct, mulVec, splitGram, Matrix.one_apply] using congrArg (Φ v) h_unitary
  have h_D : ‖Φ v D‖ = S.N * ‖Φ v (t 𝔰.z)‖ := by simp [← neg_mul_frameImage_mulVec_z_eq h_prod, t]
  rw [h_D]
  linear_combination (S.N : ℝ) * h_norm

/-- Let γ be any rational element of the unitary group, and let D_l be the leading minors of the
matrix `S.frameProducts γ` of products of the frame (e₁, …, e_ϱ, z) with its image under γ. At every
infinite place v the image of `S.termDisc γ` = |D_{ϱ+1}|² − N²|D_ϱ|², where |x|² means x x̄, equals
its absolute value: it is real and nonnegative. -/
lemma map_termDisc_eq_norm {γ : S.G E} (v : InfinitePlace E) :
    Φ v (S.termDisc γ) = ‖Φ v (S.termDisc γ)‖ := by
  -- Cramer's rule gives `y` with `S.frameProducts γ *ᵥ y = (0, …, 0, det (S.frameProducts γ))` and
  -- last coordinate the leading `ϱ × ϱ` minor; then the norm identity writes
  -- `Φ v (S.termDisc γ)` as `N` times a sum of squares.
  obtain ⟨y, hy, h_last⟩ : ∃ y : Fin (𝔰.ϱ + 1) → E,
      S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (S.frameProducts γ).det ∧
      y 𝔰.top = leadingMinor (S.frameProducts γ) 𝔰.top.castSucc :=
    exists_mulVec_eq_single_det (S.frameProducts γ)
  set q : ℝ := ‖Φ v (S.frameProducts γ).det‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 with hq
  have h_eq : S.N * ∑ i : 𝔰.κ, ‖Φ v ((frameImage γ.val.val *ᵥ y) (𝔰.indexX₀ i))‖ ^ 2 = q :=
    mul_sum_norm_sq_frameImage_mulVec_eq hy v
  have h_nonneg : 0 ≤ q := h_eq.le.trans' (by positivity)
  have h_disc : Φ v (S.termDisc γ) = (q : ℂ) := by
    simp [hq, h_last, mul_pow, frameDisc, mul_conj']
  exact eq_coe_norm_of_nonneg (by rwa [h_disc, zero_le_real])

/-- If `S.termDisc γ` is nonzero, then `γ` has cell rank `ϱ + 1` (`S.HasCellRank` at
`last (𝔰.ϱ + 1)`). First, `NormOnePairOccursFrom (ϱ + 1)` holds vacuously, since no frame index lies
beyond it. Second, the determinant of `S.frameProducts γ` is nonzero. -/
lemma hasCellRank_last (h_disc_ne : S.termDisc γ ≠ 0) : S.HasCellRank (last (𝔰.ϱ + 1)) γ := by
  have h_form : NormOnePairOccursFrom (last (𝔰.ϱ + 1)).val γ :=
    ⟨1, by simp, fun a ha ↦ absurd ha (by simp [a.is_le])⟩
  refine ⟨h_form, fun (h_det : (S.frameProducts γ).det = 0) ↦ ?_, by simp [h_disc_ne]⟩
  -- If `det (S.frameProducts γ) = 0`, then `S.termDisc γ = -N² |D_ϱ|²`, while
  -- `map_termDisc_eq_norm` makes it nonnegative at an infinite place; so it vanishes.
  let v₀ : InfinitePlace E := Classical.ofNonempty
  have h_eval : ‖Φ v₀ (S.termDisc γ)‖ =
      -(S.N * ‖Φ v₀ (leadingMinor (S.frameProducts γ) 𝔰.top.castSucc)‖) ^ 2 := by
    rw [← ofReal_inj, ← map_termDisc_eq_norm]
    simp [frameDisc, h_det, mul_pow, mul_conj']
  have h_zero : ‖Φ v₀ (S.termDisc γ)‖ = 0 := by nlinarith [norm_nonneg (Φ v₀ (S.termDisc γ))]
  exact h_disc_ne (by simpa using h_zero)

/-- Either `S.termDisc γ` is totally positive, and then the matrix of products of the two frames
has a nonzero determinant, or `S.termDisc γ` vanishes. -/
theorem termDisc_pos_or_eq_zero (γ : S.G E) :
    ((∀ v : InfinitePlace E, 0 < Φ v (S.termDisc γ)) ∧ (S.frameProducts γ).det ≠ 0) ∨
      S.termDisc γ = 0 := by
  refine or_iff_not_imp_right.2 fun h_ne ↦
    ⟨fun v ↦ ?_, (hasCellRank_last h_ne).leadingMinor_ne_zero⟩
  rw [map_termDisc_eq_norm, zero_lt_real, norm_pos_iff]
  exact (map_ne_zero (Φ v)).2 h_ne

/-! ### Passing to the infinite and the finite places; the Bessel group; sizes of constants -/

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Link
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Links of isometries, the link isometry Υ_γ, and invariance under `besselU`

Let `γ` be an isometry of the form `T.splitGram`, which is made of `ϱ` hyperbolic planes and a
middle space with Gram matrix `T`. Let `A` be the span of the first `ϱ` basis vectors, and let
`New.frameImage γ` be the image of the frame `(e₁, …, e_ϱ, z)`. The link of `γ` is the set of pairs
of middle coordinates of `t` and `γ⁻¹ t`, for `t` orthogonal to `A` and `γ A`.

A filling `S` over a CM field `E` provides a prime `N = S.N`. Its middle space is `X₀ ⊥ E z_N`,
where `X₀` has an orthonormal basis indexed by `𝔰.κ` and `z = z_N` has the norm `-N`. The positive
space `X₀ ⊥ E z⁺` has the same coordinates, and `z⁺` has the norm `N`. After an exchange of the
`z_N`-coordinates of the two members of each pair (`linkSource`, `linkTarget`), the link is the
graph of an isometry `Υ_γ` (`linkIsometry`) of the positive space. The quantity `termDisc γ`
vanishes if and only if the spans of the frame and of its image under `γ` share a nonzero vector.

## Main definitions and results

* `New.Filling.link_inv_mul_mul_of_mem_besselU`,
  `New.Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU`: the link and `New.frameDisc` are
  unchanged under `γ ↦ u⁻¹ γ u'` with `u`, `u'` in `besselU`.
* `New.NormOnePairOccursFrom.besselU_mul`, `New.NormOnePairOccursFrom.inv`: the norm-one pair
  condition is preserved by left multiplication by `besselU` and by inversion. With the invariance
  of the minors and of `termDisc`, this makes the cells stable (`New.Filling.isStable_hasCellRank`).
* `New.Filling.frameDisc_weylElem_mul`, `New.Filling.link_weylElem_mul_eq_iff`: values on the big
  cell, at `weylElem 𝔰.ϱ p * σ` with `σ` an isometry of the middle space. There the link determines
  `σ`.
* `New.Filling.linkIsometry`, `New.Filling.mem_link_iff_linkIsometry`: the isometry `Υ_γ`, and the
  link as its graph.
* `New.Filling.linkIsometry_frameImage_mulVec`, `New.Filling.mul_dotProduct_comp_indexX₀_eq_sub`:
  the link on combinations of the second frame, and the norm identity that follows.
* `New.Filling.termDisc_eq_zero_iff`: the criterion for the vanishing of `termDisc γ`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix of `ϱ` hyperbolic planes and a middle space with Gram
  matrix `T`. The basis is `e₁, …, e_ϱ`, the middle vectors, `e*₁, …, e*_ϱ` (indices `New.eStar`).
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for this basis.
* `New.Shape.Form.frameGram`: the `(ϱ + 1) × (ϱ + 1)` matrix of the products `h(f_j, γ f_l)` of the
  frame `f` with its image under `γ`, where `h` is the form `T.splitGram`.
* `New.Filling`: arithmetic data over a CM field `E`, among them the prime `S.N`. The matrix
  `S.ratMiddle E` is the Gram matrix of `X₀ ⊥ E z_N`, `S.ratGram` is its `splitGram`, `S.G E` is the
  group of isometries of `S.ratGram`, and `S.frameProducts γ` is the frame Gram matrix of `γ`.
* `New.frameDisc`: for a matrix of size `ϱ + 1` with leading minors `D_l`, the quantity
  `|D_{ϱ+1}|² - N² |D_ϱ|²`. Its value at `S.N` and the frame Gram matrix of `γ` is
  `New.Filling.termDisc γ`.
* `New.NormOnePairOccursFrom j γ`, the condition that a norm-one pair occurs from `j`: there is a
  `c` with `c c̄ = 1` such that, for every frame index `a ≥ j` (counted from `0`), the flags of `f`
  and `γ f` share a vector with leading coefficients `c` and `1` at `a`.
-/

noncomputable section

/-!
## Invariance of links and cells under the unipotent group

A vector `t` is orthogonal to `A` and `γ A` iff the coordinates at the `e*_a` of `t` and `γ⁻¹ t`
vanish. This describes the link in coordinates and gives its invariance under `besselU`.
-/

section StableCells
open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Fintype _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

variable {F : Type*} [CommRing F] [StarRing F] {𝔰 : Shape} {T : Shape.Form 𝔰 F}

/-- Let `f = (e₁, …, e_ϱ, z)` be the frame. The condition `NormOnePairOccursFrom j γ` says that, for
some `c` with `c c̄ = 1` and every index `a ≥ j`, there are combinations of `f` and of `γ f` that
are equal, have no coefficients above `a`, and have the coefficients `c` and `1` at `a`. If it holds
for `γ`, then it holds for `γ⁻¹`. -/
lemma NormOnePairOccursFrom.inv {j : ℕ} {γ : T.G} (h_occurs : NormOnePairOccursFrom j γ) :
    NormOnePairOccursFrom j γ⁻¹ := by
  -- Apply `γ⁻¹` to the shared vector, exchange the two sides and scale by `star c = c⁻¹`.
  obtain ⟨c, hc, h_shared⟩ := h_occurs
  refine ⟨star c, by simpa [mul_comm] using hc, fun a ha ↦ ?_⟩
  obtain ⟨x, y, hxy, hx_lead, hy_lead, h_above⟩ := h_shared a ha
  have hyx : frameImage 1 *ᵥ y = frameImage γ⁻¹.val.val *ᵥ x := by
    simp [frameImage_mulVec γ.val.val⁻¹, hxy, frameImage_mulVec γ.val.val]
  refine ⟨star c • y, star c • x, ?_, by simp [hy_lead], ?_, fun b hb ↦ by simp [h_above b hb]⟩
  · rw [mulVec_smul, mulVec_smul, hyx]
  · simp [hx_lead, mul_comm, hc]

/-- Let `f = frameImage 1` be the frame `(e₁, …, e_ϱ, z)`, and let `frameImage γ` be its image
`γ f`. Suppose `PairOccursAt γ c 1 a` holds for each index `a ≥ j`: some combination of `f` equals
some combination of `γ f`, with no coefficients above `a` and with coefficients `c` and `1` at `a`.
Then for every `y` there are `x` and `y'` with `frameImage 1 *ᵥ x = frameImage γ *ᵥ y'` and
`y' a = y a` for all `a ≥ j`. -/
lemma Filling.exists_frameImage_eq_of_pairOccursAt {γ : T.G} {j : Fin (𝔰.ϱ + 2)} {c : F}
    (h_shared : ∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → PairOccursAt γ c 1 a) (y : Fin (𝔰.ϱ + 1) → F) :
    ∃ x y' : Fin (𝔰.ϱ + 1) → F, (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y' a = y a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y' := by
  -- Descending induction on `j`: the coefficients `Y` of a vector shared at `j` are `1` at `j` and
  -- `0` above, so a multiple of them corrects the entry at `j` and leaves the later ones alone.
  induction j using reverseInduction with
  | last => exact ⟨0, 0, fun a ha ↦ absurd a.is_lt (not_lt.2 ha), by simp⟩
  | cast j ih =>
    obtain ⟨x, z, hzy, hxz⟩ : ∃ x z : Fin (𝔰.ϱ + 1) → F,
        (∀ a : Fin (𝔰.ϱ + 1), j.succ.val ≤ a.val → z a = y a) ∧
        frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ z :=
      ih fun a ha ↦ h_shared a (le_of_lt ha)
    obtain ⟨X, Y, hXY, -, hY_one, h_above⟩ : ∃ X Y : Fin (𝔰.ϱ + 1) → F,
        frameImage 1 *ᵥ X = frameImage γ.val.val *ᵥ Y ∧ X j = c ∧ Y j = 1 ∧
          ∀ b > j, X b = 0 ∧ Y b = 0 := h_shared j le_rfl
    refine ⟨x + (y - z) j • X, z + (y - z) j • Y, fun a ha ↦ ?_, ?_⟩
    · obtain rfl | hlt : j = a ∨ j < a := eq_or_lt_of_le ha
      · simp [hY_one]
      · simp [h_above a hlt, hzy a hlt]
    · simp [mulVec_add, mulVec_smul, hxz, hXY]

/-- Let `γ` satisfy the norm-one pair condition from some `j ≤ ϱ + 1` (for some `c` of norm `1`, the
flags of the frame `f = (e₁, …, e_ϱ, z)` and of `γ f` share a vector with leading coefficients `c`
and `1` at each index `a ≥ j`). Then for every `y` the spans of `f` and `γ f` share a vector whose
coefficients `y'` in `γ f` agree with `y` at the indices `a ≥ j`. -/
lemma Filling.exists_frameImage_eq_of_normOnePairOccursFrom {γ : T.G} {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j γ) (y : Fin (𝔰.ϱ + 1) → F) :
    ∃ x y' : Fin (𝔰.ϱ + 1) → F, (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y' a = y a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ y' :=
  let ⟨_, _, h_shared⟩ := h_occurs
  exists_frameImage_eq_of_pairOccursAt h_shared y

/-- For `u` and `u'` in the unipotent group `besselU`, the quantity `New.frameDisc N`, that is
`|D_{ϱ+1}|² - N² |D_ϱ|²` in the leading minors `D_l`, of the frame Gram matrix is the same for
`u⁻¹ γ u'` as for `γ`. -/
lemma Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU {F : Type} [CommRing F] [StarRing F]
    {T : 𝔰.Form F} {γ u u' : T.G} (hu : u ∈ besselU) (hu' : u' ∈ besselU) (N : F) :
    frameDisc N (T.frameGram (u⁻¹ * γ * u').val) = frameDisc N (T.frameGram γ) := by
  -- The determinant is the last of the leading minors.
  have h_det : det (T.frameGram (u⁻¹ * γ * u').val) = det (T.frameGram γ) :=
    leadingMinor_frameGram_besselU_mul hu hu' ⊤
  simp only [frameDisc, h_det, leadingMinor_frameGram_besselU_mul hu hu']

/-! ### The big cell -/

end New

end StableCells

/-!
## The link as an isometry

The middle form is that of `X₀ ⊥ E z_N`, where `z_N` has the norm `-N`.

A vector `y` orthogonal to `A` and `γ A` gives two classes in `A^⊥ / A = X₀ ⊥ E z_N`, those of `y`
and of `γ⁻¹ y`.
-/

section LinkIsometry

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-! ### The rank of the link and the link isometry -/

/-- The classes in `X₀ ⊥ E z_N` of `y` and `γ⁻¹ y`, for `y` orthogonal to `A` and `γ A`, form a
pair in the link of `γ`. -/
lemma linkMatrix_mulVec_mem_link {γ : S.G E} {y : 𝔰.BesselIndex → E} (hy : y ∈ isotropicPerp γ) :
    linkMatrix γ *ᵥ y ∈ link γ := ⟨y, hy, rfl⟩

/-- The map `linkSource` sends the pair `linkMatrix γ *ᵥ y` of middle blocks of `y` and `γ⁻¹ y` to
`y₀ + λ z⁺`, where `y₀` are the coordinates of `y` in `X₀` (indices `𝔰.indexX₀`) and `λ` is the
coordinate of `γ⁻¹ y` at `z_N` (index `𝔰.z`). -/
lemma linkSource_linkMatrix_mulVec {γ : S.G E} (y : 𝔰.BesselIndex → E) :
    linkSource E 𝔰 (linkMatrix γ *ᵥ y) =
      (y ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ (γ⁻¹.val.val *ᵥ y) 𝔰.z := by
  rw [linkMatrix_mulVec]
  ext (i | i) <;> rfl

/-- The map `linkTarget` sends the pair `linkMatrix γ *ᵥ y` of middle blocks of `y` and `γ⁻¹ y` to
`y₀' + λ' z⁺`, where `y₀'` are the coordinates of `γ⁻¹ y` in `X₀` (indices `𝔰.indexX₀`) and `λ'`
is the coordinate of `y` at `z_N` (index `𝔰.z`). -/
lemma linkTarget_linkMatrix_mulVec {γ : S.G E} (y : 𝔰.BesselIndex → E) :
    linkTarget E 𝔰 (linkMatrix γ *ᵥ y) =
      ((γ⁻¹.val.val *ᵥ y) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ y 𝔰.z := by
  rw [linkMatrix_mulVec]
  ext (i | i) <;> rfl

lemma linkSourceEquiv_apply (γ : S.G E) (p : link γ) : linkSourceEquiv γ p = linkSource E 𝔰 p :=
  rfl

lemma linkTargetEquiv_apply (γ : S.G E) (p : link γ) : linkTargetEquiv γ p = linkTarget E 𝔰 p :=
  rfl

/-- For `p = (y₀ + λ' z_N, y₀' + λ z_N)` in the link of `γ`, the isometry `Υ_γ` sends
`linkSource p = y₀ + λ z⁺` to `linkTarget p = y₀' + λ' z⁺`. -/
lemma linkIsometry_linkSource {γ : S.G E} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) : linkIsometry γ (linkSource E 𝔰 p) = linkTarget E 𝔰 p := by
  rw [← linkSourceEquiv_apply γ ⟨p, hp⟩, ← linkTargetEquiv_apply γ ⟨p, hp⟩, linkIsometry,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- The map `linkSource` sends the link of `γ` onto `X₀ ⊥ E z⁺`. -/
lemma exists_mem_link_linkSource_eq (γ : S.G E) (a : 𝔰.MiddleIndex → E) :
    ∃ p ∈ link γ, linkSource E 𝔰 p = a := by
  obtain ⟨p, hpa⟩ := (linkSourceEquiv γ).surjective a
  exact ⟨p, p.property, (linkSourceEquiv_apply γ p).symm.trans hpa⟩

/-- The map `Υ_γ = linkIsometry γ` preserves the form of the positive space `X₀ ⊥ E z⁺`, whose Gram
matrix is `S.positiveGram`. -/
theorem dotProduct_positiveGram_mulVec_linkIsometry (γ : S.G E) (a b : 𝔰.MiddleIndex → E) :
    star (linkIsometry γ a) ⬝ᵥ S.positiveGram *ᵥ linkIsometry γ b =
      star a ⬝ᵥ S.positiveGram *ᵥ b := by
  obtain ⟨p, hp, rfl⟩ := exists_mem_link_linkSource_eq γ a
  obtain ⟨q, hq, rfl⟩ := exists_mem_link_linkSource_eq γ b
  rw [linkIsometry_linkSource hp, linkIsometry_linkSource hq,
    form_linkSource_eq_form_linkTarget hp hq]

/-! ### The link on the second frame, and the vanishing of `termDisc` -/

/-- Let `S` be a filling over the CM field `E`, with the prime `N = S.N`, and let `γ` lie in
`S.G E`. The columns of `frameImage γ` are the images under `γ` of the frame
`f = (e_1, …, e_ϱ, z_N)`. Let their combination `y = γ f · c` have the products `(0, …, 0, c')` with
`f`. Let `y₀` be the `X₀`-part of `y` and `c_z = c 𝔰.top` the last coefficient. Then
`linkIsometry γ`, the isometry of `X₀ ⊥ E z⁺` read off from the link of `γ`, where `z⁺` has the norm
`N`, sends `y₀ + c_z z⁺` to `-(c' / N) z⁺`. -/
theorem linkIsometry_frameImage_mulVec {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    linkIsometry γ (((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ c 𝔰.top) =
      (0 : 𝔰.κ → E) ⊕ᵥ fun _ : Unit ↦ -(c' / S.N) := by
  -- The classes of `y` and `γ⁻¹ y = f · c` are `y₀ - (c' / N) z_N` and `c_z z_N`.
  set y : 𝔰.BesselIndex → E := frameImage γ *ᵥ c with hy
  have h_coord : y 𝔰.z = -(c' / S.N) := by
    simp [← neg_mul_frameImage_mulVec_z_eq h_products, hy, neg_div, S.N_prime.ne_zero]
  have h_inv : γ⁻¹.val.val *ᵥ y = init c ⊕ᵥ ((0 ⊕ᵥ fun _ : Unit ↦ c 𝔰.top) ⊕ᵥ 0) := by
    simp [← frameImage_one_mulVec, hy, frameImage_mulVec γ.val.val]
  have h_perp : y ∈ isotropicPerp γ := mem_isotropicPerp.2
    ⟨frameImage_mulVec_eStar_eq_zero h_products, fun a ↦ congrFun h_inv (eStar a)⟩
  have h_image := linkIsometry_linkSource (linkMatrix_mulVec_mem_link h_perp)
  rwa [linkSource_linkMatrix_mulVec, linkTarget_linkMatrix_mulVec, h_inv, h_coord] at h_image

/-- Let `S` be a filling over the CM field `E`, with the prime `N = S.N`, and let `γ ∈ S.G E`. Let
`y = frameImage γ *ᵥ c` be a combination of the image `γ f` of the frame `f = (e_1, …, e_ϱ, z)`
whose products with `f`, the vector `S.frameProducts γ *ᵥ c`, are `(0, …, 0, c')`. Let
`y₀ = y ∘ 𝔰.indexX₀` be the part of `y` in the definite summand `X₀`, and `c_z = c 𝔰.top` the
coefficient at `z`. Then `N ⟨y₀, y₀⟩ = c' c̄' - N² c_z c̄_z`. -/
theorem mul_dotProduct_comp_indexX₀_eq_sub {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    S.N * (star ((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⬝ᵥ (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) =
      c' * star c' - S.N ^ 2 * (c 𝔰.top * star (c 𝔰.top)) := by
  set y₀ : 𝔰.κ → E := (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀
  have hN : (S.N : E) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  have h_norm : S.N * (star (c' / S.N) * (c' / S.N)) =
      star y₀ ⬝ᵥ y₀ + S.N * (star (c 𝔰.top) * c 𝔰.top) := by
    let a : 𝔰.MiddleIndex → E := y₀ ⊕ᵥ fun _ : Unit ↦ c 𝔰.top
    have h_form : star (linkIsometry γ a) ⬝ᵥ S.positiveGram *ᵥ linkIsometry γ a =
        star a ⬝ᵥ S.positiveGram *ᵥ a := dotProduct_positiveGram_mulVec_linkIsometry γ a a
    rw [linkIsometry_frameImage_mulVec h_products, dotProduct_positiveGram_mulVec_eq_sum_add,
      dotProduct_positiveGram_mulVec_eq_sum_add] at h_form
    simpa [a, dotProduct] using h_form
  rw [star_div₀, star_natCast] at h_norm
  field_simp at h_norm
  linear_combination -h_norm

/-- Let `f = (e_1, …, e_ϱ, z)` be the frame and let `y = γ f · c` have the products
`S.frameProducts γ *ᵥ c = (0, …, 0, c')` with `f`. Then `y` is a combination of `f` if and only if
its `X₀`-part vanishes. -/
lemma exists_frameImage_eq_iff {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    (∃ x : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ x = frameImage γ *ᵥ c) ↔
      (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀ = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    simp [← hx, ↓frameImage_one_mulVec, funext_iff]
  · intro h_zero
    refine ⟨(frameImage γ *ᵥ c) ∘ 𝔰.besselFrame, ?_⟩
    have h_middle (i : 𝔰.κ) : (frameImage γ *ᵥ c) (𝔰.indexX₀ i) = 0 := congrFun h_zero i
    simp [↓frameImage_one_mulVec, init, frameImage_mulVec_eStar_eq_zero h_products, h_middle,
      funext_iff]

/-- Let `f = (e_1, …, e_ϱ, z)` be the frame. If `y = frameImage γ *ᵥ c` is orthogonal to the whole
frame `f`, that is `S.frameProducts γ *ᵥ c = 0`, then `y` equals `frameImage 1 *ᵥ x` for some `x`,
so it is a combination of `f`. -/
lemma exists_frameImage_eq_of_frameProducts_mulVec_eq_zero {γ : S.G E} {c : Fin (𝔰.ϱ + 1) → E}
    (h_ker : S.frameProducts γ *ᵥ c = 0) :
    ∃ x : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ x = frameImage γ *ᵥ c := by
  have h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top 0 := by rw [h_ker, Pi.single_zero]
  -- The link isometry sends `y₀ + c_z z⁺` to `0`, so this vector and its `X₀`-part `y₀` vanish.
  have h_zero : (((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ c 𝔰.top) = 0 :=
    (linkIsometry γ).map_eq_zero_iff.1
      (by simp [linkIsometry_frameImage_mulVec h_products, funext_iff])
  exact (exists_frameImage_eq_iff h_products).2 (funext fun i ↦ congrFun h_zero (inl i))

/-- Let `S` be a filling over the CM field `E`, with the prime `N = S.N`. Let `f = frameImage 1` be
the frame `(e_1, …, e_ϱ, z)`, and let `frameImage γ` be its image `γ f`. Let `δ` be the determinant
of the matrix of products of `f` with `γ f`, and `δ'` its leading minor of size `ϱ`. Then
`S.termDisc γ = |δ|² - N² |δ'|²` vanishes if and only if there are coefficient vectors `x` and
`y ≠ 0` with `frameImage 1 *ᵥ x = frameImage γ *ᵥ y`. -/
lemma termDisc_eq_zero_iff_exists {γ : S.G E} :
    S.termDisc γ = 0 ↔
      ∃ x y : Fin (𝔰.ϱ + 1) → E, y ≠ 0 ∧ frameImage 1 *ᵥ x = frameImage γ *ᵥ y := by
  by_cases h_det : (S.frameProducts γ).det = 0
  · -- Here `termDisc γ = 0`, and a nonzero vector of the kernel is shared.
    obtain ⟨y, hy, h_ker⟩ := exists_mulVec_eq_zero_iff.2 h_det
    obtain ⟨x, hxy⟩ := exists_frameImage_eq_of_frameProducts_mulVec_eq_zero h_ker
    exact iff_of_true ((termDisc_pos_or_eq_zero γ).resolve_left fun h ↦ h.2 h_det) ⟨x, y, hy, hxy⟩
  -- The last column `c` of the adjugate has the products `(0, …, 0, δ)` and the last entry `δ'`,
  -- so `termDisc γ` is `N ⟨y₀, y₀⟩` for the `X₀`-part `y₀` of `γ f · c`.
  obtain ⟨c, h_products, hc_top⟩ := exists_mulVec_eq_single_det (S.frameProducts γ)
  have h_disc : S.termDisc γ = 0 ↔ (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀ = 0 := by
    rw [termDisc, frameDisc, ← hc_top, ← mul_dotProduct_comp_indexX₀_eq_sub h_products,
      mul_eq_zero_iff_left (Nat.cast_ne_zero.2 S.N_prime.ne_zero)]
    refine ⟨fun h_norm ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, dotProduct_zero]⟩
    -- The space `X₀` is positive.
    have h_zero : (((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⊕ᵥ 0 : 𝔰.MiddleIndex → E) = 0 := by
      refine eq_zero_of_positiveGram_form_eq_zero (S := S) ?_
      rw [dotProduct_positiveGram_mulVec_eq_sum_add]
      simpa [dotProduct] using h_norm
    exact congrFun h_zero (inl i)
  rw [h_disc]
  constructor
  · intro h_zero
    obtain ⟨x, hx⟩ := (exists_frameImage_eq_iff h_products).2 h_zero
    exact ⟨x, c, fun h ↦ h_det (by simpa [h, eq_comm] using h_products), hx⟩
  · -- The coefficients `y` of a shared vector are a multiple of `c`.
    rintro ⟨x, y, hy, hxy⟩
    have h_products' := frameProducts_mulVec_of_frameImage_eq hxy
    let t : E := -S.N * x 𝔰.top / (S.frameProducts γ).det
    have h_multiple : y = t • c := by
      apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (Ne.isUnit h_det))
      rw [h_products', mulVec_smul, h_products, ← Pi.single_smul, smul_eq_mul,
        div_mul_cancel₀ _ h_det]
    have h_zero : (frameImage γ *ᵥ y) ∘ 𝔰.indexX₀ = 0 :=
      (exists_frameImage_eq_iff h_products').1 ⟨x, hxy⟩
    rwa [h_multiple, mulVec_smul, Pi.smul_comp,
      smul_eq_zero_iff_right fun ht ↦ hy (by rw [h_multiple, ht, zero_smul])] at h_zero

/-- The vectors `γ e_1, …, γ e_ϱ, γ z`, the columns of `frameImage γ`, are linearly independent. -/
lemma frameImage_mulVec_eq_zero_iff {γ : S.G E} {y : Fin (𝔰.ϱ + 1) → E} :
    frameImage (𝔰 := 𝔰) γ *ᵥ y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_zero]⟩
  have h_one : frameImage 1 *ᵥ y = 0 :=
    mulVec_injective_of_isUnit γ.val.isUnit (by rw [← frameImage_mulVec, h, mulVec_zero])
  -- The columns of `frameImage 1` are distinct standard basis vectors.
  exact funext fun a ↦ by simpa [mulVec, dotProduct, Matrix.one_apply,
    besselFrame_injective.eq_iff] using congrFun h_one (𝔰.besselFrame a)

end Filling

end New

end LinkIsometry

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.CutoffIntegral
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Bessel kernel and the integral of a class cutoff over the real unipotent group

This file proves that the kernel `New.Filling.besselKernel`, the tensor
`besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions at the infinite places, is continuous.
It bounds the amplitude `New.Filling.amplitude` by the integral of the norms
`New.Filling.amplitudeMajorant`. It then computes the integral of a class cutoff
`S.classCutoff c` over the real unipotent group as `S.unipotentCovolume`. The group is unfolded
one coordinate at a time (`New.Filling.rowCoords`). The integral is then a product of covolumes of
explicit lattices.

## Main definitions and results

* `New.Filling.enorm_amplitude_le`: the norm of the amplitude
  `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of the norm of its integrand.
* `New.Filling.lintegral_classCutoff_eq_unipotentCovolume`: let `E` contain a primitive 5040th
  root of unity and let `S` be admissible. For every class `c` and archimedean point `y`, the
  integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real unipotent group 𝖴_∞, for the
  product of the Haar measures `New.Shape.besselHaar`, is the number `S.unipotentCovolume`.

Notions from other files:
* `New.Filling.besselFn`: for a tuple `i` of coordinates (`New.Filling.BesselCoord`), the product
  over the places `v` of the `i v`-th coordinate of `W side (y v)`.
* `New.Filling.M`, `New.Filling.classUnipotent`: the level M = p₀ p₁, the product of the two primes
  `S.levelPrime`; the rational points u of 𝖴 with h_c⁻¹ u h_c in the principal congruence
  subgroup K(M).
* `New.Shape.Form.besselU`, `New.Shape.Form.besselS`: the group 𝖴 of block upper unitriangular
  isometries, and the Bessel subgroup, which 𝖴 generates together with the unitary group of the
  standard form on κ.
* `New.Filling.IsAdmissible`: the standing hypotheses. The level `sourceLevel` is the preimage of
  K(M), `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the second
  moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`.
* `New.Filling.unipotentCovolume`: an explicit positive number built from M, N, |κ|, ϱ, the
  discriminant of E and the scales of the frame at the infinite places.
-/

/-!
## Continuity of the Bessel kernel and the bound of an amplitude

First facts on the kernel `New.Filling.besselKernel`, the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*`
of Bessel functions at the infinite places. The amplitude `New.Filling.amplitude`, its integral
against the cutoffs `New.Filling.classCutoff`, is bounded by the integral of the norms
`New.Filling.amplitudeMajorant` (`New.Filling.enorm_amplitude_le`).
-/

section AmplitudeBounds

open _root_.Fintype _root_.NumberField

namespace New.Filling

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰} {γ : S.G E}
  {side : FullOrCut}

/-- The norm of `W(y) ⊗ W(γ⁻¹ y)^*` is the product of the norms of the local factors. The factor at
the infinite place `v` is the Bessel function `(S.besselSystem v).besselFn side`, full or cut
according to `side`, and `S.ratToInf γ` is the image in G_∞ of the rational element `γ`. -/
lemma enorm_besselKernel (y : InfinitePlace E → 𝔰.G₁) :
    ‖S.besselKernel side γ y‖ₑ =
      (∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ) *
        ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (((S.ratToInf γ)⁻¹ * y) v)‖ₑ := by
  -- Square both sides: the sum over pairs of tuples of indices of the squared coordinates factors
  -- as a product over the places, for each of the two tensor factors.
  simp only [enorm]
  norm_cast
  rw [← sq_eq_sq₀ zero_le zero_le]
  simp [EuclideanSpace.nnnorm_eq, besselKernel, besselFn, mul_pow, ← Finset.prod_pow, sum_prod_type,
    prod_sum, sum_mul_sum]

/-- The norm of the amplitude `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of
the norm of its integrand. -/
lemma enorm_amplitude_le (c c' : S.Classes) :
    ‖S.amplitude side c c' γ‖ₑ ≤ S.amplitudeMajorant side c c' γ := by
  grw [amplitude, MeasureTheory.enorm_integral_le_lintegral_enorm, enorm_toReal_smul_le,
    amplitudeMajorant]

end New.Filling

end AmplitudeBounds

/-!
## Integral of a class cutoff over the real unipotent group

`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` computes the covolume of the arithmetic
unipotent group `S.classUnipotent c` of a class `c` in the real unipotent group (a copy of
`New.Shape.Form.besselU` at each infinite place, with the Haar measure `New.Shape.besselHaar`): the
cutoff `S.classCutoff c`, whose translates under `S.classUnipotent c` sum to `1`, has integral
`S.unipotentCovolume`.

The group is unfolded one coordinate at a time by `New.Filling.existsUnique_mul_mem_box`. The basis
is e_a, the middle block, e*_a (`New.Shape.BesselIndex`); the coordinates of a unipotent element are
the free entries of each row e_a (positions `New.RealPlace.IsFreeEntry`) and the imaginary part of
its entry at e*_a. Each coordinate is additive once the earlier ones vanish; the integral is then a
product of covolumes of explicit lattices.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.AmplitudeSums
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums of amplitudes over blocks

This file proves convergence, change of weight and the behaviour under the Bessel subgroup of the
block sums `S.amplitudeSum side T c s c'`. The block is the sum, over the rational `γ ∈ T` that lie
over `(c, s, c')` (`New.Filling.termsOver`), of the amplitudes
`∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy`. Here `β_c = S.classCutoff c` is a cutoff for the group
`S.classUnipotent c`, the argument `side : FullOrCut` selects the full or the cut Bessel function
`W`, and `ν = New.Filling.unipotentCovolume`. The listed results assume that `S` is admissible
(`New.Filling.IsAdmissible`).

## Main definitions and results

* `New.Filling.exists_tsum_classCutoff_mul_prod_enorm_le`,
  `New.Filling.tsum_amplitudeMajorant_lt_top`,
  `New.Filling.tsum_lintegral_enorm_besselKernel_sub_cut_le`: the sums are bounded and converge
  absolutely, and cutting `W` changes them little.
* `New.Filling.hasSum_amplitudeSum_of_cutoff`: for stable `T`, any measurable weight with orbit sums
  `1` may replace the product of the cutoffs `S.classCutoff c` and `S.classCutoff c'`.
* `New.Filling.amplitudeSum_mul_mul_inv`, `New.Filling.amplitudeSum_besselU_mul`: moving a block by
  the Bessel subgroup; the unipotent part acts through the character `New.Filling.unipotentChar`.
* `New.Filling.amplitudeSum_eq_zero_of_not_agrees`: the block of a stable set vanishes unless `s`
  agrees.
* `New.Filling.amplitudeSum_besselS_one_eq_ite`: for the full Bessel function only, at `s = 1` the
  Bessel subgroup contributes `S.unipotentCovolume` times the identity if `c = c'`, and `0`
  otherwise.

Notions from other files:
* `New.Filling.latticeStabilizer`, `New.Filling.reduction`, `New.Filling.ResidueGL`: the group K of
  integral elements of the finite adelic unitary group, and its reduction modulo the chosen places
  above p₀ and p₁, with values in the product `ResidueGL` of the general linear groups over the
  residue fields. The kernel is K(M) = `New.Filling.principalLevel`.
* `New.Filling.termsOver`: a rational `γ` is a term over `(c, s, c')` if h_c⁻¹ γ h_c' lies in K and
  has reduction `s`; here h_c = `S.classRep c` represents the class `c`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselS`, `New.Filling.IsStable`: the group 𝖴 of block
  upper unitriangular isometries, and the Bessel subgroup, which 𝖴 generates together with the
  unitary group of the standard form on κ; a set `T` of rational elements is stable if
  multiplication on either side by rational points of 𝖴 does not affect membership in `T`.
* `New.Filling.IsAdmissible`: the standing hypotheses. The level `sourceLevel` is the preimage of
  K(M), `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the second
  moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`.
* `New.Filling.classUnipotent`, `New.Filling.unipotentCovolume`: the rational points u of 𝖴 with
  h_c⁻¹ u h_c in the principal congruence subgroup K(M); an explicit positive number built from M,
  N, |κ|, ϱ, the discriminant of E and the scales of the frame at the infinite places.

## Relation to the literature

The results on block sums belong to two steps: the bound for the second moment of the Poincaré
series (`New.Spanning.Unfolding.Moments`, which lists related work) and the bound for degenerate
terms and pairs with different links (`New.Spanning.RemainingTerms.Sum`).
-/

section AmplitudeSums

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New.Filling

section GeneralBlocks

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : Filling E 𝔰} {side : FullOrCut}

/-! ### Preliminaries on cutoffs, the kernel, sums by layers and majorants -/

/-- The rational points of the Bessel subgroup `besselS` form a stable set: multiplying on either
side by rational points of `besselU` does not affect membership in `besselS`. -/
lemma isStable_besselS : S.IsStable (S.ratMiddle E).besselS := by
  simp +contextual [IsStable, mul_mem_cancel_right, mul_mem_cancel_left]

/-- Let `besselKernel γ y` be the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions. Let
`u`, `u'` lie in the unipotent subgroup `besselU` of `(S.ratMiddle E).G`, the group `S.G E` of
rational isometries of the form with middle Gram matrix `S.ratMiddle E`. Then the kernel at
`(u γ u'⁻¹, u y)` is `ψ(u)⁻¹ ψ(u')` times the kernel at `(γ, y)`. Here `ψ` is `unipotentChar`
applied to the finite-adelic images `ratToFin u` and `ratToFin u'`. -/
lemma besselKernel_besselU_mul {u u' : (S.ratMiddle E).G} (hu : u ∈ besselU) (hu' : u' ∈ besselU)
    (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
    S.besselKernel side (u * γ * u'⁻¹) (S.ratToInf u * y) =
      ((S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin u')) •
        S.besselKernel side γ y := by
  -- Apply `besselFn_ratToInf_mul` in both factors; conjugation inverts the second character, of
  -- modulus `1`.
  ext p
  have h_arg : (S.ratToInf (u * γ * u'⁻¹))⁻¹ * (S.ratToInf u * y) =
      S.ratToInf u' * ((S.ratToInf γ)⁻¹ * y) := by
    simp [mul_assoc]
  have h_conj : starRingEnd ℂ (S.unipotentChar (S.ratToFin u')) =
      (S.unipotentChar (S.ratToFin u'))⁻¹ := by simp [unipotentChar, ← inv_eq_conj]
  simp only [besselKernel, PiLp.smul_apply, h_arg, besselFn_ratToInf_mul hu,
    besselFn_ratToInf_mul hu']
  simp [h_conj]
  ring

section Majorant

variable {w : InfinitePlace E → 𝔰.G₁ → ℝ≥0∞} {a : InfinitePlace E → ℝ≥0∞}

/-- At each infinite place `v` let the function `w v` be a decay majorant (`IsDecayMajorant`) of the
Bessel functions: it bounds their norm times the scaled length to the power `3 * r ^ 3 * f`, where
`r` is the rank of `G₁` and `f` the number of infinite places. Then the product over the places of
the norms, times the product `scaledBesselLengthProd` of the scaled lengths to the power
`2 * (r ^ 3 * f)`, is at most the product of the `w v`. -/
lemma pow_mul_prod_enorm_le_majorant
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v))
    (y : InfinitePlace E → 𝔰.G₁) :
    ENNReal.ofReal (S.scaledBesselLengthProd y) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
      ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ ≤
      ∏ v : InfinitePlace E, w v (y v) := by
  refine (le_mul_of_one_le_left' (one_le_pow₀ ?_)).trans (pow_mul_pow_mul_prod_enorm_le hw y)
  exact one_le_ofReal.2 (one_le_scaledBesselLengthProd y)

end Majorant

variable [S.IsAdmissible]

/-! ### Convergence and the tail bound -/

/-! At each place the Bessel functions lie below an invariant majorant `w v`, bounded by a constant
`a v`, with the power `3 i` of the scaled length to spare, `i = r ^ 3 f`. At `γ⁻¹ y` the power `i`
makes the sum over `γ` converge; at `y` we unfold `classCutoff c` and integrate `w`. The power `2 i`
that is left at both points gains `b ^ (-2 i)` where the cut acts, and this beats all the losses. -/

variable [HasPrimitiveRoot5040 E]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `S` be admissible, and let `γ` run over the elements of `T` that are terms over `(c, s, d)`,
for all classes `d`. The sum of the integrals `∫ β_c(y) β_d(γ⁻¹ y) ‖W(y) ⊗ W(γ⁻¹ y)^*‖ dy`
(`amplitudeMajorant`) is finite. -/
theorem tsum_amplitudeMajorant_lt_top (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), S.amplitudeMajorant side c d γ < ∞ := by
  choose w a hw using fun v : InfinitePlace E ↦ (S.besselSystem v).isCutPair.exists_majorant
  have h_majorant (y : InfinitePlace E → 𝔰.G₁) :
      ∏ v, ‖(S.besselSystem v).besselFn side (y v)‖ₑ ≤ ∏ v, w v (y v) :=
    (le_scaledBesselLengthProd_pow_mul y _ _).trans (pow_mul_prod_enorm_le_majorant hw y)
  have h_decay (z : InfinitePlace E → 𝔰.G₁) : ∏ v, ‖(S.besselSystem v).besselFn side (z v)‖ₑ ≤
      (∏ v, a v) * .ofReal ((S.scaledBesselLengthProd z)⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) :=
    (le_scaledBesselLengthProd_pow_mul z _ _).trans (pow_mul_prod_enorm_le_bound hw z)
  calc
    _ ≤ ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), ∫⁻ y : InfinitePlace E → 𝔰.G₁,
          S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
            ((∏ v, w v (y v)) * ((∏ v, a v) * .ofReal
              ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^
                (𝔰.r ^ 3 * numInfPlaces E)))) := by
      simp_rw [amplitudeMajorant, enorm_besselKernel]
      grw [h_majorant, h_decay]
    _ ≤ .ofReal S.unipotentCovolume * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) *
          (.ofReal (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * card S.BesselCoord) :=
      tsum_lintegral_classCutoff_mul_majorant_le T c s hw
    _ < ∞ := by finiteness

/-- For admissible `S`, the amplitudes of the elements of `T` over `(c, s, c')` are summable. -/
lemma summable_amplitude (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Summable fun γ : ↥(T ∩ S.termsOver c s c') ↦ S.amplitude side c c' γ := by
  refine .of_enorm (ne_of_lt ?_)
  grw [enorm_amplitude_le]
  exact (ENNReal.le_tsum c').trans_lt (tsum_amplitudeMajorant_lt_top T c s)

/-! ### Change of weight and moving blocks -/

end GeneralBlocks

/-! ### The identity block -/

end New.Filling

end AmplitudeSums
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Climbing
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Residue lifts, lattice charts and common flag vectors: which filling terms contribute

This file sorts the terms of the second moment of the filling theorem and shows which of them
contribute. Common vectors of two flags are moved up the flags by elementary linear algebra.

## Main definitions and results

* `New.Filling.mem_congruenceGL_iff_isIntMatrix_scaleAt`: for an integral idele `p` that is a unit
  at one of each pair of conjugate places, a unitary `k` is integral with row `o` congruent to that
  of `1` modulo `p` iff `k - 1` stays integral after dividing row `o` by `p` and column `o` by `p̄`.
* `New.Filling.inclHFin_mem_latticeStabilizer_iff`: `S.inclHFin k` is integral iff `k` is integral
  and its row `k₀` is congruent to that of `1` modulo `S.piN`.
* `New.Filling.MeetsAt`, `New.Filling.fixer`, `New.Filling.IsOpenElement`,
  `New.Filling.InScalarCoset`: the meeting places, and the subsets of the finite group.
* `New.Filling.amplitudeSum_eq_zero_of_not_charsAgree`: a stable set of terms none of which agrees
  contributes `0`.
* `New.Filling.mul_star_eq_and_pairOccursAt_of_le`,
  `New.Filling.exists_pairOccursInColumnsAt_top_of_meetsAt`: when the characters agree, the leading
  coefficients of a common vector of two flags have equal norms and recur at all higher indices over
  `E`; modulo a place above `M` where the flags meet, some pair not both zero occurs at the top
  index.
* `New.Filling.CharsAgree.exists_hasCellRank`: a term with agreeing characters and discriminant `0`
  has a cell rank.

Notions from other files:
* `S : New.Filling E 𝔰`: the filling data over the CM field `E`; `S.chosenPlaces i` is a set of
  places of `E` of norm the prime `S.levelPrime i` (`i = 0, 1`). The places above `M` are these and
  their conjugates, indexed by pairs `(w, false)` and `(w, true)`.
* `S.latticeStabilizer`, `S.reduction`, `S.ResidueGL`: the integral elements of the finite adelic
  unitary group, and their reduction to the product of the general linear groups over the residue
  fields `ResField w` at the chosen places.
* `New.frameImage γ`: the columns of `γ` at the indices of the frame `f = (e₁, …, e_ϱ, z)`; so
  `frameImage 1` is the frame itself.
* `S.CharsAgree γ`, for rational `γ`: the character `S.unipotentChar` takes equal values on rational
  `u`, `u'` in `besselU` with `u γ = γ u'`. `S.Agrees s` is the analogue for `s` in `S.ResidueGL`.
* `besselH`, `besselU`, `besselS`: the unitary group of `X₀`, the unipotent group of the frame, and
  the Bessel subgroup that they generate.
* `Ô E`, `𝔸f E`: the integral finite adeles and the finite adeles of `E`.

## Relation to the literature

Take a rational element under which the unipotent character of the Poincaré series agrees with its
conjugate. For such an element, a vector shared by the standard frame and its image forces a
norm-one pair to occur. Take an integral adelic element k whose reduction modulo M agrees, and two
integral vectors orthogonal, in the standard form, to all vectors of f and kf but the last of each
(f is the frame). If the determinant δ of their products with these two last vectors is a finite
idele, the norm of the product of the primes over M where the span of f meets that of kf is at most
the index of δÔ in Ô (`New.Filling.meetNorm_le_genIndex_det`). This sorts the terms of the unfolded
second moment. Related work: Friedberg, Poincaré series for GL(n), 1987; Y. Liu, Relative trace
formulae toward Bessel and Fourier–Jacobi periods, 2014; Furusawa–Shalika, Central critical values
of degree four L-functions for GSp(4), Mem. AMS 782, 2003.
-/

noncomputable section

/-! ## Residues, meeting places, fixed vectors and open elements -/

/-!
## The group U(X₀) in the lattice basis: integrality, reduction, class sums

The unitary group `New.Gf E 𝔰.κ` of the standard form on `X₀`, with basis indexed by `𝔰.κ`, over
the finite adeles embeds, by `New.Filling.inclHFin`, in the larger unitary group of the filling data
`S` (`New.Filling`). The larger group is written in the basis of a lattice that involves the idele
`S.piN` of norm `S.N` at the index `𝔰.k₀`.

`New.IsIntMatrix` says that a matrix has entries in a subring; `scaleAt p k₀` is the diagonal
matrix with `p` at `k₀` and `1` elsewhere; `congruenceGL M e` is the group of integral invertible
matrices whose rows `e i` are congruent to those of `1` modulo `M`.
-/

/-! ## Terms that do not agree contribute `0` -/

namespace New.Filling
open _root_.MulAction _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.MeasureTheory _root_.MeasureTheory
open scoped _root_.Classical
open _root_.NumberField (InfinitePlace)

/-- Let `a x • x` be a chosen representative of the orbit of `x` under the group `H`. A sum over
`u : H` that is restricted to those `u` for which `u • x` is the representative is a sum over the
stabilizer of the representative, shifted by `a x`. -/
lemma tsum_indicator_smul_eq_tsum_stabilizer {H X : Type*} [Group H] [MulAction H X] {a : X → H}
    (ha : ∀ x : X, a x • x = (Quotient.mk (orbitRel H X) x).out) (f : X → H → ENNReal) (x : X) :
    ∑' u : H, {z : X | z = a z • z}.indicator 1 (u • x) * f (u • x) u =
      ∑' u : stabilizer H (a x • x), f (a x • x) (u * a x) := by
  have h_mem (u : H) : u • a x • x = a (u • a x • x) • u • a x • x ↔ u • a x • x = a x • x := by
    rw [ha (u • a x • x), ← mul_smul, Quotient.sound (s := orbitRel H X) (mem_orbit x _), ← ha]
  calc _ = ∑' u : H, {z : X | z = a z • z}.indicator 1 ((u * a x) • x) *
        f ((u * a x) • x) (u * a x) := ((Equiv.mulRight (a x)).tsum_eq _).symm
    _ = ∑' u : H, (stabilizer H (a x • x) : Set H).indicator
        (fun u : H ↦ f (a x • x) (u * a x)) u :=
      tsum_congr fun u ↦ by simp +contextual [indicator_apply, mul_smul, h_mem]
    _ = _ := (tsum_subtype _ _).symm

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Let the characters of the rational element `γ` not agree (`¬S.CharsAgree γ`): the character
`S.unipotentChar` takes different values on some rational `u`, `u'` in the Bessel unipotent group
`besselU` with `u γ = γ u'`. For `c` in `S.Classes`, the double cosets
`U(X₀)(E⁺) \ U(X₀)(𝔸_f) / sourceLevel`, `S.classUnipotent c` is a congruence subgroup of the
rational points of `besselU`. Let `Γ` be the stabilizer in it of the coset
`γ · S.classUnipotent c'`, mapped by `S.ratToInf` to the product over the infinite places of the
complex unitary group `𝔰.G₁`. Let `Γ` be discrete and `β` a cutoff for it. Then the kernel
`S.besselKernel side γ y = W(y) ⊗ W(γ⁻¹ y)^*` has integral `0` against `β`; here `W` is the Bessel
function or its cut, according to `side`. -/
lemma integral_besselKernel_eq_zero_of_not_charsAgree {γ : S.G E} (side : FullOrCut)
    (hγ : ¬S.CharsAgree γ) {c c' : S.Classes} {Γ : Subgroup (InfinitePlace E → 𝔰.G₁)}
    (hΓ : Γ = (stabilizer (S.classUnipotent c) (γ : S.G E ⧸ S.classUnipotent c')).map
      (S.ratToInf.domRestrict (S.classUnipotent c))) [DiscreteTopology Γ]
    {β : (InfinitePlace E → 𝔰.G₁) → ENNReal} (hβ : IsCutoff (H := Γ) Measure.count β) :
    ∫ y : InfinitePlace E → 𝔰.G₁, (β y).toReal • S.besselKernel side γ y = 0 := by
  -- The kernel is invariant under `Γ`, so this is its integral over the quotient by `Γ`; and some
  -- `u` twists the kernel by a scalar `≠ 1`.
  obtain ⟨u, hu, u', hu', h_comm, h_ne⟩ : ∃ u ∈ besselU, ∃ u' ∈ besselU, u * γ = γ * u' ∧
      S.unipotentChar (S.ratToFin u) ≠ S.unipotentChar (S.ratToFin u') := by
    simpa [CharsAgree] using hγ
  have h_inv (g : Γ) (y : InfinitePlace E → 𝔰.G₁) :
      S.besselKernel side γ (g • y) = S.besselKernel side γ y := by
    subst hΓ
    obtain ⟨_, k, hk, rfl⟩ := g
    have h_conj : γ⁻¹ * (k * γ) ∈ S.classUnipotent c' := QuotientGroup.eq.1 hk.symm
    have h_shift : S.besselFn side ((S.ratToInf γ)⁻¹ * (S.ratToInf k * y)) =
        S.besselFn side ((S.ratToInf γ)⁻¹ * y) := by
      simpa [mul_assoc] using besselFn_mul_of_mem_classUnipotent ⟨_, h_conj⟩ ((S.ratToInf γ)⁻¹ * y)
    simp [besselKernel, besselFn_mul_of_mem_classUnipotent k, h_shift]
  have h_twist (y : InfinitePlace E → 𝔰.G₁) : S.besselKernel side γ (S.ratToInf u * y) =
      ((S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin u')) •
        S.besselKernel side γ y := by
    rw [← besselKernel_besselU_mul hu hu', mul_inv_eq_of_eq_mul h_comm]
  rw [← hβ.integral_orbitMeasure h_inv]
  exact integral_quotMeasure_eq_zero_of_twist volume (fun g hg ↦ h_inv ⟨g, hg⟩)
    continuous_besselKernel (by simp [unipotentChar]) (mt eq_of_inv_mul_eq_one h_ne) h_twist

/-- Let `E` contain a primitive root of unity of order `5040`, let the filling data satisfy the
standing hypotheses `S.IsAdmissible`, and let `T` be a set of rational elements that is stable under
multiplication by the unipotent group `besselU` on both sides. Suppose that no `γ` in `T` has
agreeing characters: for each `γ` in `T` the character `S.unipotentChar` takes different values on
some rational `u`, `u'` in `besselU` with `u γ = γ u'`. Then `S.amplitudeSum side T c s c' = 0`.
This is the sum of the amplitudes of the `γ` in `T` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, where `h_c`, `h_c'` represent the classes `c`, `c'`. -/
lemma amplitudeSum_eq_zero_of_not_charsAgree [HasPrimitiveRoot5040 E]
    [S.IsAdmissible] {side : FullOrCut} {T : Set (S.G E)}
    (hT : S.IsStable T) (h_not_agree : ∀ γ ∈ T, ¬S.CharsAgree γ) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) : S.amplitudeSum side T c s c' = 0 := by
  -- The sum may be computed with any weight of sum `1` on the orbits of
  -- `S.classUnipotent c × S.classUnipotent c'`. Take one adapted to the stabilizers of the cosets
  -- `γ · S.classUnipotent c'`; then the term of each `γ` is a multiple of an integral that
  -- vanishes. `φ x` is a cutoff for the stabilizer of the coset `x` acting at the infinite places.
  let Γ (x : S.G E ⧸ S.classUnipotent c') : Subgroup (InfinitePlace E → 𝔰.G₁) :=
    (stabilizer (S.classUnipotent c) x).map (S.ratToInf.domRestrict (S.classUnipotent c))
  have h_cutoff (x : S.G E ⧸ S.classUnipotent c') : ∃ β : (InfinitePlace E → 𝔰.G₁) → ENNReal,
      Measurable β ∧ (∀ y, ∑' u : stabilizer (S.classUnipotent c) x, β (S.ratToInf u * y) = 1) ∧
        DiscreteTopology (Γ x) ∧ IsCutoff (H := Γ x) Measure.count β :=
    S.exists_cutoff_classUnipotent (stabilizer (S.classUnipotent c) x)
  choose φ hφ_meas hφ_sum h_discrete hφ_cutoff using h_cutoff
  -- `a x • x` is a chosen representative of the orbit of the coset `x` under `S.classUnipotent c`.
  have h_rep (x : S.G E ⧸ S.classUnipotent c') : ∃ u : S.classUnipotent c,
      u • x = (Quotient.mk (orbitRel (S.classUnipotent c) (S.G E ⧸ S.classUnipotent c')) x).out :=
    Quotient.mk_out (s := orbitRel (S.classUnipotent c) (S.G E ⧸ S.classUnipotent c')) x
  choose a ha using h_rep
  let reps : Set (S.G E ⧸ S.classUnipotent c') := {x | x = a x • x}
  let wt (γ : S.G E) : (InfinitePlace E → 𝔰.G₁) → ENNReal :=
    (S.classCutoff c' (S.ratToInf γ)⁻¹ * reps.indicator 1 γ) • φ γ
  have h_wt (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
      ∑' u : S.classUnipotent c × S.classUnipotent c',
        wt (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1 := by
    let x : S.G E ⧸ S.classUnipotent c' := γ
    have coe_mul (u : S.classUnipotent c) : (↑(u * γ) : S.G E ⧸ S.classUnipotent c') = u • x := rfl
    calc _ = ∑' u : S.classUnipotent c, reps.indicator 1 (u • x) * φ (u • x)
           (S.ratToInf u * y) := by
          simp [wt, tsum_classCutoff_eq_one, coe_mul, ENNReal.tsum_prod', ENNReal.tsum_mul_right]
      _ = ∑' u : stabilizer (S.classUnipotent c) (a x • x),
            φ (a x • x) (S.ratToInf (u * a x : S.classUnipotent c) * y) :=
          tsum_indicator_smul_eq_tsum_stabilizer ha (fun z u ↦ φ z (S.ratToInf u * y)) x
      _ = 1 := by
          simpa only [Subgroup.coe_mul, map_mul, mul_assoc]
            using hφ_sum (a x • x) (S.ratToInf (a x) * y)
  have h_wt_meas (γ : S.G E) : Measurable (wt γ) := (hφ_meas γ).const_smul _
  obtain ⟨h_hasSum, -⟩ :=
    hasSum_amplitudeSum_of_cutoff (side := side) hT c s c' wt (fun γ _ ↦ h_wt γ) h_wt_meas
  refine h_hasSum.unique (hasSum_zero.congr_fun ?_)
  rintro ⟨γ, hγ, -⟩
  have h_zero : ∫ y : InfinitePlace E → 𝔰.G₁, (φ γ y).toReal • S.besselKernel side γ y = 0 :=
    integral_besselKernel_eq_zero_of_not_charsAgree side (h_not_agree γ hγ) rfl (hφ_cutoff γ)
  simp [wt, mul_smul, integral_smul, h_zero]

end New.Filling

/-!
## Common vectors of two flags

Two matrices `P`, `P'` with columns indexed by `Fin (n + 1)` give two flags, spanned by the first
columns. A common vector is a relation `P *ᵥ x = P' *ᵥ y`. Indices start at `0`.
-/

namespace New
open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin

variable {F ι : Type*} [Field F] {n : ℕ} {P P' : Matrix ι (Fin (n + 1)) F}
  {x y : Fin (n + 1) → F} {μ μ' : F} {j l : Fin (n + 1)}

/-- Every pair of coordinate vectors `x`, `y` has a top index. -/
lemma exists_isTopIndex (x y : Fin (n + 1) → F) : ∃ j : Fin (n + 1), IsTopIndex x y j :=
  ⟨_, isLeast_csInf ⟨last n, fun b hb ↦ absurd hb b.le_last.not_gt⟩⟩

/-- If `x ≠ 0` and `j` is the least index above which `x` and `y` vanish, then `x j` and `y j` are
not both `0`. -/
lemma IsTopIndex.ne_zero_or_ne_zero (h_top : IsTopIndex x y j) (hx : x ≠ 0) :
    x j ≠ 0 ∨ y j ≠ 0 := by
  by_contra! h_zero
  have h_from (b : Fin (n + 1)) (hb : j ≤ b) : x b = 0 ∧ y b = 0 := by
    obtain rfl | h_lt := hb.eq_or_lt
    exacts [h_zero, h_top.1 b h_lt]
  cases j using Fin.cases with
  | zero => exact hx (funext fun b ↦ (h_from b b.zero_le).1)
  | succ i =>
    exact i.castSucc_lt_succ.not_ge (h_top.2 fun b hb ↦ h_from b (castSucc_lt_iff_succ_le.1 hb))

/-- Suppose that whenever `μ`, `μ'` are the coefficients at an index of a common vector of the flags
of `P` and `P'`, they are so at the next index. Then coefficients at `j` are coefficients at every
`l ≥ j`. -/
lemma PairOccursInColumnsAt.of_le
    (h_step : ∀ i : Fin n,
      PairOccursInColumnsAt P P' μ μ' i.castSucc → PairOccursInColumnsAt P P' μ μ' i.succ)
    (h_start : PairOccursInColumnsAt P P' μ μ' j) (hjl : j ≤ l) :
    PairOccursInColumnsAt P P' μ μ' l := by
  induction l using Fin.induction with
  | zero => rwa [Fin.le_zero_iff.1 hjl] at h_start
  | succ i ih =>
    obtain rfl | h_lt := hjl.eq_or_lt
    exacts [h_start, h_step i (ih (le_castSucc_iff.2 h_lt))]

/-- If every linear form `m` that kills the columns of index below `j` of `P` and `P'` takes the
same value on `μ` times column `j` of `P` and `μ'` times column `j` of `P'`, then some vector lies
in the span of the columns of index at most `j` of both `P` and `P'`, with coefficients `μ`, `μ'` at
`j`. -/
lemma pairOccursInColumnsAt_of_forall_mul_vecMul_eq [Fintype ι]
    (h_forms : ∀ m : ι → F, (∀ b < j, (m ᵥ* P) b = 0) → (∀ b < j, (m ᵥ* P') b = 0) →
      μ * (m ᵥ* P) j = μ' * (m ᵥ* P') j) : PairOccursInColumnsAt P P' μ μ' j := by
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_mulVec_eq_of_annihilator P P' (Set.Iio j) (Set.Iio j)
    (Pi.single j μ) (Pi.single j μ') fun m hm hm' ↦ by simpa [mul_comm] using h_forms m hm hm'
  exact ⟨x, y, hxy, by simp [hx], by simp [hy],
    fun b hb ↦ by simp [hx b hb.not_gt, hy b hb.not_gt, hb.ne']⟩

/-- Let `w` vanish up to the index `i` and `x` above it. The vector `cons 0 (init x)` is `x` shifted
up by one index, so only one term remains in the sum of the products `w (b + 1) * x b`. -/
lemma dotProduct_cons_zero_init {R : Type*} [CommRing R] {w x : Fin (n + 1) → R} {i : Fin n}
    (hw : ∀ b < i.succ, w b = 0) (hx : ∀ b > i.castSucc, x b = 0) :
    w ⬝ᵥ cons 0 (init x) = x i.castSucc * w i.succ := by
  rw [dotProduct, sum_univ_succ, cons_zero, mul_zero, zero_add,
    Fintype.sum_eq_single i fun b hb ↦ ?_, cons_succ, init, mul_comm]
  obtain h_lt | h_gt := hb.lt_or_gt
  · simp [hw b.succ (succ_lt_succ_iff.2 h_lt)]
  · simp [init, hx b.castSucc (castSucc_lt_castSucc_iff.2 h_gt)]

end New

/-!
## Moving common vectors up the flags over `E`

Here `f = frameImage 1` is the frame `(e₁, …, e_ϱ, z)` and `γ f = frameImage γ` its image under the
rational element `γ`. The predicate `PairOccursAt γ` is `PairOccursInColumnsAt` for these two
matrices.
-/

namespace New.Filling
open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.Set _root_.Set
open scoped _root_.Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}

/-- One step up the flags of the frame `f = (e₁, …, e_ϱ, z)`, the basis vectors at the indices
`𝔰.besselFrame`, and of its image `γ f`. Let the characters of the rational element `γ` agree:
`S.unipotentChar` takes equal values on rational `u`, `u'` in the unipotent group `besselU` with
`u γ = γ u'`. Suppose that `f x = γ f y` for coordinates `x`, `y` that vanish above `j` and equal
`μ`, `μ'` at `j`. Then `f x' = γ f y'` for some `x'`, `y'` that vanish above `j + 1` and equal `μ`,
`μ'` at `j + 1`. -/
lemma pairOccursAt_succ (h_agree : S.CharsAgree γ) {μ μ' : E} (j : Fin 𝔰.ϱ)
    (h_occurs : PairOccursAt γ μ μ' j.castSucc) : PairOccursAt γ μ μ' j.succ := by
  obtain ⟨x, y, hxy, rfl, rfl, h_above⟩ := h_occurs
  have hx : ∀ b ≥ j.succ, x b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).1
  have hy : ∀ b ≥ j.succ, y b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).2
  -- It suffices that every form `m` that kills `f b` and `γ f b` for `b ≤ j` takes the same value
  -- on `μ f (j + 1)` and `μ' γ f (j + 1)`. These values are sums over the shifted coordinates.
  refine pairOccursInColumnsAt_of_forall_mul_vecMul_eq fun m hm hm' ↦ ?_
  rw [← dotProduct_cons_zero_init hm hx, ← dotProduct_cons_zero_init hm' hy]
  -- Two elements of `E` are equal once `ψf` agrees on all their multiples by `t : E`.
  refine (algebraMap E (𝔸f E)).injective (eq_of_forall_ψf_mul_eq
    (denseRange_algebraMap_finAdele.eq fun t ↦ ?_))
  -- `v` represents the form `m ᵥ* γ`, so `γ *ᵥ v` represents `m`.
  obtain ⟨v, hv⟩ := exists_star_vecMul_eq S.ratGram (m ᵥ* γ)
  have hγv : star (γ *ᵥ v) ᵥ* S.ratGram = m ᵥ* 1 := by
    rw [star_mulVec, vecMul_vecMul, ← U.form_mul_inv_eq, ← vecMul_vecMul, hv]
    simp
  -- The Eichler maps `u` along `r • x` and `w` along `r • y` lie in `besselU`; the factor `r`
  -- cancels the constants in the character. As `x`, `y` give the same vector, `u * γ = γ * w`.
  let r : E := S.M * S.deltaE * -t
  obtain ⟨u, hu, hu_sum, hu_eichler⟩ := exists_mem_besselU_eq_eichlerMap j.succ x r hγv hx hm
  obtain ⟨w, hw, hw_sum, hw_eichler⟩ := exists_mem_besselU_eq_eichlerMap j.succ y r hv hy hm'
  have h_comm : u * γ = γ * w := by
    ext : 2
    simp [hu_eichler, hw_eichler, hxy, ext_iff_mulVec, U.form_mulVec_mulVec, ← mulVec_mulVec,
      frameImage_mulVec γ.val.val, eichlerMap_mulVec, mulVec_sub, mulVec_add, mulVec_smul]
  -- So the agreement of the characters at `u` and `w` is the claim.
  have coeHom_apply (c : Circle) : Circle.coeHom c = c := rfl
  have h_char (z : S.G E) (d : E) (hz : simpleRootSum z = r * d) :
      S.unipotentChar (S.ratToFin z) = ψf E (algebraMap E (𝔸f E) t * algebraMap E (𝔸f E) d) := by
    simp [hz, r, unipotentChar, ideleM, selfDualChar, ratToFin, simpleRootSum_adelicToFin,
      ← map_mul, mul_assoc, Nat.Prime.ne_zero, coeHom_apply]
  exact Circle.ext ((h_char u _ hu_sum).symm.trans
    ((h_agree u hu w hw h_comm).trans (h_char w _ hw_sum)))

/-- Let the characters of `γ` agree. If `μ`, `μ'` are the coefficients at `j` of a common vector of
the flags of the frame `f` and of `γ f`, they are the coefficients of a common vector at every index
`l ≥ j`. -/
lemma CharsAgree.pairOccursAt_mono (h_agree : S.CharsAgree γ) {μ μ' : E}
    {j l : Fin (𝔰.ϱ + 1)} (h_occurs : PairOccursAt γ μ μ' j) (hjl : j ≤ l) :
    PairOccursAt γ μ μ' l :=
  PairOccursInColumnsAt.of_le (pairOccursAt_succ h_agree) h_occurs hjl

/-- Let the characters of `γ` agree. If `μ`, `μ'` are the coefficients at `j` of a common vector of
the flags of the frame `f` and of `γ f`, then `μ μ̄ = μ' μ̄'`. -/
lemma CharsAgree.mul_star_eq_of_pairOccursAt (h_agree : S.CharsAgree γ) {μ μ' : E}
    {j : Fin (𝔰.ϱ + 1)} (h_occurs : PairOccursAt γ μ μ' j) :
    μ * star μ = μ' * star μ' := by
  -- The vector at the last index has norm `-N μ μ̄` in one frame and `-N μ' μ̄'` in the other.
  obtain ⟨x, y, hxy, rfl, rfl, -⟩ : PairOccursAt γ μ μ' 𝔰.top :=
    h_agree.pairOccursAt_mono h_occurs j.le_last
  rw [mul_comm, star_mul_last_eq_of_frameImage_eq hxy, mul_comm]

/-- Let the characters of `γ` agree, and let a common vector, with coordinates `x` in the frame `f`
and `y` in `γ f`, have the top index `j` (the least index above which `x` and `y` vanish). Then
`x j` and `y j` have the same norm. -/
lemma CharsAgree.mul_star_eq_of_isTopIndex (h_agree : S.CharsAgree γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y)
    (h_top : IsTopIndex x y j) : x j * star (x j) = y j * star (y j) :=
  h_agree.mul_star_eq_of_pairOccursAt ⟨x, y, hxy, rfl, rfl, h_top.1⟩

/-- Let `γ` satisfy `S.CharsAgree γ`. Let `x ≠ 0` and `y` be the coordinates of one vector in the
frames `frameImage 1` and `frameImage γ`, with top index `j`. Then `x j * star (x j) ≠ 0`. -/
lemma CharsAgree.mul_star_ne_zero_of_isTopIndex (h_agree : S.CharsAgree γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0)
    (h_top : IsTopIndex x y j) : x j * star (x j) ≠ 0 := by
  obtain hxj | hyj : x j ≠ 0 ∨ y j ≠ 0 := h_top.ne_zero_or_ne_zero hx
  · exact mul_ne_zero hxj (star_ne_zero.2 hxj)
  · rw [h_agree.mul_star_eq_of_isTopIndex hxy h_top]
    exact mul_ne_zero hyj (star_ne_zero.2 hyj)

end New.Filling

/-!
## Common vectors of two frames modulo a place above `M`

For an element of the stabilizer of the lattice whose reduction agrees (`New.Filling.Agrees`), the
coefficients at one index of a common vector of the two flags modulo a place `w` above `M` are also
the coefficients at the next index of some common vector, and so up to the last index. Here `M` is
the product of the two level primes, and a place above `M` is a pair of a chosen place and a Boolean
that is true for its conjugate.
-/

/-! ## The cell rank of a term whose characters agree -/

namespace New.Filling
open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.Set _root_.Set
open scoped _root_.Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}

/-- Let the characters of `γ` agree, and let `j` be the least index from which on one pair `(ζ, 1)`
with `ζ ζ̄ = 1` occurs as the coefficients of a common vector at all indices. Then a nonzero common
vector, with coordinates `x` in the frame `f` and `y` in `γ f`, has nonzero coordinates in both
frames at some index `l ≥ j`. -/
lemma CharsAgree.exists_coords_ne_zero_of_common_vector (h_agree : S.CharsAgree γ) {j : ℕ}
    (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j) {x y : Fin (𝔰.ϱ + 1) → E}
    (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0) :
    ∃ l : Fin (𝔰.ϱ + 1), j ≤ l.val ∧ x l ≠ 0 ∧ y l ≠ 0 := by
  -- Let `l` be the top index of the vector. Scale the pair at `l` to `(ζ, 1)`; it occurs at all
  -- higher indices.
  obtain ⟨l, h_top⟩ := exists_isTopIndex x y
  have h_norm : x l * star (x l) = y l * star (y l) := h_agree.mul_star_eq_of_isTopIndex hxy h_top
  have h_ne : x l * star (x l) ≠ 0 := h_agree.mul_star_ne_zero_of_isTopIndex hxy hx h_top
  have hyl : y l ≠ 0 := left_ne_zero_of_mul (h_norm.symm.trans_ne h_ne)
  let ζ : E := (y l)⁻¹ * x l
  have h_pair : PairOccursAt γ ζ 1 l :=
    ⟨(y l)⁻¹ • x, (y l)⁻¹ • y, by rw [mulVec_smul, mulVec_smul, hxy], rfl,
      inv_mul_cancel₀ hyl, fun b hb ↦ by simp [h_top.1 b hb]⟩
  have hζ : ζ * star ζ = 1 := by simpa using h_agree.mul_star_eq_of_pairOccursAt h_pair
  have h_from : NormOnePairOccursFrom l.val γ :=
    ⟨ζ, hζ, fun _ ha ↦ h_agree.pairOccursAt_mono h_pair ha⟩
  exact ⟨l, h_least.2 h_from, left_ne_zero_of_mul h_ne, hyl⟩

/-- Let the characters of `γ` agree: `S.unipotentChar` takes equal values on rational unipotent `u`,
`u'` with `u γ = γ u'`. Let `f = (e₁, …, e_ϱ, z)` be the frame. Let `j` be the least index such that
one pair `(ζ, 1)` with `ζ ζ̄ = 1` occurs as the coefficients of a vector common to the flags of `f`
and of `γ f` at all indices from `j` on. The matrix `S.frameProducts γ` has the entries
`h(f_a, γ f_b)`, where `h` is the hermitian form of the space, with Gram matrix `S.ratGram`. If
`j ≤ 𝔰.ϱ`, the leading minor of order `j` of this matrix is nonzero. -/
lemma CharsAgree.leadingMinor_ne_zero (h_agree : S.CharsAgree γ) {j : Fin (𝔰.ϱ + 2)}
    (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val) (hj : j.val ≤ 𝔰.ϱ) :
    leadingMinor (S.frameProducts γ) j ≠ 0 := by
  -- Otherwise some `y ≠ 0` vanishes from `j` on and is killed by the first `j` rows.
  intro h_det
  obtain ⟨y, hy_ne, hy⟩ : ∃ y ≠ 0, paddedLeading j (S.frameProducts γ) *ᵥ y = 0 :=
    exists_mulVec_eq_zero_iff.2 (det_paddedLeading.trans h_det)
  have h_rows (a : Fin (𝔰.ϱ + 1)) (ha : a.val < j.val) : (S.frameProducts γ *ᵥ y) a = 0 := by
    simpa [paddedLeading, ha, mulVec, dotProduct] using congrFun hy a
  have h_above (a : Fin (𝔰.ϱ + 1)) (ha : j.val ≤ a.val) : y a = 0 := by
    simpa [paddedLeading, ha.not_gt, mulVec, dotProduct] using congrFun hy a
  -- The remaining rows kill `y` too. For any `w`, some vector shared by `f` and `γ⁻¹ f` has the
  -- coordinates `star w` from `j` on; its pairing with `y` is a multiple of `y 𝔰.top = 0`.
  have h_products : S.frameProducts γ *ᵥ y = 0 := by
    refine dotProduct_eq_zero _ fun w ↦ ?_
    obtain ⟨Y, X, hX, hYX⟩ := exists_frameImage_eq_of_normOnePairOccursFrom h_least.1.inv (star w)
    have h_pair : star X ⬝ᵥ S.frameProducts γ *ᵥ y = -(S.N * star (Y 𝔰.top) * y 𝔰.top) := by
      simpa [star_mulVec_dotProduct] using
        congrArg (star · ⬝ᵥ y) (frameProducts_mulVec_of_frameImage_eq hYX)
    rw [h_above 𝔰.top hj, mul_zero, neg_zero] at h_pair
    rw [← h_pair, dotProduct_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    obtain ha | ha := lt_or_ge a.val j.val
    · simp [h_rows a ha]
    · simp [hX a ha]
  -- So `γ f y` lies in the span of the frame `f`, although `y` vanishes from `j` on.
  obtain ⟨x, hxy⟩ := exists_frameImage_eq_of_frameProducts_mulVec_eq_zero h_products
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy_ne (frameImage_mulVec_eq_zero_iff.1 (by simpa using hxy.symm))
  obtain ⟨l, hl, -, hyl⟩ := h_agree.exists_coords_ne_zero_of_common_vector h_least hxy hx
  exact hyl (h_above l hl)

/-- Let the characters of `γ` agree, and let `S.termDisc γ = 0`, which says that the spans of the
frame `f` and of `γ f` share a nonzero vector. Then `γ` has a cell rank `j`. That is, for one `ζ`
with `ζ ζ̄ = 1` the flags of `f` and of `γ f` share a vector with coefficients `ζ`, `1` at each
index from `j` on; the leading minor of order `j` of the matrix `S.frameProducts γ` of hermitian
products `h(f_a, γ f_b)` is nonzero; and `j ≤ ϱ`. -/
lemma CharsAgree.exists_hasCellRank (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0) :
    ∃ j : Fin (𝔰.ϱ + 2), S.HasCellRank j γ := by
  -- Take the least index `j` from which a norm-one pair occurs; the condition from `ϱ + 1` on is
  -- empty, as no index reaches it.
  have h_empty : NormOnePairOccursFrom (𝔰.ϱ + 1) γ :=
    ⟨1, by simp, fun a ha ↦ absurd a.isLt ha.not_gt⟩
  obtain ⟨j, h_least⟩ : ∃ j : ℕ, IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j :=
    ⟨_, Nat.isLeast_find ⟨_, h_empty⟩⟩
  -- The two frames share a nonzero vector, so `j ≤ ϱ`.
  obtain ⟨x, y, hy, hxy⟩ := termDisc_eq_zero_iff_exists.1 h_disc
  have hx : x ≠ 0 := fun h ↦ hy (frameImage_mulVec_eq_zero_iff.1 (by rw [← hxy, h, mulVec_zero]))
  obtain ⟨l, hl, -⟩ := h_agree.exists_coords_ne_zero_of_common_vector h_least hxy hx
  have hj : j ≤ 𝔰.ϱ := hl.trans l.is_le
  exact ⟨⟨j, by lia⟩, h_least.1, h_agree.leadingMinor_ne_zero h_least hj, by simp [hj, h_disc]⟩

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.TermStructure
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The structure of a term

An element `γ` gives two frames, with the spans `A⁺` and `γ A⁺`, and two isotropic spaces `A` and
`γ A` with the intersection `I_γ`. This file describes `A⁺_γ = A⁺ + γ A⁺`, its radical and its
orthogonal complement, which modulo `I_γ` is isometric to `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` by the map
`framePerpToX₀`. For an element that agrees and has `gr(γ) = 0` it proves that `A = A_{≤j} ⊕ I_γ`
and `γ A = γ A_{≤j} ⊕ I_γ` for `j = n - 1 - rk I_γ`, and that `j` is the cell rank of `γ`. It also
shows that `I_{u γ u'} = u I_γ` for `u`, `u'` in the unipotent group `U₀`, and that agreement
depends only on the double coset `U₀ γ U₀`. Finally it defines the set `Γ*` (`remainingTerms`) of
the terms that are left for the estimate of the second moment.

Here `n = ϱ + 1`, the frame is `e_1, …, e_{n-1}, z_N` (indexed from `0` in the code), `A` is spanned
by `e_1, …, e_{n-1}`, `A⁺ = A + E z_N`, and `A_{≤j}` is spanned by the first `j` vectors of the
frame. The space has rank `r` and `A^⊥ / A = X₀ ⊥ E z_N` with `X₀` of rank `k`. For `y` orthogonal
to `A` and `γ A` the classes of `y` and `γ⁻¹ y` are `y₀ + λ' z_N` and `y₀' + λ z_N`. A pair
`(μ, μ')` occurs at an index `a` if the two frames share a vector with coefficients `μ`, `μ'` at `a`
and `0` above `a`. In names, `_one` and `_coe` after a word for a span, as in `isotropicSpan_one`
and `flagSpan_coe`, refer to the frames `e_•` and `γ e_•`. The hypothesis `HasPrimitiveRoot5040 E`
says that `E` contains a primitive root of unity of order `5040`.

Notions from other files:
* `linkIsometry γ` is the link isometry `Υ_γ` of `X₀ ⊥ E z⁺` with `y₀ + λ z⁺ ↦ y₀' + λ' z⁺`.
* `termDisc γ` is `gr(γ) = |δ_n|² - N² |δ_{n-1}|²` for the leading minors `δ_j` of the matrix
  `frameProducts γ` of products of the two frames.
* `CharsAgree γ` (`γ` agrees) says that the character `unipotentChar` takes the same value at
  rational `u`, `u'` in `U₀` whenever `u γ = γ u'`.
* `HasCellRank j γ` says that one pair `(ζ, 1)` with `ζ ζ̄ = 1` occurs at all indices `a ≥ j`
  (`NormOnePairOccursFrom j γ`), that `δ_j ≠ 0`, and that `j = n` exactly when `gr(γ) ≠ 0`.

## Relation to the literature

See `New.Spanning.Unfolding.Climbing` for related work.
-/

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

/-- For an injection `e`, a vector `v` is a combination of the columns of `P` with indices in the
range of `e` if and only if it is a combination of all columns of `P` whose coefficients vanish
outside that range. -/
lemma mem_colSpan_submatrix {F m n n' : Type} [Field F] [Fintype n] [Fintype n']
    {P : Matrix m n F} {e : n' → n} (he : Injective e) {v : m → F} :
    v ∈ colSpan (P.submatrix id e) ↔
      ∃ x : n → F, (∀ a : n, a ∉ Set.range e → x a = 0) ∧ P *ᵥ x = v := by
  have h_sum (x : n → F) (hx : ∀ a ∉ Set.range e, x a = 0) :
      P.submatrix id e *ᵥ (x ∘ e) = P *ᵥ x :=
    funext fun i ↦ Fintype.sum_of_injective e he _ _ (fun a ha ↦ by simp [hx a ha]) fun _ ↦ rfl
  refine ⟨?_, fun ⟨x, hx, hv⟩ ↦ ⟨x ∘ e, (h_sum x hx).trans hv⟩⟩
  rintro ⟨c, rfl⟩
  have h_zero (a : n) (ha : a ∉ Set.range e) : extend e c 0 a = 0 := extend_apply' c _ a ha
  exact ⟨extend e c 0, h_zero, by rw [← h_sum _ h_zero, extend_comp he, mulVecLin_apply]⟩

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ γ' : S.G E}
  {y : 𝔰.BesselIndex → E} {v : 𝔰.κ → E}

/-! ### The sum of the two frames and its orthogonal complement -/

lemma mem_commonIsotropic_iff :
    y ∈ commonIsotropic γ ↔ y ∈ isotropicSpan 1 ∧ y ∈ isotropicSpan γ.val.val :=
  Submodule.mem_inf

lemma commonIsotropic_le_isotropicSpan_one (γ : S.G E) : commonIsotropic γ ≤ isotropicSpan 1 :=
  inf_le_left

lemma commonIsotropic_le_isotropicSpan_coe (γ : S.G E) :
    commonIsotropic γ ≤ isotropicSpan γ.val.val :=
  inf_le_right

omit [CMType E] in
/-- The space `M A`, spanned by `M e_1, …, M e_ϱ`, lies in `M A⁺`, the span of the columns of
`frameImage M`, which are the images under `M` of the frame `e_1, …, e_ϱ, z`. -/
lemma isotropicSpan_le_colSpan_frameImage (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) :
    isotropicSpan M ≤ colSpan (frameImage M) := by
  intro w hw
  exact ((mem_colSpan_submatrix (castSucc_injective 𝔰.ϱ)).1 hw).imp fun x hx ↦ hx.2

lemma commonIsotropic_le_colSpan_frameImage_one (γ : S.G E) :
    commonIsotropic γ ≤ colSpan (frameImage 1) :=
  (commonIsotropic_le_isotropicSpan_one γ).trans (isotropicSpan_le_colSpan_frameImage 1)

/-- If `γ` has cell rank `j` (`S.HasCellRank j γ`), which includes that `j = ϱ + 1` exactly when
`gr(γ) = S.termDisc γ ≠ 0`, and `S.termDisc γ = 0`, then `j ≤ ϱ`. -/
lemma HasCellRank.le_of_termDisc_eq_zero {j : Fin (𝔰.ϱ + 2)} (h_rank : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) : j.val ≤ 𝔰.ϱ :=
  not_lt.1 fun h_lt ↦ h_rank.lt_iff_termDisc_ne_zero.1 h_lt h_disc

/-! ### The flags of the two frames and the cell rank -/

omit [CMType E] in
/-- The vectors of `M A_{≤j}`, the span of the first `j` vectors of the frame `M e_•`, are the
combinations of that frame whose coefficients vanish from the index `j` on. -/
lemma mem_flagSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E} {j : Fin (𝔰.ϱ + 2)} :
    y ∈ flagSpan M j ↔ ∃ x : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x a = 0) ∧ frameImage M *ᵥ x = y := by
  simp only [flagSpan, mem_colSpan_submatrix (castLE_injective j.is_le), range_castLE,
    Set.mem_ofPred_eq, not_lt]

omit [CMType E] in
/-- The vectors of `M A = ⟨M e_1, …, M e_ϱ⟩` are the combinations of the frame
`M e_1, …, M e_ϱ, M z_N` whose last coefficient vanishes. -/
lemma mem_isotropicSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E} :
    y ∈ isotropicSpan M ↔ ∃ x : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 ∧ frameImage M *ᵥ x = y := by
  have h_range (a : Fin (𝔰.ϱ + 1)) : a ∉ Set.range castSucc ↔ a = 𝔰.top := by
    rw [Set.mem_range, exists_castSucc_eq, not_ne_iff]
  simp only [isotropicSpan, mem_colSpan_submatrix (castSucc_injective 𝔰.ϱ), h_range, forall_eq]

/-- The span `flagSpan γ j` of the images under `γ` of the first `j` vectors of the frame
`e_1, …, e_ϱ, z_N` has rank `j`. -/
lemma finrank_flagSpan_coe (γ : S.G E) (j : Fin (𝔰.ϱ + 2)) :
    finrank E (flagSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) j) = j := by
  let g : GL 𝔰.BesselIndex E := γ
  let e : Fin j → 𝔰.BesselIndex := 𝔰.besselFrame ∘ castLE j.is_le
  have he : Injective e := besselFrame_injective.comp (castLE_injective j.is_le)
  -- The rows of `γ⁻¹` at the indices `e` form a left inverse of the columns of `γ` at `e`.
  have h_left : g⁻¹.val.submatrix e id * g.val.submatrix id e = 1 := by
    rw [← submatrix_mul _ _ e id e bijective_id, g.inv_mul, submatrix_one e he]
  rw [flagSpan, submatrix_submatrix, id_comp,
    LinearMap.finrank_range_of_inj (HasLeftInv.injective_mulVec ⟨g⁻¹.val.submatrix e id, h_left⟩),
    finrank_fin_fun]

/-- A vector with the coefficients `x` in the frame `e_1, …, e_ϱ, z_N` and `x'` in its image under
`γ` lies in `I_γ = A ∩ γ A` if one of its coefficients at `z_N` and `γ z_N` vanishes, because the
two coefficients have the same norm. -/
lemma frameImage_mulVec_mem_commonIsotropic {x x' : Fin (𝔰.ϱ + 1) → E}
    (hxx' : frameImage 1 *ᵥ x = frameImage γ *ᵥ x') (h_top : x 𝔰.top = 0 ∨ x' 𝔰.top = 0) :
    frameImage 1 *ᵥ x ∈ commonIsotropic γ := by
  have h_norm : star (x 𝔰.top) * x 𝔰.top = star (x' 𝔰.top) * x' 𝔰.top :=
    star_mul_last_eq_of_frameImage_eq hxx'
  obtain ⟨hx, hx'⟩ : x 𝔰.top = 0 ∧ x' 𝔰.top = 0 := by
    obtain h | h := h_top <;> simp_all
  exact mem_commonIsotropic_iff.2
    ⟨mem_isotropicSpan.2 ⟨x, hx, rfl⟩, mem_isotropicSpan.2 ⟨x', hx', hxx'.symm⟩⟩

omit [CMType E] in
/-- Let `I` be a subspace of `M A = ⟨M e_1, …, M e_ϱ⟩` and let `j ≤ ϱ`. Suppose that `I` contains
vectors with any given coefficients in the frame `M e_1, …, M e_ϱ, M z_N` at the indices from `j`
on, the last coefficient being `0`. Then `M A = M A_{≤j} + I`, where `M A_{≤j}` is spanned by the
first `j` vectors of that frame. -/
lemma flagSpan_sup_eq_isotropicSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E}
    {j : Fin (𝔰.ϱ + 2)} {I : Submodule E (𝔰.BesselIndex → E)} (hj : j.val ≤ 𝔰.ϱ)
    (hI : I ≤ isotropicSpan M)
    (h_coeff : ∀ x : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 → ∃ x' : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x' a = x a) ∧ frameImage M *ᵥ x' ∈ I) :
    flagSpan M j ⊔ I = isotropicSpan M := by
  refine le_antisymm (sup_le (fun w hw ↦ ?_) hI) fun w hw ↦ ?_
  · obtain ⟨x, hx, rfl⟩ := mem_flagSpan.1 hw
    exact mem_isotropicSpan.2 ⟨x, hx 𝔰.top hj, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_isotropicSpan.1 hw
    obtain ⟨x', hx', h_mem⟩ := h_coeff x hx
    rw [← sub_add_cancel x x', mulVec_add]
    exact Submodule.add_mem_sup
      (mem_flagSpan.2 ⟨x - x', fun a ha ↦ sub_eq_zero.2 (hx' a ha).symm, rfl⟩) h_mem

/-- Let a norm-one pair occur for `γ` from the index `j ≤ ϱ`: for one `ζ` with `ζ ζ̄ = 1`, the frame
`e_1, …, e_ϱ, z_N` and its image under `γ` share a vector with the leading coefficients `ζ` and `1`
at each index from `j` on. Then `γ A = γ A_{≤j} + I_γ`, where `A = ⟨e_1, …, e_ϱ⟩`,
`A_{≤j} = ⟨e_1, …, e_j⟩` and `I_γ = A ∩ γ A`. -/
lemma _root_.GRHReadable.New.NormOnePairOccursFrom.flagSpan_coe_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j.val γ) (hj : j.val ≤ 𝔰.ϱ) :
    flagSpan γ j ⊔ commonIsotropic γ = isotropicSpan γ := by
  refine flagSpan_sup_eq_isotropicSpan hj (commonIsotropic_le_isotropicSpan_coe γ) fun x hx ↦ ?_
  obtain ⟨w, x', hx', h_shared : frameImage 1 *ᵥ w = frameImage γ *ᵥ x'⟩ :=
    exists_frameImage_eq_of_normOnePairOccursFrom h_occurs x
  refine ⟨x', hx', ?_⟩
  rw [← h_shared]
  exact frameImage_mulVec_mem_commonIsotropic h_shared (.inr ((hx' 𝔰.top hj).trans hx))

/-- Let a norm-one pair occur for `γ` from the index `j ≤ ϱ`: for one `ζ` with `ζ ζ̄ = 1`, the frame
`e_1, …, e_ϱ, z_N` and its image under `γ` share a vector with the leading coefficients `ζ` and `1`
at each index from `j` on. Then `A = A_{≤j} + I_γ`, where `A = ⟨e_1, …, e_ϱ⟩`,
`A_{≤j} = ⟨e_1, …, e_j⟩` and `I_γ = A ∩ γ A`. -/
lemma _root_.GRHReadable.New.NormOnePairOccursFrom.flagSpan_one_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j.val γ) (hj : j.val ≤ 𝔰.ϱ) :
    flagSpan 1 j ⊔ commonIsotropic γ = isotropicSpan 1 := by
  refine flagSpan_sup_eq_isotropicSpan hj (commonIsotropic_le_isotropicSpan_one γ) fun x hx ↦ ?_
  -- Apply the norm-one pair that occurs for `γ⁻¹`, then move the shared vector by `γ`.
  obtain ⟨w, x', hx', h_inv : frameImage 1 *ᵥ w = frameImage (γ⁻¹ : S.G E) *ᵥ x'⟩ :=
    exists_frameImage_eq_of_normOnePairOccursFrom h_occurs.inv x
  have h_shared : frameImage 1 *ᵥ x' = frameImage γ *ᵥ w := by
    rw [frameImage_mulVec _ w, h_inv, frameImage_mulVec (γ⁻¹ : S.G E) x']
    simp [mulVec_mulVec]
  exact ⟨x', hx', frameImage_mulVec_mem_commonIsotropic h_shared (.inl ((hx' 𝔰.top hj).trans hx))⟩

omit [CMType E] in
/-- If a square matrix `Z` kills a nonzero vector `x` whose coefficients vanish from the index `j`
on, then the leading minor of order `j` of `Z` vanishes. -/
lemma leadingMinor_eq_zero_of_mulVec_eq_zero {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E} {x : Fin (𝔰.ϱ + 1) → E} (hx_ne : x ≠ 0)
    (hZx : Z *ᵥ x = 0) (h_above : ∀ b : Fin (𝔰.ϱ + 1), j.val ≤ b.val → x b = 0) :
    leadingMinor Z j = 0 := by
  have h_padded : paddedLeading j Z *ᵥ x = 0 := by
    funext b
    have hb_row : (Z *ᵥ x) b = 0 := congrFun hZx b
    by_cases hb : b.val < j.val <;> simp_all [paddedLeading, mulVec, dotProduct]
  rw [← det_paddedLeading]
  exact exists_mulVec_eq_zero_iff.1 ⟨x, hx_ne, h_padded⟩

/-- Let `δ_i` be the leading minor of order `i` of the matrix `S.frameProducts γ` of the hermitian
products of the frame `e_1, …, e_ϱ, z_N` with its image under `γ`, and let
`gr(γ) = S.termDisc γ = |δ_n|² - N² |δ_{n-1}|²` vanish. Let `γ` have the cell rank `j`: a norm-one
pair occurs from the index `j` on, `δ_j ≠ 0`, and `j = n` exactly when `gr(γ) ≠ 0`. Then `j` is the
least index from which a norm-one pair occurs for `γ`, since a smaller index would give
`δ_j = 0`. -/
lemma HasCellRank.isLeast_normOnePairOccursFrom {j : Fin (𝔰.ϱ + 2)} (h_rank : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val := by
  have hj_le : j.val ≤ 𝔰.ϱ := h_rank.le_of_termDisc_eq_zero h_disc
  obtain ⟨h_occurs, h_minor, -⟩ := h_rank
  refine ⟨h_occurs, ?_⟩
  rintro i ⟨ζ, -, h_pairs⟩
  by_contra! hij : i < j.val
  -- The vector shared at the index `i < j` gives a nonzero `x'` in the kernel of the products.
  let a : Fin (𝔰.ϱ + 1) := ⟨i, by lia⟩
  obtain ⟨x, x', hxx', -, hx', h_above⟩ : ∃ x x' : Fin (𝔰.ϱ + 1) → E,
      frameImage 1 *ᵥ x = frameImage γ *ᵥ x' ∧ x a = ζ ∧ x' a = 1 ∧
        ∀ b > a, x b = 0 ∧ x' b = 0 :=
      h_pairs a le_rfl
  have hx_top : x 𝔰.top = 0 := (h_above 𝔰.top (Fin.lt_def.2 (hij.trans_le hj_le))).1
  have h_products : S.frameProducts γ *ᵥ x' = 0 := by
    rw [frameProducts_mulVec_of_frameImage_eq hxx', hx_top, mul_zero, Pi.single_zero]
  have hx'_ne : x' ≠ 0 := fun h ↦ by simp [h] at hx'
  have hx'_above (b : Fin (𝔰.ϱ + 1)) (hb : j.val ≤ b.val) : x' b = 0 :=
    (h_above b (Fin.lt_def.2 (hij.trans_le hb))).right
  exact h_minor (leadingMinor_eq_zero_of_mulVec_eq_zero hx'_ne h_products hx'_above)

/-- Let `E` contain a primitive root of unity of order `5040`. Let `γ` satisfy `S.CharsAgree γ`: the
character `unipotentChar` takes the same value at `u` and at `γ⁻¹uγ` for every rational `u` in
`U₀ ∩ γU₀γ⁻¹`. Let `j` be least with `NormOnePairOccursFrom j γ`: for one `ζ` with `ζ ζ̄ = 1`, at
every index from `j` on, the flags of the frame `e_1, …, e_ϱ, z_N` and of its image under `γ` share
a vector with leading coefficients `ζ` and `1`. Then `flagSpan γ j`, the span of the images under
`γ` of the first `j` frame vectors, meets the span `colSpan (frameImage 1)` of the frame only in
`0`. -/
lemma CharsAgree.disjoint_flagSpan_coe {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val) :
    Disjoint (flagSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) j) (colSpan (frameImage 1)) := by
  refine Submodule.disjoint_def.2 fun w hw hw' ↦ ?_
  obtain ⟨x', hx', rfl⟩ := mem_flagSpan.1 hw
  obtain ⟨x, hx : frameImage 1 *ᵥ x = frameImage γ *ᵥ x'⟩ := hw'
  by_contra h_ne
  have hx_ne : x ≠ 0 := fun h ↦ h_ne (by rw [← hx, h, mulVec_zero])
  obtain ⟨l, hl, -, hx'l : x' l ≠ 0⟩ := h_agree.exists_coords_ne_zero_of_common_vector h_least hx
    hx_ne
  exact hx'l (hx' l hl)

/-- Let `gr(γ) = S.termDisc γ` vanish and let `γ` have the cell rank `j`. Then
`γ A = γ A_{≤j} + I_γ`, where `A = ⟨e_1, …, e_ϱ⟩`, `A_{≤j} = ⟨e_1, …, e_j⟩` and `I_γ = A ∩ γ A`. -/
theorem HasCellRank.flagSpan_coe_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_rank : S.HasCellRank j γ) (h_disc : S.termDisc γ = 0) :
    flagSpan γ j ⊔ commonIsotropic γ = isotropicSpan γ :=
  h_rank.normOnePairOccursFrom.flagSpan_coe_sup_commonIsotropic
    (h_rank.le_of_termDisc_eq_zero h_disc)

/-- Let `E` contain a primitive root of unity of order `5040`, let `γ` agree, let
`gr(γ) = S.termDisc γ` vanish and let `γ` have the cell rank `j`. Then
`γ A_{≤j} = ⟨γ e_1, …, γ e_j⟩` meets `I_γ = A ∩ γ A` only in `0`. -/
theorem CharsAgree.disjoint_flagSpan_coe_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    [HasPrimitiveRoot5040 E] (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0)
    (h_rank : S.HasCellRank j γ) : Disjoint (flagSpan γ j) (commonIsotropic γ) :=
  (h_agree.disjoint_flagSpan_coe (h_rank.isLeast_normOnePairOccursFrom h_disc)).mono_right
    (commonIsotropic_le_colSpan_frameImage_one γ)

/-- Let `E` contain a primitive root of unity of order `5040`. Let `S.CharsAgree γ` hold:
`unipotentChar` takes the same value at `u` and at `γ⁻¹uγ` for every rational `u` in `U₀ ∩ γU₀γ⁻¹`.
Let `S.termDisc γ = |δ_{ϱ+1}|² - N² |δ_ϱ|²` vanish. Let `γ` have the cell rank `j`:
`NormOnePairOccursFrom j γ` holds, `δ_j ≠ 0`, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. Then
`j + finrank E (commonIsotropic γ) = ϱ`. -/
theorem CharsAgree.add_finrank_commonIsotropic_eq {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0) (h_rank : S.HasCellRank j γ) :
    j.val + finrank E (commonIsotropic γ) = 𝔰.ϱ := by
  have h_sup : flagSpan γ j ⊔ commonIsotropic γ = isotropicSpan γ :=
    h_rank.flagSpan_coe_sup_commonIsotropic h_disc
  have h_inf : flagSpan γ j ⊓ commonIsotropic γ = ⊥ :=
    (h_agree.disjoint_flagSpan_coe_commonIsotropic h_disc h_rank).eq_bot
  rw [← finrank_flagSpan_coe γ j, ← Submodule.finrank_sup_add_finrank_inf_eq, h_sup, h_inf,
    finrank_bot, add_zero, finrank_isotropicSpan_coe]

/-- Let `E` contain a primitive root of unity of order `5040`, let `γ` agree, let
`gr(γ) = S.termDisc γ` vanish, and let `j + rk I_γ = ϱ` for `I_γ = A ∩ γ A` and `A = ⟨e_1, …, e_ϱ⟩`.
Then `γ` has the cell rank `j`: a norm-one pair occurs for it from the index `j` on, and the leading
minor `δ_j` of the products of the frame with its image is not zero. -/
theorem CharsAgree.hasCellRank_of_add_finrank_eq {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0)
    (hj : j.val + finrank E (commonIsotropic γ) = 𝔰.ϱ) : S.HasCellRank j γ := by
  obtain ⟨i, h_rank⟩ := h_agree.exists_hasCellRank h_disc
  have hi : i.val + finrank E (commonIsotropic γ) = 𝔰.ϱ :=
    h_agree.add_finrank_commonIsotropic_eq h_disc h_rank
  rwa [show j = i by omega]

/-! ### The action of the unipotent group -/

/-- An element `u` of the unipotent group `U₀` maps `A = ⟨e_1, …, e_ϱ⟩` into itself. -/
lemma mulVec_mem_isotropicSpan_one {u : S.G E} (hu : u ∈ besselU) (hy : y ∈ isotropicSpan 1) :
    (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y ∈ isotropicSpan 1 := by
  rw [mem_isotropicSpan_one] at hy ⊢
  refine fun i ↦ Finset.sum_eq_zero ?_
  rintro (a | b) - <;> simp [apply_inr_of_mem_besselU hu, hy]

/-- An element `u` of the unipotent group `U₀` preserves `A = ⟨e_1, …, e_ϱ⟩`: the vector `u y` lies
in `A` if and only if `y` does. -/
lemma mulVec_mem_isotropicSpan_one_iff {u : S.G E} (hu : u ∈ besselU) :
    (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y ∈ isotropicSpan 1 ↔ y ∈ isotropicSpan 1 :=
  ⟨fun h ↦ by simpa using mulVec_mem_isotropicSpan_one (inv_mem hu) h,
    mulVec_mem_isotropicSpan_one hu⟩

/-- For `u`, `u'` in the Bessel unipotent group `besselU` we have `I_{u γ u'} = u I_γ`, where
`I_γ = commonIsotropic γ = A ∩ γ A` and `A = ⟨e_1, …, e_ϱ⟩`. -/
theorem commonIsotropic_besselU_mul {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    commonIsotropic (u * γ * u') =
      (commonIsotropic γ).map (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E).mulVecLin := by
  let mat (g : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := g
  ext y
  have h_inv : mat (u * γ * u')⁻¹ *ᵥ y = mat u'⁻¹ *ᵥ mat γ⁻¹ *ᵥ mat u⁻¹ *ᵥ y := by
    simp [mat]
  have h_mem : y ∈ commonIsotropic (u * γ * u') ↔ mat u⁻¹ *ᵥ y ∈ commonIsotropic γ := by
    rw [mem_commonIsotropic_iff, mem_commonIsotropic_iff, mem_isotropicSpan_coe,
      mem_isotropicSpan_coe, h_inv, mulVec_mem_isotropicSpan_one_iff (inv_mem hu),
      mulVec_mem_isotropicSpan_one_iff (inv_mem hu')]
  refine h_mem.trans ⟨fun h ↦ ⟨_, h, by simp [mat]⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩
  simpa [mat] using ht

/-- The rank of `I_γ = A ∩ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`, does not change when `γ` is multiplied
on either side by elements of the unipotent group `U₀`. -/
theorem finrank_commonIsotropic_besselU_mul {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    finrank E (commonIsotropic (u * γ * u')) = finrank E (commonIsotropic γ) := by
  rw [commonIsotropic_besselU_mul hu hu']
  exact (Submodule.equivMapOfInjective _
    (mulVec_injective_of_isUnit (u : GL 𝔰.BesselIndex E).isUnit) _).finrank_eq.symm

/-- The function `ψ_U = S.unipotentChar` on the finite adelic group is multiplicative on the images
under `S.ratToFin` of the rational points of the unipotent group `U₀ = besselU`. -/
lemma unipotentChar_ratToFin_mul {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    S.unipotentChar (S.ratToFin (u * u')) =
      S.unipotentChar (S.ratToFin u) * S.unipotentChar (S.ratToFin u') := by
  have h_sum : simpleRootSum (S.ratToFin u * S.ratToFin u') =
      simpleRootSum (S.ratToFin u) + simpleRootSum (S.ratToFin u') :=
    simpleRootSum_mul (mem_partialUnitriangularGroup_of_mem_besselU (ratToFin_mem_besselU_iff.2 hu))
      (mem_partialUnitriangularGroup_of_mem_besselU (ratToFin_mem_besselU_iff.2 hu'))
  rw [map_mul, unipotentChar, h_sum, mul_add, AddChar.map_add_eq_mul, unipotentChar,
    unipotentChar]

/-- The function `ψ_U = S.unipotentChar` is invariant under conjugation in the rational points of
the unipotent group `U₀`. -/
lemma unipotentChar_ratToFin_conj {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    S.unipotentChar (S.ratToFin (u⁻¹ * u' * u)) = S.unipotentChar (S.ratToFin u') := by
  have h_ne : S.unipotentChar (S.ratToFin u) ≠ 0 := (S.selfDualChar.val_isUnit _).ne_zero
  apply mul_left_cancel₀ h_ne
  rw [← unipotentChar_ratToFin_mul hu (mul_mem (mul_mem (inv_mem hu) hu') hu), mul_assoc,
    mul_inv_cancel_left, unipotentChar_ratToFin_mul hu' hu, mul_comm]

/-- For `u`, `u'` in `besselU`, the element `u γ u'` agrees if and only if `γ` does. -/
theorem charsAgree_mul_mul_iff_of_mem_besselU {u u' : S.G E} (hu : u ∈ besselU)
    (hu' : u' ∈ besselU) :
    S.CharsAgree (u * γ * u') ↔ S.CharsAgree γ := by
  have h_map {a a' δ : S.G E} (ha : a ∈ besselU) (ha' : a' ∈ besselU) (hδ : S.CharsAgree δ) :
      S.CharsAgree (a * δ * a'⁻¹) := by
    intro w hw w' hw' h_comm
    have h_conj : a⁻¹ * w * a * δ = δ * (a'⁻¹ * w' * a') :=
      calc a⁻¹ * w * a * δ = a⁻¹ * (w * (a * δ * a'⁻¹)) * a' := by group
        _ = a⁻¹ * (a * δ * a'⁻¹ * w') * a' := by rw [h_comm]
        _ = δ * (a'⁻¹ * w' * a') := by group
    rw [← unipotentChar_ratToFin_conj ha hw, ← unipotentChar_ratToFin_conj ha' hw']
    exact hδ _ (mul_mem (mul_mem (inv_mem ha) hw) ha) _ (mul_mem (mul_mem (inv_mem ha') hw') ha')
      h_conj
  exact ⟨fun h ↦ by simpa [mul_assoc] using h_map (inv_mem hu) hu' h,
    fun h ↦ by simpa using h_map hu (inv_mem hu') h⟩

/-! ### The terms that remain -/

/-- For `A = ⟨e_1, …, e_ϱ⟩` we have `A = γ A` if and only if `I_γ = A ∩ γ A` has the rank `ϱ`. -/
lemma isotropicSpan_eq_iff_finrank :
    isotropicSpan 1 = isotropicSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) ↔
      finrank E (commonIsotropic γ) = 𝔰.ϱ := by
  have h_one : finrank E (isotropicSpan (𝔰 := 𝔰) (E := E) 1) = 𝔰.ϱ :=
    finrank_isotropicSpan_coe (1 : S.G E)
  refine ⟨fun h ↦ by rw [commonIsotropic, ← h, inf_idem, h_one], fun h ↦ ?_⟩
  have h_eq_one : commonIsotropic γ = isotropicSpan 1 :=
    Submodule.eq_of_le_of_finrank_eq (commonIsotropic_le_isotropicSpan_one γ) (h.trans h_one.symm)
  have h_eq_coe : commonIsotropic γ = isotropicSpan γ :=
    Submodule.eq_of_le_of_finrank_eq (commonIsotropic_le_isotropicSpan_coe γ)
      (h.trans (finrank_isotropicSpan_coe γ).symm)
  exact h_eq_one.symm.trans h_eq_coe

/-- `γ` lies in `Γ*` (`S.remainingTerms`) exactly when `S.termDisc γ ≠ 0`, or `S.CharsAgree γ`,
`S.termDisc γ = 0` and `isotropicSpan 1 ≠ isotropicSpan γ`. -/
lemma mem_remainingTerms_iff :
    γ ∈ S.remainingTerms ↔ S.termDisc γ ≠ 0 ∨ S.CharsAgree γ ∧ S.termDisc γ = 0 ∧
      isotropicSpan 1 ≠ isotropicSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) :=
  Iff.rfl

/-- The set `Γ*` of the remaining terms is stable under the unipotent group on both sides: for `u`,
`u'` in `U₀`, the element `u⁻¹ γ u'` lies in `Γ*` if and only if `γ` does. -/
lemma isStable_remainingTerms : S.IsStable S.remainingTerms := by
  intro u hu u' hu' γ
  simp only [mem_remainingTerms_iff, Ne, isotropicSpan_eq_iff_finrank,
    frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu hu',
      charsAgree_mul_mul_iff_of_mem_besselU (inv_mem hu) hu',
    finrank_commonIsotropic_besselU_mul (inv_mem hu) hu']

omit [CMType E] in
lemma flagSpan_zero (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) : flagSpan M 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_flagSpan.1 hy
  rw [show x = 0 from funext fun a ↦ hx a (Nat.zero_le a), mulVec_zero]

/-- Let `Γ*` = `S.remainingTerms` be the set of rational `γ` with `S.termDisc γ ≠ 0`, or with
`S.CharsAgree γ`, `S.termDisc γ = 0` and `A ≠ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`. Here
`S.termDisc γ = |δ_{ϱ+1}|² - N²|δ_ϱ|²`, where the `δ_i` are the leading minors of the matrix of
hermitian products of the vectors `e_1, …, e_ϱ, z_N` with their images under `γ`; `z_N` is a vector
of norm `-N`. Suppose `NormOnePairOccursFrom 0 γ` holds: for one `ζ` with `ζ ζ̄ = 1`, the flags
spanned by these vectors and by their images share, at every index, a vector with leading
coefficients `ζ` and `1`. Then `γ ∉ Γ*`. A shared vector gives `S.termDisc γ = 0`, and `A = γ A`,
since both equal `I_γ = A ∩ γ A`. -/
lemma _root_.GRHReadable.New.NormOnePairOccursFrom.notMem_remainingTerms
    (h_occurs : NormOnePairOccursFrom 0 γ) :
    γ ∉ S.remainingTerms := by
  rw [mem_remainingTerms_iff]
  rintro (h_disc | ⟨-, -, h_ne⟩)
  · obtain ⟨ζ, -, h_pairs⟩ := h_occurs
    obtain ⟨x, x', hxx' : frameImage 1 *ᵥ x = frameImage γ *ᵥ x', -, hx' : x' 0 = 1, -⟩ :=
      h_pairs 0 le_rfl
    have hx'_ne : x' ≠ 0 := fun h ↦ by simp [h] at hx'
    exact h_disc (termDisc_eq_zero_iff_exists.2 ⟨x, x', hx'_ne, hxx'⟩)
  · have h_one : flagSpan 1 0 ⊔ commonIsotropic γ = isotropicSpan 1 :=
      NormOnePairOccursFrom.flagSpan_one_sup_commonIsotropic (j := 0) h_occurs 𝔰.ϱ.zero_le
    have h_coe : flagSpan γ 0 ⊔ commonIsotropic γ = isotropicSpan γ :=
      NormOnePairOccursFrom.flagSpan_coe_sup_commonIsotropic (j := 0) h_occurs 𝔰.ϱ.zero_le
    rw [flagSpan_zero, bot_sup_eq] at h_one h_coe
    exact h_ne (h_one.symm.trans h_coe)

/-- Let `E` contain a primitive root of unity of order `5040`. If `γ` agrees and is not in the set
`Γ*` of the remaining terms, then a norm-one pair occurs for `γ` from the index `0` on: for one `ζ`
with `ζ ζ̄ = 1`, the frame and its image under `γ` share a vector with the leading coefficients `ζ`
and `1` at every index. -/
lemma CharsAgree.normOnePairOccursFrom_zero [HasPrimitiveRoot5040 E] (h_agree : S.CharsAgree γ)
    (hγ : γ ∉ S.remainingTerms) : NormOnePairOccursFrom 0 γ := by
  have h_disc : S.termDisc γ = 0 := by_contra fun h ↦ hγ (.inl h)
  have h_span : isotropicSpan 1 = isotropicSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) :=
    by_contra fun h ↦ hγ (.inr ⟨h_agree, h_disc, h⟩)
  exact (h_agree.hasCellRank_of_add_finrank_eq (j := 0) h_disc
    (by simpa using isotropicSpan_eq_iff_finrank.1 h_span)).normOnePairOccursFrom

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Size
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The orbit bound: a bound for a block of amplitudes; the second moment of a set of terms

Let `S : New.Filling E 𝔰` be filling data. The block `New.Filling.amplitudeSum S side T c s c'` is
the sum of the amplitudes of the rational elements of `T` that lie over the classes `c`, `c'` with
reduction `s` in `New.Filling.ResidueGL S`. The argument `side : New.FullOrCut` selects the full or
the cut Bessel functions. Write `ν` for `New.Filling.unipotentCovolume S`, the covolume of the
unipotent group of a class, `d₁` for `New.Filling.identitySecondMoment S` and `b` for the size
parameter `S.b ≥ 1`. The file defines the second moment of a family of blocks and proves that its
square root is subadditive. Its main result bounds the norm of a single block by ν times the sum of
the orbit bounds of the near orbits.

## Main definitions and results

* `New.Filling.secondMoment A Ω`: for a family of blocks `A c s c'`, the sum of the squared norms of
  the blocks with `s ∈ Ω`, divided by `ν²`.
* `New.Filling.secondMoment_sub_cut_le`: the second moment of the difference between the blocks of
  `U` and those for the cut functions is at most `b⁻⁴⁰` times `identitySecondMoment`.
* `New.Filling.enorm_integral_besselKernel_le`: the bound for one term on the open cell, from the
  bound `New.BesselSystem.enorm_integral_pairKernel_cut_le` for a family of real points.
* `New.Filling.enorm_amplitudeSum_le_orbitBound_top`: the bound for a block when
  `New.Filling.termDisc` vanishes nowhere on `T`; it rests on a change of weight
  (`New.Filling.hasSum_amplitudeSum_of_cutoff`) and the bound for one term.
* `New.Filling.enorm_amplitudeSum_le_orbitBound`: one bound for a stable set of terms of one cell
  rank `j` (`New.Filling.HasCellRank`), none of cell rank `0` over the block. Terms with large
  `New.Filling.termDiscNorm` use the open cell, the others are summed by
  `New.Filling.tsum_amplitudeMajorant_orbit_le`.
* `New.Filling.enorm_amplitudeSum_le_tsum_termSize`: a cut block of a stable subset of
  `New.Filling.remainingTerms` is at most `ν` times the sum of the sizes of its near
  representatives.

Notions from other files:
* `New.Filling.termsOver`: The rational γ such that h_c⁻¹ γ h_c' is integral and has reduction s,
  where h_c is the representative of the class c.
* `New.Filling.ResidueGL`: The finite group of reductions, a product of general linear groups over
  the residue fields at the chosen places.
* `New.Filling.termDisc`: The element 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|² of E, formed from the last two
  leading minors of the matrix of products between the frame and its image under γ; N = S.N.
* `New.Filling.IsNear`: Some archimedean point y has both y and γ⁻¹ y among the boxed points;
  `New.Filling.IsNearRepresentative` says also that γ is the chosen element of its orbit.
* `New.Filling.IsAdmissible`: The standing hypotheses on the filling data, mostly size inequalities
  between its parameters.

## Relation to the literature

See `New.Spanning.RemainingTerms.Sum` for related work.
-/

/-!
## Second moment of a set of terms and transfer to cut Bessel functions

The second moment `New.Filling.secondMoment` sums the squared norms of the blocks, divided by `ν²`.
-/

section SecondMoment

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type*}
  {S : Filling E 𝔰} [NormedAddCommGroup V]

/-- The blocks (sums of amplitudes over two classes and a reduction) of a set `T` of rational
elements are the sums of the blocks of `T ∩ Uᶜ` and of `T ∩ U`. -/
lemma amplitudeSum_eq_inter_compl_add_inter [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (T U : Set (S.G E)) {side : FullOrCut} :
    S.amplitudeSum side T = S.amplitudeSum side (T ∩ Uᶜ) + S.amplitudeSum side (T ∩ U) := by
  funext c s c'
  have h_union : T ∩ S.termsOver c s c' =
      (T ∩ Uᶜ ∩ S.termsOver c s c') ∪ (T ∩ U ∩ S.termsOver c s c') := by grind
  simp only [Pi.add_apply, amplitudeSum, tsum_congr_set_coe _ h_union]
  exact (summable_amplitude ..).tsum_union_disjoint (by grind) (summable_amplitude ..)

end New.Filling

end SecondMoment

/-!
## Bound for a block of amplitudes of a stable set

The norm of a block is bounded under `New.Filling.IsAdmissible`, for the cut Bessel functions
(`New.FullOrCut.cut`) and a set `T` stable under the unipotent group on both sides
(`New.Filling.IsStable`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.SquareExpansion
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The expansion of the squares and the second moment near the Bessel subgroup

This file proves the expansion of the squares and the bound on the second moment near `R̄₀`, where
`R̄₀ = reducedImage besselS` is the reduction of the Bessel subgroup. These results concern the
operators `P_s = P* s P`, stated in terms of their blocks. The terms in the Bessel subgroup give the
operator `r_ψ(s)`, which is `New.Filling.besselTranslate`, and the terms off it give `P_s - r_ψ(s)`.
Along the way it treats the terms of cell rank `0` and the cosets `ζ R̄₀` by integral `ζ ∈ E` with
`ζ ζ̄ = 1`, called roots of unity (these are the roots of unity of `E`, by Kronecker's theorem), and
it computes the blocks of the Bessel subgroup.

## Main definitions and results

* `New.Filling.sqrt_secondMoment_compl_besselS_le`: the expansion of the squares.
* `New.Filling.secondMoment_compl_besselS_le`: `P_s` is close to `r_ψ(s)` near `R̄₀`.

Notions from other files:
* `termsOver c s c'`: the rational `γ` such that `h_c⁻¹ γ h_c'` (`translateByClassReps`) is integral
  with reduction `s`; such a `γ` lies over the block `(c, s, c')`.
* `amplitudeSum side T c s c'`: the sum of the amplitudes of the elements of `T` over that block.
* `secondMoment A Ω`: the sum of `‖A c s c'‖² / unipotentCovolume²` over all classes `c`, `c'` and
  `s ∈ Ω`.
* `reducedImage A`: the image in the finite group `ResidueGL` of the integral elements of `A`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.Module _root_.Matrix.Module _root_.InnerProductSpace _root_.EuclideanSpace _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

attribute [local instance low] Fintype.ofFinite

section Scalars

variable {R n : Type} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n] (J : Matrix n n R)

lemma scalarIsometry_one (h : (1 : R) * star 1 = 1) : scalarIsometry J 1 h = 1 := by
  ext : 2
  simp [scalarIsometry]

/-- For `ζ ζ̄ = 1` and an isometry `g` of `J`, the matrix of `ζ⁻¹ g` is `ζ̄` times that of `g`. -/
lemma val_scalarIsometry_inv_mul {ζ : R} (hζ : ζ * star ζ = 1) (g : U J) :
    (((scalarIsometry J ζ hζ)⁻¹ * g : U J) : GL n R).val = star ζ • (g : GL n R).val := by
  simp [scalarIsometry]

end Scalars

/-- If row `j` of `M` vanishes before the index `b`, and `v` vanishes after `b` and is `1` at `b`,
then the entry `j` of `M v` is `M j b`. -/
lemma mulVec_apply_eq_of_eq_zero_of_lt {R m n : Type*} [Semiring R] [Fintype n] [LinearOrder n]
    {M : Matrix m n R} {v : n → R} {j : m} {b : n} (hM : ∀ a : n, a < b → M j a = 0)
    (hv : ∀ a : n, b < a → v a = 0) (hb : v b = 1) : (M *ᵥ v) j = M j b := by
  rw [mulVec_apply_eq_sum, Fintype.sum_eq_single b, hb, mul_one]
  intro a ha
  obtain h | h := ha.lt_or_gt <;> simp [hM, hv, h]

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Suppose that for every index `a` the frame and its image under `γ` have a common vector that is
a combination of their vectors up to `a`, with coefficient `1` at `a` in both
(`PairOccursAt`). Then `γ` lies in the Bessel subgroup. -/
lemma mem_besselS_of_pairOccursAt {γ : S.G E}
    (h_pairs : ∀ a : Fin (𝔰.ϱ + 1), PairOccursAt γ 1 1 a) : γ ∈ besselS := by
  -- By induction on `b`, the vector `γ e_b` is `e_b` plus earlier frame vectors.
  have h_col (j : 𝔰.BesselIndex) (b : Fin (𝔰.ϱ + 1)) (hb : b.val ≤ BesselIndex.level j) :
      frameImage (γ : GL 𝔰.BesselIndex E).val j b = frameImage 1 j b := by
    induction b using WellFoundedLT.induction with | ind b ih
    obtain ⟨x, y, hxy, hx, hy, h_zero⟩ := h_pairs b
    -- In row `j` of the relation at index `b` only the two terms at `b` remain.
    have h_one (a : Fin (𝔰.ϱ + 1)) (ha : a < b) :
        frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) j a = 0 :=
      one_apply_ne fun hj : j = _ ↦ ha.not_ge (by rwa [hj, level_besselFrame] at hb)
    have h_γ (a : Fin (𝔰.ϱ + 1)) (ha : a < b) : frameImage (γ : GL _ E).val j a = 0 := by
      rw [ih a ha (le_trans ha.le hb), h_one a ha]
    rw [← mulVec_apply_eq_of_eq_zero_of_lt h_γ (fun a ha ↦ (h_zero a ha).2) hy,
      ← mulVec_apply_eq_of_eq_zero_of_lt h_one (fun a ha ↦ (h_zero a ha).1) hx, hxy]
  exact Filling.mem_besselS_iff_frameImage.2 h_col

/-- If the first frame vector satisfies `ζ e₁ = γ e₁` in the form of `PairOccursAt` at the
index `0`, then `ζ` is the diagonal entry of `γ` at `e₁`. -/
lemma PairOccursAt.apply_besselFrame_zero {γ : S.G E} {ζ : E}
    (h_pair : PairOccursAt γ ζ 1 0) :
    (γ : GL 𝔰.BesselIndex E).val (𝔰.besselFrame 0) (𝔰.besselFrame 0) = ζ := by
  obtain ⟨x, y, hxy, hx, hy, h_zero⟩ := h_pair
  simpa [mulVec_eq_sum, Fin.sum_univ_succ, hx, hy, h_zero, Matrix.one_apply] using
    congrFun hxy.symm (𝔰.besselFrame 0)

/-- Let `ζ ζ̄ = 1`. If the frame and its image under `γ` have common vectors with leading
coefficients `ζ` and `1` at every index, then `ζ⁻¹ γ` lies in the Bessel subgroup. -/
lemma scalarIsometry_inv_mul_mem_besselS {γ : S.G E} {ζ : E} (hζ : ζ * star ζ = 1)
    (h_pairs : ∀ a : Fin (𝔰.ϱ + 1), PairOccursAt γ ζ 1 a) :
    (scalarIsometry (S.ratMiddle E).splitGram ζ hζ)⁻¹ * γ ∈ (S.ratMiddle E).besselS := by
  refine mem_besselS_of_pairOccursAt fun a ↦ ?_
  obtain ⟨x, y, hxy, hx, hy, h_zero⟩ := h_pairs a
  refine ⟨star ζ • x, y, ?_, by simp [hx, mul_comm, hζ], hy, fun b hb ↦ by simp [h_zero b hb]⟩
  have h_smul : frameImage (star ζ • (γ : GL 𝔰.BesselIndex E).val) =
      star ζ • frameImage (γ : GL 𝔰.BesselIndex E).val := rfl
  rw [mulVec_smul, hxy, val_scalarIsometry_inv_mul, h_smul, smul_mulVec]

namespace Filling

/-! ### Terms of cell rank `0` and scalar cosets -/

/-- For `γ` in the Bessel subgroup and classes `c`, `c'` with representatives `h_c`, `h_c'`, the
finite adelic element `h_c⁻¹ γ h_c'` lies in the Bessel subgroup. -/
lemma translateByClassReps_mem_besselS {γ : S.G E} (hγ : γ ∈ besselS) (c c' : S.Classes) :
    S.translateByClassReps c c' γ ∈ besselS := by
  obtain ⟨u, hu, η, rfl⟩ := exists_besselU_mul_toBesselH hγ S.isUnit_natCast_N
  have h_rep (k : Gf E 𝔰.κ) : S.inclHFin k ∈ besselS :=
    mem_partialUnitriangularGroup_of_mem_floorGroup (inclHFin_mem_besselH k)
  -- The representatives `h_c`, `h_c'` are values of `inclHFin`.
  refine mul_mem (mul_mem (inv_mem (h_rep _)) ?_) (h_rep _)
  rw [map_mul, ratToFin_toBesselH]
  exact mul_mem (mem_partialUnitriangularGroup_of_mem_besselU (ratToFin_mem_besselU_iff.2 hu))
    (h_rep _)

/-- If `h_c⁻¹ γ h_c' = translateByClassReps c c' γ` is an element `k` of the stabilizer of the
lattice, then the diagonal entry of `γ` at the first frame vector `e₁` is integral, being the same
entry of `k`. -/
lemma apply_besselFrame_zero_mem_Ô {γ : S.G E} {c c' : S.Classes} {k : S.latticeStabilizer}
    (hk : (k : S.GFin) = S.translateByClassReps c c' γ) :
    ((γ : GL 𝔰.BesselIndex E).val (𝔰.besselFrame 0) (𝔰.besselFrame 0) : 𝔸f E) ∈ Ô E := by
  have h_first : 𝔰.besselFrame 0 = .inl ⟨0, pos_of_gt S.ten_pow_five_le_varrho⟩ :=
    besselFrame_castSucc ⟨0, _⟩
  have h_frame : frameImage ((k : S.GFin) : GL 𝔰.BesselIndex (𝔸f E)).val =
      S.classCoord c * finAdeleMatrix (frameImage (γ : GL 𝔰.BesselIndex E).val) := by
    rw [hk, frameImage_translateByClassReps]
  have h_entry : (k : S.GFin).val (𝔰.besselFrame 0) (𝔰.besselFrame 0) =
      ((γ : GL 𝔰.BesselIndex E).val (𝔰.besselFrame 0) (𝔰.besselFrame 0) : 𝔸f E) := by
    simpa [classCoord_eq_fromBlocks, mul_apply, Matrix.one_apply, h_first]
      using congrFun₂ h_frame (𝔰.besselFrame 0) 0
  rw [← h_entry]
  exact k.property.isIntMatrix _ _

/-- If the matrix of an element `z` of the stabilizer of the lattice is the scalar `ζ`, an integral
adele, then its reduction at a chosen place `w` is the residue of `ζ` at `w`. -/
lemma val_reduction_of_eq_smul_one {z : S.latticeStabilizer} {ζ : Ô E}
    (hz : ((z : S.GFin) : GL 𝔰.BesselIndex (𝔸f E)).val = (ζ : 𝔸f E) • 1)
    (i : Fin 2) (w : S.chosenPlaces i) :
    (S.reduction z i w).val = New.reduceAt (w : FinPlace E) ζ • 1 := by
  ext a b
  change New.reduceAt (w : FinPlace E) ⟨((z : S.GFin) : GL 𝔰.BesselIndex (𝔸f E)).val a b, _⟩ = _
  by_cases hab : a = b <;> simp [hz, hab, ← ZeroMemClass.zero_def]

/-- The classes `c`, `c'` are double cosets of the unitary group of the middle space `X₀`, with
representatives `h_c`, `h_c'`; a rational `γ` lies over the block `(c, s, c')` (`termsOver`) if
`h_c⁻¹ γ h_c'` is integral with reduction `s`. Let such a `γ` have norm-one pairs occurring from
level `0`: for one `ζ` with `ζ ζ̄ = 1`, the frame and its image under `γ` have common vectors with
leading coefficients `ζ`, `1` at every index. Then there is an integral `ζ` with `ζ ζ̄ = 1` such
that `γ` lies in `ζ` times the Bessel subgroup and `s` in `ζ` times the reduction of the Bessel
subgroup (`InScalarCoset`). -/
lemma exists_scalar_mul_besselS {γ : S.G E} {c c' : S.Classes} {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (h_pair : NormOnePairOccursFrom 0 γ) :
    ∃ (ζ : E) (hζ : ζ * star ζ = 1) (h_int : (ζ : 𝔸f E) ∈ Ô E),
      (∃ γ₀ ∈ besselS, γ = scalarIsometry (S.ratMiddle E).splitGram ζ hζ * γ₀) ∧
        S.InScalarCoset ⟨ζ, h_int⟩ s := by
  obtain ⟨k, rfl, hk⟩ :
    ∃ k : S.latticeStabilizer, S.reduction k = s ∧ (k : S.GFin) = S.translateByClassReps c c' γ :=
      hγ
  obtain ⟨ζ, hζ, h_flag⟩ : ∃ ζ : E, ζ * star ζ = 1 ∧
    ∀ a : Fin (𝔰.ϱ + 1), 0 ≤ a.val → PairOccursAt γ ζ 1 a := h_pair
  -- `ζ` is the coefficient of `γ e₁ = ζ e₁`, an entry of the integral matrix `k`.
  have h_int : (ζ : 𝔸f E) ∈ Ô E := by
    simpa only [(h_flag 0 bot_le).apply_besselFrame_zero] using apply_besselFrame_zero_mem_Ô hk
  let γ₀ : S.G E := (scalarIsometry (S.ratMiddle E).splitGram ζ hζ)⁻¹ * γ
  have hγ₀ : γ₀ ∈ besselS := scalarIsometry_inv_mul_mem_besselS hζ fun a ↦ h_flag a bot_le
  -- The scalar `ζ` as an element `z` of the stabilizer of the lattice; `k = z k₀`.
  have hζ_fin : (ζ : 𝔸f E) * star (ζ : 𝔸f E) = 1 := by
    simpa using congrArg (algebraMap E (𝔸f E)) hζ
  let z : S.latticeStabilizer := ⟨scalarIsometry _ (ζ : 𝔸f E) hζ_fin,
    mem_intGL.2 ⟨IsIntMatrix.smul h_int .one, IsIntMatrix.smul (star_mem_Ô h_int) .one⟩⟩
  let k₀ : S.latticeStabilizer := z⁻¹ * k
  have hk₀ : (k₀ : S.GFin) = S.translateByClassReps c c' γ₀ := by
    ext : 2
    have hk₀_val : ((k₀ : S.GFin) : GL 𝔰.BesselIndex (𝔸f E)).val =
        star (ζ : 𝔸f E) • ((k : S.GFin) : GL 𝔰.BesselIndex (𝔸f E)).val :=
      val_scalarIsometry_inv_mul _ hζ_fin (k : S.GFin)
    have hγ₀_val : (γ₀ : GL 𝔰.BesselIndex E).val = star ζ • (γ : GL 𝔰.BesselIndex E).val :=
      val_scalarIsometry_inv_mul _ hζ γ
    rw [hk₀_val, hk, coe_translateByClassReps, coe_translateByClassReps]
    simp [hγ₀_val, Matrix.map_smul' _ _ _ (map_mul (algebraMap E (𝔸f E)))]
  have hk₀_mem : (k₀ : S.GFin) ∈ besselS := by
    simpa [hk₀] using translateByClassReps_mem_besselS hγ₀ c c'
  refine ⟨ζ, hζ, h_int, ⟨γ₀, hγ₀, (mul_inv_cancel_left _ γ).symm⟩, S.reduction k₀,
    ⟨k₀, hk₀_mem, rfl⟩, fun i w ↦ ?_⟩
  calc (S.reduction k i w).val = (S.reduction z i w).val * (S.reduction k₀ i w).val := by
        rw [← Units.val_mul, ← Pi.mul_apply, ← Pi.mul_apply, ← map_mul, mul_inv_cancel_left]
    _ = New.reduceAt (w : FinPlace E) ⟨ζ, h_int⟩ • (S.reduction k₀ i w).val := by
      rw [val_reduction_of_eq_smul_one (z := z) (ζ := ⟨ζ, h_int⟩) rfl, smul_one_mul]

/-- The complement of the Bessel subgroup is stable under multiplication by the unipotent group
`besselU` on both sides. -/
lemma isStable_compl_besselS [HasPrimitiveRoot5040 E] :
    S.IsStable ((S.ratMiddle E).besselS : Set (S.G E))ᶜ :=
  fun u hu u' hu' γ ↦ (S.isStable_besselS u hu u' hu' γ).not

/-- Let `Ω` avoid the cosets of the reduction of the Bessel subgroup by the roots of unity `ζ ≠ 1`.
Then no `γ` off the Bessel subgroup that lies over a block `(c, s, c')` with `s ∈ Ω` has a norm-one
pair occurring from level `0`: such a `γ` is `ζ` times an element of the Bessel subgroup, and
`ζ = 1`. -/
lemma AvoidsScalarCosets.not_normOnePairOccursFrom_zero {Ω : Set S.ResidueGL}
    (hΩ : S.AvoidsScalarCosets Ω)
    (γ : S.G E) (h_off : γ ∈ ((S.ratMiddle E).besselS : Set (S.G E))ᶜ) (c c' : S.Classes)
    (s : S.ResidueGL) (hs : s ∈ Ω) (hγ : γ ∈ S.termsOver c s c') : ¬NormOnePairOccursFrom 0 γ := by
  intro h_pair
  obtain ⟨ζ, hζ, h_int, ⟨γ₀, hγ₀, rfl⟩, h_coset⟩ := exists_scalar_mul_besselS hγ h_pair
  obtain rfl : ζ = 1 := by_contra fun h_ne ↦ hΩ ζ h_int hζ h_ne s hs h_coset
  exact h_off (by simpa [scalarIsometry_one] using hγ₀)

/-- An element `γ` of the Bessel subgroup has a norm-one pair occurring from level `0`: at every
index, the frame and its image under `γ` have a common vector with both leading coefficients `1`. -/
lemma normOnePairOccursFrom_zero_of_mem_besselS {γ : S.G E} (hγ : γ ∈ besselS) :
    NormOnePairOccursFrom 0 γ := by
  refine ⟨1, by simp, fun a _ ↦ ?_⟩
  -- The vector `γ e_a` is `e_a` plus earlier frame vectors.
  let F : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E := frameImage (γ : GL 𝔰.BesselIndex E).val
  have h_col (i : 𝔰.BesselIndex) (hi : a.val ≤ BesselIndex.level i) : F i a = frameImage 1 i a :=
    mem_besselS_iff_frameImage.1 hγ i a hi
  let x (b : Fin (𝔰.ϱ + 1)) : E := F (𝔰.besselFrame b) a
  have hx (b : Fin (𝔰.ϱ + 1)) (hb : a ≤ b) : x b = if b = a then 1 else 0 := by
    simpa [x, Matrix.one_apply, besselFrame_injective.eq_iff] using
      h_col (𝔰.besselFrame b) (by rwa [level_besselFrame])
  -- It has no part in `X₀` or along the dual vectors.
  have h_off (i : 𝔰.BesselIndex) (hi : 𝔰.ϱ ≤ BesselIndex.level i) (h_ne : i ≠ 𝔰.z) :
      F i a = 0 := by
    refine (h_col i (a.is_le.trans hi)).trans (one_apply_ne fun h : i = 𝔰.besselFrame a ↦ ?_)
    rw [h, level_besselFrame] at hi
    exact h_ne (by rw [h, Fin.last_le_iff.1 hi, besselFrame_top])
  have h_common : frameImage 1 *ᵥ x = F *ᵥ Pi.single a 1 := by
    rw [frameImage_one_mulVec, mulVec_single_one]
    -- The rows at `e₁, …, e_ϱ`, in `X₀`, at the last frame vector and at the dual vectors.
    ext (b | (j | j) | b)
    · simp [x, Fin.init]
    · exact (h_off (.inr (.inl (.inl j))) le_rfl (by simp)).symm
    · simp [x]
    · exact (h_off (.inr (.inr b)) (show 𝔰.ϱ ≤ 2 * 𝔰.ϱ - b.val by lia) (by simp)).symm
  exact ⟨x, Pi.single a 1, h_common, by simp [hx], by simp, fun b hb ↦ by simp [hx b hb.le, hb.ne']⟩

/-! ### The blocks of the Bessel subgroup -/

/-! ### The expansion of the squares and the second moment near `R̄₀` -/

/-- Let `E` contain a primitive `5040`-th root of unity and let the filling `S` be admissible
(`IsAdmissible`). Let `Ω` avoid the cosets `ζ R̄₀` of the roots of unity `ζ ≠ 1`, and let `s ∈ Ω`.
Then over each block at `s` the terms off the Bessel subgroup `besselS` have the same sum of
amplitudes as the terms of `Γ* = remainingTerms`. These are the `γ` with `termDisc γ ≠ 0`, and those
with agreeing characters that move the span of the isotropic frame vectors `e₁, …, e_ϱ`. -/
lemma AvoidsScalarCosets.amplitudeSum_compl_besselS_eq_oai [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {side : FullOrCut} {Ω : Set S.ResidueGL} (hΩ : S.AvoidsScalarCosets Ω) {s : S.ResidueGL}
    (hs : s ∈ Ω) (c c' : S.Classes) :
    S.amplitudeSum side (S.ratMiddle E).besselSᶜ c s c' =
      S.amplitudeSum side S.remainingTerms c s c' := by
  -- The terms off `R₀` and `Γ*` whose characters do not agree (`CharsAgree` fails) form a stable
  -- set with sum `0`. One whose characters agree has a norm-one pair occurring from level `0`, so
  -- lies over no block at `s`.
  set offBessel : Set (S.G E) := ((S.ratMiddle E).besselS : Set (S.G E))ᶜ
  set agreeing : Set (S.G E) := {γ | S.CharsAgree γ}
  have h_sub : offBessel ∩ S.remainingTerms = S.remainingTerms :=
    Set.inter_eq_right.2 fun γ hγ h_mem ↦
      (normOnePairOccursFrom_zero_of_mem_besselS h_mem).notMem_remainingTerms hγ
  have h_stable : S.IsStable (offBessel ∩ S.remainingTermsᶜ ∩ agreeingᶜ) := fun u hu u' hu' γ ↦ by
    simp only [Set.mem_inter_iff, Set.mem_compl_iff S.remainingTerms, Set.mem_compl_iff agreeing]
    rw [isStable_compl_besselS u hu u' hu' γ, isStable_remainingTerms u hu u' hu' γ]
    simp only [offBessel, agreeing, Set.mem_ofPred_eq,
      charsAgree_mul_mul_iff_of_mem_besselU (inv_mem hu) hu']
  have h_disagree : S.amplitudeSum side (offBessel ∩ S.remainingTermsᶜ ∩ agreeingᶜ) c s c' = 0 :=
    amplitudeSum_eq_zero_of_not_charsAgree h_stable (fun γ hγ ↦ hγ.2) c s c'
  have h_empty : IsEmpty ↥(offBessel ∩ S.remainingTermsᶜ ∩ agreeing ∩ S.termsOver c s c') :=
    ⟨fun ⟨γ, ⟨⟨h_off, h_out⟩, h_agree⟩, h_over⟩ ↦
      hΩ.not_normOnePairOccursFrom_zero γ h_off c c' s hs h_over
      (CharsAgree.normOnePairOccursFrom_zero h_agree h_out)⟩
  have h_agree : S.amplitudeSum side (offBessel ∩ S.remainingTermsᶜ ∩ agreeing) c s c' = 0 :=
    tsum_empty
  rw [amplitudeSum_eq_inter_compl_add_inter offBessel S.remainingTerms, h_sub,
    amplitudeSum_eq_inter_compl_add_inter (offBessel ∩ S.remainingTermsᶜ) agreeing]
  simp [h_disagree, h_agree]

end Filling

end New
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq_oai := @GRHReadable.New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq_oai
