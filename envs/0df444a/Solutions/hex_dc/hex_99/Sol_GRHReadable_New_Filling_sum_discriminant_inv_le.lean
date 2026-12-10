-- Prove2me | solution 1 for GRHReadable.New.Filling.sum_discriminant_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:54:40.062694+00:00
-- url     : https://prove2.me/submissions/182eb7f4-4177-4948-bee7-65c42712c896

import Mathlib
import Definitions.hex_46.hex_dd.Def_GRHReadableT132
import Definitions.hex_81.hex_33.Def_GRHReadableT133
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section
-- module Solutions.GRHReadable.Lib.General.Analysis.PackingAndSobolev
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Packing bounds for separated points and Sobolev trace inequalities
The first results count and sum over points `f i` of a finite-dimensional real normed space `V` at
mutual distance at least `m > 0`. Here `d = finrank ℝ V`. The remaining results bound the value of a
function at a point by `L²` norms of the function and of its derivatives, first on an interval and
then at the corner of a cube.

## Main definitions and results

* `New.encard_le_of_separated`: at most `(1 + 2R/m)^d` such points lie in the ball `‖x‖ ≤ R`,
  where `R ≥ 0`, by comparing volumes.
* `New.tsum_le_of_separated`: if `u i ≥ 1`, `‖f i‖ ≤ R * u i`, `R ≥ 0`, `d < A` and
  `A ≤ c (A - d)`, then `∑ u i ^ (-A) ≤ (1 + 2R/m)^d * c`, by the layer bound
  `New.DiscreteSeries.integral_rpow_neg_le_of_measure_le`.
* `New.tsum_inv_pow_le_of_separated`: if the points satisfy `‖f i‖ ≥ m` and `n ≥ d + 2`, then
  `∑ ‖f i‖⁻¹ ^ n ≤ (5/m)^n`.
* `New.sobolev_trace`: if `‖g'‖ ≤ b` pointwise on `[0, ε]`, where `0 < ε ≤ 1`, then
  `‖g 0‖² ≤ ∫₀^ε (2/ε) (‖g‖² + b²)`.
* `New.sobolev_trace_cube`: its iteration over the coordinates of a cube `[0, ε] ^ D` and a
  parameter space, for functions `f i` indexed by the words `i` in a finite alphabet, where the
  norms of the partial derivatives of `f i` are bounded by `Λ ∑ l, ‖f (l :: i)‖`, the sum over the
  letters `l`.
-/

/-! ## Packing bounds and sums over separated points -/

section Packing

open _root_.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Metric

namespace New

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : I → V} {m R A c : ℝ}

/-- Let points `f i` of a real normed space of finite dimension `d` have norms and mutual
distances at least `m > 0`. For a natural number `n ≥ d + 2`, `∑ ‖f i‖⁻¹ ^ n` converges and is
at most `(5/m) ^ n`. -/
lemma tsum_inv_pow_le_of_separated (hm : 0 < m) (hf : Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖)
    (hf_ge : ∀ i : I, m ≤ ‖f i‖) {n : ℕ} (hn : finrank ℝ V + 2 ≤ n) :
    Summable (fun i : I ↦ ‖f i‖⁻¹ ^ n) ∧ ∑' i : I, ‖f i‖⁻¹ ^ n ≤ (5 / m) ^ n := by
  -- Take `u i = ‖f i‖ / m`, `R = m`, `A = n` and `c = 1 + n / 2` in `tsum_le_of_separated`.
  have hc : (n : ℝ) ≤ (1 + n * 2⁻¹) * (n - finrank ℝ V) := by
    nlinarith [show (finrank ℝ V : ℝ) + 2 ≤ n from mod_cast hn]
  obtain ⟨h_summable, h_le⟩ := tsum_le_of_separated (u := fun i ↦ m⁻¹ * ‖f i‖) hm hm.le hf
    (fun i ↦ (one_le_inv_mul₀ hm).2 (hf_ge i)) (fun i ↦ by simp [field]) (mod_cast by lia) hc
  have h_scale (i : I) : (m⁻¹ * ‖f i‖) ^ (-(n : ℝ)) = m ^ n * ‖f i‖⁻¹ ^ n := by
    simp [mul_pow, mul_comm]
  -- Pull `m ^ n` out of the sum; the factor `1 + 2 * m / m` is `1 + 2`.
  simp only [h_scale, tsum_mul_left, mul_div_cancel_right₀ _ hm.ne'] at h_summable h_le
  refine ⟨(summable_mul_left_iff (pow_ne_zero n hm.ne')).1 h_summable, ?_⟩
  rw [div_pow, le_div_iff₀' (by positivity)]
  -- Bernoulli's inequality gives `1 + n / 2 ≤ (3 / 2) ^ n`, and `3 * (3 / 2) ≤ 5`.
  calc m ^ n * ∑' i : I, ‖f i‖⁻¹ ^ n ≤ (1 + 2) ^ finrank ℝ V * (1 + n * 2⁻¹ : ℝ) := h_le
    _ ≤ (1 + 2) ^ n * (1 + 2⁻¹) ^ n := by
      grw [one_add_mul_le_pow (by norm_num) n, show finrank ℝ V ≤ n by lia]
      norm_num
    _ ≤ 5 ^ n := by grw [← mul_pow, show ((1 + 2) * (1 + 2⁻¹) : ℝ) ≤ 5 by norm_num]

end New

end Packing

/-! ## Sobolev trace inequality on an interval and at the corner of a cube -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-!
## Functions of integral matrices and column lattices

* `New.liftIntegralFn`: a function of matrices over `B`, pulled back along `π : R → B` to integral
  matrices over `A` and extended by zero.
* `New.liftIntegralFn_mul`: multiplying the argument on both sides by invertible matrices over `R`
  corresponds to multiplying the argument of the function by their images under `π`.
-/

section ColumnLattices

open _root_.GRHReadable.Matrix _root_.Matrix

variable {A : Type*} [CommRing A] {R : Subring A} {m n : Type*} [Fintype n] {M : Matrix m n A}

variable [DecidableEq n]

lemma col_mem_colLattice (j : n) : M.col j ∈ colLattice R M :=
  ⟨Pi.single j 1, single_mem_intVectors j, by simp⟩

end ColumnLattices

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
-- module Solutions.GRHReadable.Lib.General.Measure.HaarModulus
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Pushforward of Haar measures, the modulus of GL_n and the generalised index

This file compares Haar measures under pushforward and computes the factors by which maps scale
them. Mathlib's `distribHaarChar A g` is the factor by which `g` scales Haar measure on the additive
group `A`. For a unit `a`, `New.genIndex a` is the inverse of this factor for multiplication by `a`.
For a pair `R ⊆ A` with `New.IsAdelic R`, the indices of column lattices are expressed through
`genIndex` of determinants.

## Main definitions and results

* `New.measure_smul_map_restrict_eq_smul_inv`: the pushforward under a homomorphism of a
  bi-invariant measure restricted to a set `O`, compared with a left invariant measure on the
  target. The condition on `O` is `New.HasStableLifts`.
* `New.inv_distribHaarChar_eq_relIndex_div`: the inverse of the scaling factor is a ratio of
  relative indices of compact open subgroups.
* `New.genIndex`: the generalised index of `a : R`, for a unit the inverse of the factor by which
  `a` scales Haar measure on `R`, and `0` otherwise. Let `O` be a compact open subring and `a ∈ O`
  a unit of `R`. Then it is the cardinality of `O / a O` (`New.genIndex_eq_card`).
* `New.inv_distribHaarChar_GL_eq_genIndex_det`: `g : GL n R` scales Haar measure on `n → R` as
  `det g` does on `R`, if `R` has a compact open subring with the property `New.IsValuationPair`.
* `New.submoduleIndex_colLattice_div`: the ratio of the two indices between the column lattice of
  an invertible matrix and the standard lattice is `genIndex` of the determinant.
* `New.submoduleIndex_colLattice_intVectors`: if the matrix has entries in `R`, the index of its
  column lattice in the standard lattice is `genIndex` of the determinant.

Notions from other files:
* `New.IsValuationPair O`: any two elements `a`, `b` of the ambient ring are `O`-multiples of
  `(1 - e) a + e b` for some idempotent `e` of the subring `O`.
* `New.IsAdelic R`: the subring `R` of `A` is open, compact, stable under `star` and satisfies
  `New.IsValuationPair`, with further properties that are not used here.
-/

/-!
## Units along non-unital ring maps and invertible matrices from spanning sets

`New.unitsMapNonUnital` maps units along a ring map that need not preserve 1.
`New.exists_GL_col_mem_of_span` picks the columns of an invertible matrix from a spanning set.
-/

/-! ## Haar pushforwards and the modulus of a matrix -/

/-!
## Integral matrices, the generalised index and indices of lattices

`New.genIndex a = [R : R ∩ a R] / [a R : R ∩ a R]` for a unit `a` of `A` and a pair `R ⊆ A` with
`New.IsAdelic R`.
`New.colLattice R M` is the `R`-span of the columns of `M`. `New.submoduleIndex L L'` is the index
of `L ⊓ L'` in `L'` (`0` if infinite). `New.IsIntMatrix R M` says that `M` has entries in `R`.

* `New.one_le_genIndex`, `New.genIndex_star`: the index is at least `1` on elements of `R` that are
  units of `A`, and it is invariant under `star`.
-/

section GeneralisedIndex

open _root_.Units _root_.GRHReadable.AddSubgroup _root_.AddSubgroup
open scoped _root_.Pointwise

namespace New

variable {A : Type*} [CommRing A] {R : Subring A} {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Integral matrices -/

/-! ### The generalised index for an adelic pair -/

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A]

/-! ### Indices of lattices -/

omit [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A] in
/-- The lattice `colLattice R M` spanned by the columns of an invertible matrix `M` is the image
under `M` of the lattice `intVectors R n` of vectors with entries in `R`. -/
lemma toAddSubgroup_colLattice (M : GL n A) :
    (colLattice R M.val).toAddSubgroup = M • (intVectors R n).toAddSubgroup := rfl

/-- Let `R ⊆ A` satisfy `New.IsAdelic`, so that `R` is compact and open, and let `M` be invertible
over `A`. Let `L = colLattice R M` be the `R`-span of the columns of `M` and `L₀ = intVectors R n`
the lattice of vectors with entries in `R`. Then the quotient of the indices
`submoduleIndex L L₀ = [L₀ : L ∩ L₀]` and `submoduleIndex L₀ L = [L : L ∩ L₀]` is
`genIndex (det M)`, the inverse of the factor by which `det M` scales Haar measure on `A`. -/
lemma submoduleIndex_colLattice_div [hR : IsAdelic R] {M : GL n A} :
    (submoduleIndex (colLattice R M.val) (intVectors R n) : ℝ) /
        (submoduleIndex (intVectors R n) (colLattice R M.val) : ℝ) =
      genIndex M.val.det := by
  obtain ⟨h_open, h_compact⟩ := hR.isOpen_isCompact
  rw [submoduleIndex, submoduleIndex, toAddSubgroup_colLattice,
    ← inv_distribHaarChar_GL_eq_genIndex_det h_open h_compact hR.isValuationPair]
  exact (inv_distribHaarChar_eq_relIndex_div (intVectors R n).toAddSubgroup
    (isOpen_intVectors h_open) (isCompact_pi_infinite fun _ ↦ h_compact) M).symm

/-- Let `R ⊆ A` satisfy `New.IsAdelic`, so that `R` is compact and open. The `R`-span
`colLattice R M` of the columns of an invertible matrix `M` with entries in `R` has index
`genIndex (det M)` (the inverse of the factor by which `det M` scales Haar measure on `A`) in the
lattice `intVectors R n` of vectors with entries in `R`. -/
lemma submoduleIndex_colLattice_intVectors [hR : IsAdelic R] {M : GL n A}
    (hM : IsIntMatrix R M.val) :
    submoduleIndex (colLattice R M.val) (intVectors R n) = genIndex M.val.det := by
  -- the columns are integral, so `colLattice R M ≤ intVectors R n` and the denominator is `1`
  have h_one : submoduleIndex (intVectors R n) (colLattice R M.val) = 1 :=
    relIndex_eq_one.mpr (colLattice_le fun j i ↦ hM i j)
  rw [← submoduleIndex_colLattice_div, h_one, Nat.cast_one, div_one]

end New

end GeneralisedIndex
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.LatticeCovolumes
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattice indices, primitive matrices, Jacobi's identity and covolumes of fundamental domains

The first part is lattice algebra over an adelic pair `R ⊆ A` (`New.IsAdelic`; among its conditions,
`R` is open and compact in `A`), modelled on `New.Ô` inside the finite adeles. The file proves
results on indices and determinants under integral base change. For a CM field `E`, it then gives
tools for computing, coordinate by coordinate, the covolume of an arithmetic subgroup of a unipotent
group.

## Main definitions and results

* `New.genIndex_det_conj_of_isIntMatrix`: the size of a determinant does not change under an
  integral base change with integral inverse.
* `New.exists_isPrimitiveMatrix_mul_fromBlocks`, `New.exists_preimageLattice_eq_colLattice`: a left
  invertible matrix becomes primitive after multiplication by an invertible (block triangular)
  matrix.
* `New.exists_mulVec_eq_of_orthogonal`: for `J` hermitian and invertible, if the left invertible `F`
  and `n` have orthogonal columns, as many in all as `J` has rows, the orthogonal complement of `n`
  lies in the span of `F`.
* `New.genIndex_det_orthogonal_mul_submoduleIndex_sq`: Jacobi's identity between a lattice and its
  orthogonal complement; `New.Filling.jacobi_perp_discriminant` joins it with the previous result.
* `New.exists_fundamental_domain_classLattice`: the covolume of a lattice in `(E ⊗ ℝ)ⁿ` cut out by a
  finite adelic matrix and rescaled at the infinite places.
* `New.Filling.existsUnique_mul_mem_box`: suppose a group `Γ` shifts the coordinates of `G` in a
  triangular way by additive submonoids. Then the box over strict fundamental domains of these
  submonoids meets each coset `xΓ` exactly once.
* `New.Filling.exists_fundamental_domain_im_skew`: the covolume of the group
  `New.Filling.imSkewLattice` of rescaled purely imaginary integers of `E`, if `E` contains a
  primitive 5040th root of unity.

Notions from other files:
* `New.genIndex`: on units the inverse of the factor by which multiplication scales Haar measure,
  and `0` elsewhere; `New.submoduleIndex M M'`: the index of `M ∩ M'` in `M'`, as additive groups
  (`0` if infinite).
* `New.IsPrimitiveMatrix`: a matrix with entries in `R` and a left inverse with entries in `R`.
* `New.colLattice`: the `R`-module spanned by the columns of `M`; `New.preimageLattice`: the
  `R`-module of vectors `v` over `A` such that `M v` has entries in `R`.
* `New.Variety.classLattice g S Q`: the image, under the CM embedding followed by the linear map
  `Q`, of the group of `y` in `Eⁿ` such that the class of `g⁻¹ y` in `(𝔸_f/Ô)ⁿ` lies in `S`.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` and `New.Spanning.RemainingTerms.SiegelLemma` for sources.
-/

namespace New

/-! ## Indices, primitive matrices and Jacobi's identity -/

section LatticeComplement

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Submodule

variable {A : Type*} [CommRing A] {R : Subring A}
  {π σ τ ρ : Type} [Fintype π] [DecidableEq π] [Fintype σ] [DecidableEq σ]
  [DecidableEq τ] [Fintype ρ] {M D : Submodule R (τ → A)} {K K' : Submodule R (σ → A)}
  {H J : Matrix π π A} {m F : Matrix π σ A} {n : Matrix π τ A} (P : (τ → A) →ₗ[R] σ → A)

/-! ### Indices under a linear map and divisibility -/

/-! ### Orthogonal complements over a commutative ring -/

omit [DecidableEq π] in
/-- If `P * Q = 1`, `P * n = 0` and `l * n = 1`, then the matrix with row blocks `P` and
`l - l * Q * P` is a left inverse of the matrix with column blocks `Q` and `n`. -/
lemma fromRows_mul_fromCols_eq_one {P : Matrix σ π A} {Q : Matrix π σ A} {n : Matrix π τ A}
    {l : Matrix τ π A} (hPQ : P * Q = 1) (hPn : P * n = 0) (hln : l * n = 1) :
    fromRows P (l - l * Q * P) * fromCols Q n = 1 := by
  simp [← fromBlocks_one, hPQ, hPn, hln, Matrix.mul_assoc, sub_eq_add_neg, Matrix.add_mul]

/-- Let `J` be hermitian and invertible, and let `F` and `n` be left invertible, with the columns of
`F` orthogonal to those of `n` for `J` and as many columns in all as `J` has rows. Then a vector
orthogonal to the columns of `n` is a combination of the columns of `F`. -/
lemma exists_mulVec_eq_of_orthogonal [Fintype τ] [StarRing A] {J : GL π A} {F : Matrix π σ A}
    {n : Matrix π τ A} (h_herm : J.valᴴ = J.val) (hF : HasLeftInv F) (hn : HasLeftInv n)
    (hFn : Fᴴ * J.val * n = 0) (hπ : card π = card σ + card τ) {v : π → A}
    (hv : nᴴ *ᵥ J.val *ᵥ v = 0) :
    ∃ w : σ → A, F *ᵥ w = v := by
  -- With `r * F = 1`, `P = Fᴴ * J` and `Q = J⁻¹ * rᴴ`, the square matrix `B = (Q | n)` has a left,
  -- hence two-sided, inverse `B'` with upper block `P`.
  obtain ⟨r, hrF⟩ := hF
  obtain ⟨l, hln⟩ := hn
  let P : Matrix σ π A := Fᴴ * J.val
  let Q : Matrix π σ A := J⁻¹.val * rᴴ
  have hPQ : P * Q = 1 := by simpa [P, Q, Matrix.mul_assoc] using congrArg conjTranspose hrF
  let B : Matrix π (σ ⊕ τ) A := fromCols Q n
  let B' : Matrix (σ ⊕ τ) π A := fromRows P (l - l * Q * P)
  have h_right : B * B' = 1 := (mul_eq_one_comm_of_card_eq π (σ ⊕ τ) A (by rw [card_sum, hπ])).2
    (fromRows_mul_fromCols_eq_one hPQ hFn hln)
  -- Apply the adjoint of `h_right` for `J` to `v`: the terms through `nᴴ * J` vanish.
  have h_apply : (J⁻¹.val * (B * B')ᴴ * J.val) *ᵥ v = v := by simp [h_right]
  refine ⟨Qᴴ *ᵥ J.val *ᵥ v, ?_⟩
  simpa [← mulVec_mulVec, B, B', P, Q, h_herm, hv, Matrix.mul_assoc, fromCols_mul_fromRows,
    Matrix.mul_add, add_mulVec, neg_mulVec, sub_eq_add_neg] using h_apply

variable [Fintype τ]

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [ad : IsAdelic R] {l : Matrix τ π A}

include ad

/-! ### Determinants, saturation and orthogonal complements -/

/-- Replacing the form `H` by `Jᴴ * H * J` multiplies the generalised index of its determinant by
the square of that of `det J` (`genIndex` is the inverse Haar modulus on units, `0` elsewhere). -/
lemma genIndex_det_conj [PolishSpace A] :
    genIndex (Jᴴ * H * J).det = genIndex H.det * genIndex J.det ^ 2 := by
  simp [field]

/-- If `n` and `l` are integral and inverse to each other, the Gram matrix `nᴴ * H * n` of `H` in
the basis `n` has a determinant of the same generalised index as `det H`. -/
lemma genIndex_det_conj_of_isIntMatrix [PolishSpace A] (hn : IsIntMatrix R n) (hl : IsIntMatrix R l)
    (hln : l * n = 1) (hnl : n * l = 1) :
    genIndex H.det = genIndex (nᴴ * H * n).det := by
  -- `n * nᴴ` is integral with the integral inverse `lᴴ * l`, so its determinant has `genIndex = 1`.
  have h_inv : lᴴ * l * (n * nᴴ) = 1 := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc l n, hln, ← conjTranspose_mul, hnl]
  obtain ⟨u, hu, hu_eq⟩ : ∃ u ∈ intGL π R, u.val = n * nᴴ := isPrimitiveMatrix_iff.1
    ⟨hn.mul hn.conjTranspose, lᴴ * l, hl.conjTranspose.mul hl, h_inv⟩
  have h_det : (nᴴ * H * n).det = u.1.det * H.det := by
    rw [← det_comm' hnl hln, ← Matrix.mul_assoc, ← hu_eq, det_mul]
  simp [h_det, genIndex_det_eq_one ad.isOpen_isCompact.1 ad.isOpen_isCompact.2 hu]

omit [DecidableEq π] ad in
/-- If the Gram matrix of the columns `(F | p)` for the form `J`, with `c` added on the diagonal of
the `p` block, has a determinant of nonzero generalised index (that is, a unit determinant), then
`F` has a left inverse over `A`. -/
lemma hasLeftInv_of_genIndex_det_ne_zero [DecidableEq ρ] {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A}
    {p : Matrix π ρ A} {c : Aˣ}
    (hN : N = (fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1))
    (h_det : genIndex N.det ≠ 0) : HasLeftInv F := by
  refine ⟨toRows₁ (N⁻¹ * (fromCols F p)ᴴ * J), ?_⟩
  let e : Matrix (σ ⊕ ρ) σ A := fromRows (1 : Matrix σ σ A) (0 : Matrix ρ σ A)
  -- The first block column of `N` is `(F | p)ᴴ * J * F`.
  have h_col : N * e = (fromCols F p)ᴴ * J * F := by
    simp [e, hN, Matrix.add_mul, Matrix.mul_assoc, fromCols_mul_fromRows, fromBlocks_mul_fromRows]
  have h_cancel : N⁻¹ * ((fromCols F p)ᴴ * J * F) = e := by
    rw [← h_col, N.nonsing_inv_mul_cancel_left e (genIndex.apply_ne_zero_iff.1 h_det)]
  -- the definition of `toRows₁` has to unfold, hence `using!`
  simpa [e, ← Matrix.mul_assoc, -fromRows_mul] using! congrArg toRows₁ h_cancel

omit [Fintype π] [DecidableEq π] in
/-- If `F` is integral and the columns of the invertible `a` span `{y | F y integral}`, the index of
`R^σ` in this lattice is the inverse of the generalised index of `det a`. -/
lemma submoduleIndex_intVectors_mul_genIndex_det [PolishSpace A] {a : GL σ A} (hF : IsIntMatrix R F)
    (h_sat : preimageLattice R F = colLattice R a.val) :
    submoduleIndex (intVectors R σ) (preimageLattice R F) * genIndex a.val.det = 1 := by
  have h_le : intVectors R σ ≤ colLattice R a.1 :=
    le_of_le_of_eq (fun v hv ↦ hF.mulVec hv) h_sat
  have h_one : submoduleIndex (colLattice R a.1) (intVectors R σ) = 1 :=
    relIndex_eq_one.2 (toAddSubgroup_mono h_le)
  have h_quot :
      1 / (submoduleIndex (intVectors R σ) (preimageLattice R F) : ℝ) = genIndex a.1.det := by
    simpa [h_one, h_sat] using submoduleIndex_colLattice_div (R := R) (M := a)
  -- the index is nonzero because `genIndex (det a)` is
  have h_pos : 0 < genIndex a.1.det := by simpa using genIndex_pos a.det
  grind

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] ad in
/-- Let `P = (F * a)ᴴ * u` with `u` hermitian and `P * Q = 1`, and let `N` be the Gram matrix of the
columns `(F | p)` for `u` with `c` added on the diagonal of the `p` block. Then the displayed
matrix, one plus a product of a block column and a block row, is `N` between two block triangular
matrices. -/
lemma one_add_fromRows_mul_fromCols_eq [DecidableEq ρ] {u : GL π A} {a : GL σ A}
    {Q : Matrix π σ A} {p : Matrix π ρ A} {c : Aˣ} {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A}
    (h_herm : u.1ᴴ = u.1) (hPQ : (F * a.1)ᴴ * u.1 * Q = 1)
    (hN : N = (fromCols F p)ᴴ * u.1 * fromCols F p + fromBlocks 0 0 0 (c • 1)) :
    1 + fromRows ((F * a.1)ᴴ * u.1) (pᴴ * u.1 * (1 - Q * ((F * a.1)ᴴ * u.1))) *
        fromCols (u⁻¹.1 * ((F * a.1)ᴴ * u.1)ᴴ - Q) (c⁻¹ • p) =
      fromBlocks aᴴ 0 (-pᴴ * u.1 * Q * a.1ᴴ) 1 * N * fromBlocks a 0 0 (c⁻¹ • 1) := by
  -- Write both sides as block matrices and compare the four blocks.
  set P : Matrix σ π A := (F * a.1)ᴴ * u.1
  set C : Matrix ρ σ A := -pᴴ * u.1 * Q * a.1ᴴ
  have hN_blocks : N = fromBlocks (Fᴴ * u.1 * F) (Fᴴ * u.1 * p) (pᴴ * u.1 * F)
      (pᴴ * u.1 * p + c • 1) := by
    simp [hN, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromBlocks_add]
  have hPu : u⁻¹.1 * Pᴴ = F * a.1 := by simp [P, h_herm, ← Matrix.mul_assoc]
  have h₁₁ : 1 + P * (u⁻¹.1 * Pᴴ - Q) = a.1ᴴ * (Fᴴ * u.1 * F) * a.1 := by
    rw [hPu, Matrix.mul_sub, hPQ]
    simp [P, Matrix.mul_assoc]
  have h₂₁ : pᴴ * u.1 * (1 - Q * P) * (u⁻¹.1 * Pᴴ - Q) =
      (C * (Fᴴ * u.1 * F) + pᴴ * u.1 * F) * a.1 := by
    have hQ : (1 - Q * P) * Q = 0 := by simp [Matrix.sub_mul, Matrix.mul_assoc, hPQ]
    rw [Matrix.mul_sub, Matrix.mul_assoc _ (1 - Q * P) Q, hQ, hPu]
    simp [P, C, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, sub_eq_neg_add]
  have h₂₂ : 1 + pᴴ * u.1 * (1 - Q * P) * (c⁻¹ • p) =
      (C * (Fᴴ * u.1 * p) + (pᴴ * u.1 * p + c • 1)) * (c⁻¹ • (1 : Matrix ρ ρ A)) := by
    simp [P, C, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, sub_eq_add_neg, add_assoc,
      add_comm, add_left_comm]
  rw [hN_blocks, fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add, fromBlocks_multiply,
    fromBlocks_multiply, h₁₁, h₂₂, h₂₁]
  simp [P, Matrix.mul_assoc]

variable [PolishSpace A]

/-- Jacobi's identity between the discriminants of a lattice and of its orthogonal complement. Let
`J` be unimodular hermitian, `F` integral and left invertible over `A`, and `n` primitive, with the
columns of `F` orthogonal to those of `n` and as many columns in all as `J` has rows. Take the Gram
matrix of the columns `(F | p)` and add the unit `c` on the diagonal of the `p` block. The
generalised index of its determinant is the product of the generalised index of the determinant on
`n` of the form `J + c⁻¹ J p pᴴ J`, of the square of the index of `R^σ` in `{y | F y integral}`,
and of `genIndex c ^ card ρ`. -/
lemma genIndex_det_orthogonal_mul_submoduleIndex_sq [DecidableEq ρ] {J : Matrix π π A}
    {F : Matrix π σ A} {n : Matrix π τ A} (hJ : IsUnimodular R J) (hF : IsIntMatrix R F)
    (hF_inv : HasLeftInv F) (hn : IsPrimitiveMatrix R n) (hFn : Fᴴ * J * n = 0)
    (hπ : card π = card σ + card τ) (p : Matrix π ρ A) (c : Aˣ) :
    genIndex (nᴴ * (J + c⁻¹ • (J * p * pᴴ * J)) * n).det *
        submoduleIndex (intVectors R σ) (preimageLattice R F) ^ 2 * genIndex c.val ^ card ρ =
      genIndex ((fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1)).det := by
  -- Saturate `F` to a primitive `F * a` with left inverse `r`. With `P = (F * a)ᴴ * J` and
  -- `Q = J⁻¹ * rᴴ`, the integral matrix `B = (Q | n)` has an integral inverse `B'`. Compute the
  -- determinant of one matrix `H` twice: in the basis `B`, and by
  -- `det (1 + X * Y) = det (1 + Y * X)`.
  obtain ⟨a, h_sat, hFa, r, hr, hrFa⟩ := exists_preimageLattice_eq_colLattice (R := R) hF_inv
  obtain ⟨hn_int, l, hl, hln⟩ := hn
  obtain ⟨h_herm, u, hu, rfl⟩ := hJ
  let N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A :=
    (fromCols F p)ᴴ * u.1 * fromCols F p + fromBlocks 0 0 0 (c • 1)
  let P : Matrix σ π A := (F * a.1)ᴴ * u.1
  let Q : Matrix π σ A := u⁻¹.1 * rᴴ
  have hP : IsIntMatrix R P := hFa.conjTranspose.mul hu.isIntMatrix
  have hQ : IsIntMatrix R Q := hu.isIntMatrix_inv.mul hr.conjTranspose
  have hPQ : P * Q = 1 := by simpa [P, Q, Matrix.mul_assoc] using congrArg conjTranspose hrFa
  have hPn : P * n = 0 := by simpa [P, Matrix.mul_assoc] using congrArg (a.1ᴴ * ·) hFn
  let B : Matrix π (σ ⊕ τ) A := fromCols Q n
  let B' : Matrix (σ ⊕ τ) π A := fromRows P (l - l * Q * P)
  have h_left : B' * B = 1 := fromRows_mul_fromCols_eq_one hPQ hPn hln
  have h_right : B * B' = 1 :=
    (mul_eq_one_comm_of_card_eq π (σ ⊕ τ) A (by rw [card_sum, hπ])).2 h_left
  have hB : IsIntMatrix R B := fun i ↦ Sum.rec (hQ i) (hn_int i)
  have hB' : IsIntMatrix R B' := Sum.rec hP (hl.sub ((hl.mul hQ).mul hP))
  let X : Matrix π (σ ⊕ ρ) A := fromCols (u⁻¹.1 * Pᴴ - Q) (c⁻¹ • p)
  let Y : Matrix (σ ⊕ ρ) π A := fromRows P (pᴴ * u.1 * (1 - Q * P))
  let H : Matrix π π A := u.1 * (1 + X * Y)
  -- In the basis `B`, `H` is block triangular with diagonal blocks `1` and the form on `n`.
  have h_tri : (Bᴴ * H * B).det = (nᴴ * (u.1 + c⁻¹ • (u.1 * p * pᴴ * u.1)) * n).det := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul]
    simp [B, H, X, Y, hPQ, hPn, ← conjTranspose_mul, Units.smul_def, Matrix.mul_add, sub_eq_add_neg,
      Matrix.mul_assoc, fromCols_mul_fromRows, Matrix.add_mul]
  -- `1 + Y * X` is `N` up to two block triangular factors, of determinants `det aᴴ` and
  -- `det a * c⁻¹ ^ card ρ`.
  have h_swap :
      1 + Y * X = fromBlocks aᴴ 0 (-pᴴ * u.1 * Q * a.1ᴴ) 1 * N * fromBlocks a 0 0 (c⁻¹ • 1) :=
    one_add_fromRows_mul_fromCols_eq h_herm hPQ rfl
  have h_factor : genIndex H.det =
      genIndex N.det * genIndex a.1.det ^ 2 * genIndex c⁻¹.1 ^ card ρ := by
    rw [det_mul, det_one_add_mul_comm, h_swap]
    simp [Units.smul_def, genIndex_det_eq_one ad.isOpen_isCompact.1 ad.isOpen_isCompact.2 hu]
    ring
  -- Equate the two computations of `genIndex H.det` and cancel the factors of `a` and of `c`.
  calc _ = genIndex N.det *
        (submoduleIndex (intVectors R σ) (preimageLattice R F) * genIndex a.1.det) ^ 2 *
          (genIndex c.1 * genIndex c⁻¹.1) ^ card ρ := by
        rw [← h_tri, ← genIndex_det_conj_of_isIntMatrix hB hB' h_left h_right, h_factor]
        ring
    _ = genIndex N.det := by
        rw [submoduleIndex_intVectors_mul_genIndex_det hF h_sat, ← map_mul]
        simp

/-- Jacobi's identity, over `R ⊂ A` modelled on `Ô ⊂ 𝔸_f` (`IsAdelic R`). Let `J` be unimodular
hermitian, `F` integral and `n` primitive, with `Fᴴ J n = 0` and `card π = card σ + card τ`; let `N`
be `(F | p)ᴴ J (F | p)` plus the unit `c` on the diagonal of the `p` block, and let `F` be left
invertible or `genIndex N.det ≠ 0`, where `genIndex a` is the inverse of the Haar-measure scaling
factor of multiplication by `a` (`0` for a non-unit). Then (a) every `u` with `nᴴ J u = 0` equals
`F v` for some `v` over `A`, and (b) `genIndex N.det` is the product of
`genIndex det (nᴴ (J + c⁻¹ J p pᴴ J) n)`, the square of the index of `R^σ` in `{y | F y integral}`,
and `genIndex c ^ card ρ`. -/
lemma Filling.jacobi_perp_discriminant [DecidableEq ρ] {J : Matrix π π A} {F : Matrix π σ A}
    {n : Matrix π τ A} {N : Matrix (σ ⊕ ρ) (σ ⊕ ρ) A} (hJ : IsUnimodular R J)
    (hF : IsIntMatrix R F) (hn : IsPrimitiveMatrix R n) (hFn : Fᴴ * J * n = 0)
    (hπ : card π = card σ + card τ) (p : Matrix π ρ A) (c : Aˣ)
    (hN : N = (fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 (c • 1))
    (hFN : HasLeftInv F ∨ genIndex N.det ≠ 0) :
    -- (a)
    (∀ u : π → A, nᴴ *ᵥ J *ᵥ u = 0 → ∃ v : σ → A, F *ᵥ v = u) ∧
    -- (b)
    genIndex (nᴴ * (J + c⁻¹ • (J * p * pᴴ * J)) * n).det *
        submoduleIndex (intVectors R σ) (preimageLattice R F) ^ 2 * genIndex c.val ^ card ρ =
      genIndex N.det := by
  have hF_inv : HasLeftInv F := hFN.elim id (hasLeftInv_of_genIndex_det_ne_zero hN)
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · obtain ⟨h_herm, J, -, rfl⟩ := hJ
    obtain ⟨-, l, -, hln⟩ := hn
    exact exists_mulVec_eq_of_orthogonal h_herm hF_inv ⟨l, hln⟩ hFn hπ hu
  · simpa only [hN] using genIndex_det_orthogonal_mul_submoduleIndex_sq hJ hF hF_inv hn hFn hπ p c

end LatticeComplement

/-! ## The quotient of a unimodular lattice by an isotropic sublattice -/

/-!
## Covolumes of scaled lattices and boxes of fundamental domains

Fundamental domains are strict: every point has exactly one translate in `F`.
-/

/-! ## Lattices with an integral Gram matrix -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.SiegelLemma
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Discriminants of sublattices, Siegel's lemma and a height zeta function of subspaces

Let `E` be a CM field containing a primitive 5040th root of unity, `𝔸f E` its finite adeles and
`Ô E` their integers. A lattice is given by an adelic basis: a matrix over `E`, embedded by
`New.Filling.finAdeleMatrix`, times a matrix over the finite adeles. Subspaces `T` of `E^κ` have
heights relative to the lattice `E^κ ∩ u Ô^κ` of a finite adelic unitary matrix `u : New.Gf E κ`.
Here `d T = New.Filling.sublatticeDiscriminant u.val.val_inv T` is the discriminant of `T ∩ u Ô^κ`;
the first argument proves `u u⁻¹ = 1`.

## Main definitions and results

* `New.Filling.sublatticeBasis`, `New.Filling.sublatticeDiscriminant`: a basis and the discriminant
  of the points of a subspace `V` that `H` makes integral.
* `New.Filling.siegel_lemma`: a subspace of codimension `s` is cut out by `s` short vectors.
* `New.Filling.tsum_sublatticeDiscriminant_inv_le`: an explicit bound for `∑ (d T)⁻¹ ^ (#κ + 1)`
  over the subspaces `T` of `E^κ` of codimension `s`. It follows from `New.Filling.siegel_lemma`:
  each `T` is charged to its tuple of vectors, and a packing bound sums over the lattice.

Notions from other files:
* `New.CMType E`: `E` is a CM number field (it extends `NumberField E` and `IsCMField E`) with a
  chosen complex embedding `Φ v` inducing each infinite place `v`.
* `New.IsPrimitiveMatrix O X`: `X` has entries in `O` and a left inverse with entries in `O`.
* `New.genIndex a`: the inverse of the factor by which a unit `a` scales Haar measure, `0` for a
  non-unit.

## Relation to the literature

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). It is stated for lattices in the
genus of the standard hermitian lattice over a stably unramified CM field
(`New.HasPrimitiveRoot5040`: `E` contains a primitive `5040`-th root of unity). A subspace is cut
out by lattice vectors; a power of the product of their norms is bounded by an explicit constant,
depending on the degree, the codimension and the root discriminant, times its discriminant. Source:
E. Bombieri, J. Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).
-/

noncomputable section

namespace New.Filling

/-! ## Adelic matrices, bases along a kernel, and discriminants of subspaces -/

section GramLiouville

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module

variable {E P σ τ m n k : Type} [Field E] [NumberField E] [IsCMField E] [Fintype P] [Fintype σ]
  [DecidableEq σ] [Field k]

/-- A complex embedding of a CM field commutes with conjugation, hence with the conjugate
transpose of matrices. -/
lemma map_conjTranspose (M : Matrix m n E) (φ : E →+* ℂ) : Mᴴ.map φ = (M.map φ)ᴴ := by aesop

/-! ### Splitting along a kernel -/

omit [Fintype σ] [DecidableEq σ] in
/-- If the column span of `y` lies in the kernel of `A`, then `A * y = 0`. -/
lemma mul_eq_zero_of_colSpan_le_ker [Fintype τ] {y : Matrix P τ k} {A : Matrix σ P k}
    (h_le : colSpan y ≤ A.mulVecLin.ker) : A * y = 0 := by
  simpa [SetLike.le_def, ext_iff_mulVec] using h_le

/-! ### The discriminant of the integral points of a subspace -/

variable [HasPrimitiveRoot5040 E] {L : Matrix σ P (𝔸f E)} {H : Matrix P σ (𝔸f E)}

lemma isPrimitiveMatrix_mul_sublatticeBasis (hLH : L * H = 1) (V : Submodule E (σ → E)) :
    IsPrimitiveMatrix (Ô E) (H * (sublatticeBasis hLH V).val) :=
  (sublatticeBasis hLH V).property.left

/-- The chosen basis is `y a`, with the columns of `y` a basis of `V` over `E` and `a` invertible
over `𝔸_f`. -/
lemma exists_sublatticeBasis_eq_finAdeleMatrix_mul (hLH : L * H = 1) (V : Submodule E (σ → E)) :
    ∃ᵉ (y : Matrix σ (Fin (finrank E V)) E) (a : GL (Fin (finrank E V)) (𝔸f E)),
      HasLeftInv y ∧ colSpan y = V ∧ (sublatticeBasis hLH V).val = finAdeleMatrix y * a.val :=
  (sublatticeBasis hLH V).property.right

end GramLiouville

/-!
## Siegel's lemma and convergence of the height zeta function

`(stdSpace E κ).move (1, u)` is `E^κ` with the form `∑ x_i x̄_i` and the point `u`.
`.baseLattice` is its lattice `E^κ ∩ u Ô^κ`, `.archCoords` the vector of complex coordinates at all
infinite places, and `numInfPlaces E` the number of infinite places.
-/

section SiegelLemma

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.ENNReal _root_.GRHReadable.New.Space _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.New.Core _root_.Prod

section Steps

variable {E κ : Type} [Field E] [CMType E] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Let `E` be a CM field with a chosen CM type (`CMType E`), and let `ᴴ` be the conjugate
transpose for its complex conjugation. If `x` is a left invertible `κ × t` matrix over `E` and
`t + s = #κ`, the hermitian orthogonal `ker xᴴ` of its columns has dimension `s`. -/
lemma finrank_ker_conjTranspose {t s : ℕ} (hts : t + s = Fintype.card κ) {x : Matrix κ (Fin t) E}
    (hx : HasLeftInv x) : Module.finrank E xᴴ.mulVecLin.ker = s := by
  obtain ⟨k, hk⟩ := hx
  have h_range : xᴴ.mulVecLin.range = ⊤ :=
    LinearMap.range_eq_top.2 fun v ↦ ⟨kᴴ *ᵥ v, by simp [← conjTranspose_mul, hk]⟩
  have h_rank := xᴴ.mulVecLin.finrank_range_add_finrank_ker
  rw [h_range, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin] at h_rank
  omega

/-- Let `E` be a CM field with a chosen CM type (`CMType E`), and let `x`, `y`, `B` be matrices over
`E`. If the columns of `y` span the hermitian orthogonal `ker xᴴ` of the columns of `x` and `B` is
invertible, then the hermitian orthogonal of the columns of `y Bᵀ` is the column span of `x`. -/
lemma ker_conjTranspose_mul_transpose {t s : ℕ} {x : Matrix κ (Fin t) E} {y : Matrix κ (Fin s) E}
    (hy : colSpan y = xᴴ.mulVecLin.ker) {B : Matrix (Fin s) (Fin s) E} (hB : B.det ≠ 0) :
    (y * Bᵀ)ᴴ.mulVecLin.ker = colSpan x := by
  have hxy : xᴴ * y = 0 := mul_eq_zero_of_colSpan_le_ker hy.le
  have hyx : yᴴ * x = 0 := by simpa using congrArg conjTranspose hxy
  obtain ⟨f, g, h_split⟩ := exists_mul_add_mul_eq_one hy.ge
  have h_split' : fᴴ * yᴴ + x * gᴴ = 1 := by simpa using congrArg conjTranspose h_split
  refine le_antisymm ?_ ?_
  · intro v (hv : (y * Bᵀ)ᴴ *ᵥ v = 0)
    refine ⟨gᴴ *ᵥ v, ?_⟩
    have hyv : yᴴ *ᵥ v = 0 := by simpa [hB] using congrArg (Bᵀᴴ⁻¹ *ᵥ ·) hv
    calc x *ᵥ gᴴ *ᵥ v = (fᴴ * yᴴ + x * gᴴ) *ᵥ v := by
          rw [add_mulVec, ← mulVec_mulVec, hyv, mulVec_zero, zero_add, mulVec_mulVec]
      _ = v := by rw [h_split', one_mulVec]
  · simp [SetLike.le_def, hyx, Matrix.mul_assoc]

/-- Orthogonal lattices have the same discriminant. Let `E` be a CM field with a chosen CM type
(`CMType E`), containing a primitive `5040`-th root of unity, and let `u` be a finite adelic unitary
matrix. Let `x` and `y` be matrices over `E` with `#κ` columns in all and `xᴴ y = 0`. Let `b` and
`a` be invertible over `𝔸_f`, with `u⁻¹ x b` and `u⁻¹ y a` primitive. Then
`[det a]² |N(det yᴴ y)| = [det (x b)ᴴ (x b)]`. Here `[·]` is the generalised index `genIndex`: at a
unit the inverse of the factor by which it scales Haar measure on the finite adeles, so `|N(z)|` at
a nonzero `z ∈ E`, and `0` at a non-unit. `N` is the norm from `E` to `ℚ`. -/
lemma genIndex_sq_mul_abs_norm_eq [HasPrimitiveRoot5040 E] (u : Gf E κ) {t s : ℕ}
    (hts : t + s = Fintype.card κ)
    {x : Matrix κ (Fin t) E} {y : Matrix κ (Fin s) E} (hxy : xᴴ * y = 0)
    {b : GL (Fin t) (𝔸f E)} {a : GL (Fin s) (𝔸f E)}
    (hx_prim : IsPrimitiveMatrix (Ô E) (u.val.inv * (finAdeleMatrix x * b.val)))
    (hy_prim : IsPrimitiveMatrix (Ô E) (u.val.inv * (finAdeleMatrix y * a.val))) :
    genIndex a.val.det ^ 2 * |(Algebra.norm ℚ (yᴴ * y).det : ℝ)| =
      genIndex ((finAdeleMatrix x * b.val)ᴴ * (finAdeleMatrix x * b.val)).det := by
  -- Jacobi's identity for `u⁻¹ m` and `u⁻¹ w`, where `m = x b` and `w = y a`: the lattice index in
  -- it is `1` as `u⁻¹ m` is primitive, and the unitary `u⁻¹` drops out of the Gram matrices.
  set m : Matrix κ (Fin t) (𝔸f E) := finAdeleMatrix x * b.val with hm
  obtain ⟨hm_int, p, hp_int, hp⟩ := hx_prim
  have h_gram {i j : ℕ} (A : Matrix κ (Fin i) (𝔸f E)) (B : Matrix κ (Fin j) (𝔸f E)) :
      (u.val.inv * A)ᴴ * (u.val.inv * B) = Aᴴ * B := by
    simpa using U.gram_invariant u⁻¹ A B
  let w : Matrix κ (Fin s) (𝔸f E) := finAdeleMatrix y * a.val
  -- As `xᴴ y = 0`, also `(u⁻¹ m)ᴴ (u⁻¹ w) = mᴴ w = bᴴ (xᴴ y) a = 0`.
  have h_perp : (u.val.inv * m)ᴴ * (u.val.inv * w) = 0 := by
    have h_mw : mᴴ * w = b.valᴴ * finAdeleMatrix (xᴴ * y) * a.val := by
      simp [hm, w, finAdeleMatrix_conjTranspose, Matrix.mul_assoc]
    rw [h_gram, h_mw]
    simp [hxy]
  have h_index :
      submoduleIndex (intVectors (Ô E) (Fin t)) (preimageLattice (Ô E) (u.val.inv * m)) = 1 :=
    relIndex_eq_one.2 fun v hv ↦ by
      have hv_int : p *ᵥ (u.val.inv * m) *ᵥ v ∈ intVectors (Ô E) (Fin t) := hp_int.mulVec hv
      rwa [mulVec_mulVec, hp, one_mulVec] at hv_int
  have h_disc : genIndex ((u.val.inv * w)ᴴ * (u.val.inv * w)).det =
      genIndex ((u.val.inv * m)ᴴ * (u.val.inv * m)).det := by
    set F : Matrix κ (Fin t) (𝔸f E) := u.val.inv * m
    -- Take the extra columns to be zero, with `c = 1`; the Gram matrix is then block diagonal.
    obtain ⟨-, h_jacobi⟩ := jacobi_perp_discriminant (p := (0 : Matrix κ κ (𝔸f E))) (c := 1)
      (show IsUnimodular (Ô E) (1 : Matrix κ κ (𝔸f E)) by simp [IsUnimodular]) hm_int hy_prim
      (by rwa [Matrix.mul_one]) (by simp [hts]) rfl (.inl ⟨p, hp⟩)
    have h_block : (fromCols F 0)ᴴ * (1 : Matrix κ κ (𝔸f E)) * fromCols F (0 : Matrix κ κ (𝔸f E)) +
        fromBlocks 0 0 0 ((1 : (𝔸f E)ˣ) • 1) =
          fromBlocks (Fᴴ * F) 0 0 (1 : Matrix κ κ (𝔸f E)) := by
      rw [Matrix.mul_one, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]
      simp [fromBlocks_add]
    rw [h_index, h_block] at h_jacobi
    simpa [w, Matrix.mul_assoc] using h_jacobi
  have h_conj : wᴴ * w = a.valᴴ * finAdeleMatrix (yᴴ * y) * a.val := by
    simp [w, finAdeleMatrix_conjTranspose, Matrix.mul_assoc]
  rw [h_gram, h_gram, h_conj, det_mul, det_mul, det_conjTranspose] at h_disc
  -- The generalised index of an element of `E` is the absolute value of its norm.
  simpa [field, ← mapMatrix_apply, ← map_det] using h_disc

omit [DecidableEq κ] in
/-- Let `r v` make the columns of `y` orthonormal at each infinite place `v`, with embedding `Φ v`,
and let `a` be invertible over `𝔸_f`. Then `ideleAbs` of the determinant of `mkAdelicGL (r, a)`,
times `√([det a]² |N(det yᴴ y)|)`, is at least `1`. Here `[·]` is the generalised index `genIndex`:
at a unit it is the inverse of the factor by which the unit scales Haar measure on the finite
adeles, and at a non-unit it is `0`. `N` is the norm from `E` to `ℚ`. -/
lemma one_le_ideleAbs_det_mul_sqrt {s : ℕ} {y : Matrix κ (Fin s) E}
    {r : InfinitePlace E → GL (Fin s) ℂ}
    (hr : ∀ v : InfinitePlace E, (y.map (Φ v) * (r v).val)ᴴ * (y.map (Φ v) * (r v).val) = 1)
    (a : GL (Fin s) (𝔸f E)) :
    1 ≤ ideleAbs (mkAdelicGL (r, a)).det *
      √(genIndex a.val.det ^ 2 * |(Algebra.norm ℚ (yᴴ * y).det : ℝ)|) := by
  -- The infinite part cancels the norm of `det yᴴ y`, the finite part the index of `det a`.
  have hr_det (v : InfinitePlace E) : ‖(r v).val.det‖ ^ 2 * ‖Φ v (yᴴ * y).det‖ = 1 := by
    have h_one : (r v).valᴴ * (yᴴ * y).map (Φ v) * (r v).val = 1 := by
      simpa [← map_conjTranspose, Matrix.map_mul, Matrix.mul_assoc] using hr v
    have h_det : star (r v).val.det * Φ v (yᴴ * y).det * (r v).val.det = 1 := by
      simpa [← mapMatrix_apply, ← map_det] using congrArg Matrix.det h_one
    simpa [sq, mul_right_comm] using congrArg (‖·‖) h_det
  have ha : genIndex a.val.det = (finIdeleAbs a.det)⁻¹ := genIndex_eq_inv_finIdeleAbs a.det
  have ha_pos : 0 < finIdeleAbs a.det := by simp [finIdeleAbs]
  have h_pos : 0 < ∏ v, ‖(r v).val.det‖ ^ 2 := prod_pos fun v _ ↦ by
    simp [GeneralLinearGroup.det_ne_zero]
  have h_norm : |(Algebra.norm ℚ (yᴴ * y).det : ℝ)| = (∏ v, ‖(r v).val.det‖ ^ 2)⁻¹ ^ 2 := by
    rw [abs_norm_eq_prod_norm_sq, prod_pow]
    congr 1
    exact eq_inv_of_mul_eq_one_right (by simp [← prod_mul_distrib, hr_det])
  rw [ideleAbs_det_mkAdelicGL, ha, h_norm, ← mul_pow, Real.sqrt_sq (by positivity)]
  exact le_of_eq (by field_simp)

/-- Let `r v` make the columns of `y` orthonormal at each infinite place `v`, with embedding `Φ v`.
Then the Euclidean length of `y c` over all infinite places is that of the vectors `(r v)⁻¹ (Φ v c)`
taken together. -/
lemma norm_archCoords_mulVec (u : Gf E κ) {s : ℕ} {y : Matrix κ (Fin s) E}
    {r : InfinitePlace E → GL (Fin s) ℂ}
    (hr : ∀ v : InfinitePlace E, (y.map (Φ v) * (r v).val)ᴴ * (y.map (Φ v) * (r v).val) = 1)
    (c : Fin s → E) :
    ‖((stdSpace E κ).move (1, u)).archCoords (y *ᵥ c)‖ =
      √(∑ v : InfinitePlace E, ∑ i : Fin s, ‖((r v)⁻¹.val *ᵥ Φ v ∘ c) i‖ ^ 2) := by
  -- At the place `v` the vector `y c` is the image of `(r v)⁻¹ c` under the isometry `y (r v)`.
  have h_coord (v : InfinitePlace E) (i : κ) :
      (((stdSpace E κ).move (1, u)).vecAtPoint (y *ᵥ c) i).1 v = (y.map (Φ v) *ᵥ Φ v ∘ c) i := by
    rw [vecAtPoint_move]
    simp [Space.vecAtPoint, mulVec_eq_sum, fst_sum, Matrix.one_apply]
  have h_iso (v : InfinitePlace E) : ∑ i : κ, ‖(y.map (Φ v) *ᵥ Φ v ∘ c) i‖ ^ 2 =
      ∑ i : Fin s, ‖((r v)⁻¹.val *ᵥ Φ v ∘ c) i‖ ^ 2 := by
    rw [← sum_norm_sq_mulVec_of_isometry (hr v), mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]
  simp only [PiLp.norm_eq_of_L2, sum_prod_type, archCoords, AddMonoidHom.mk'_apply, h_coord, h_iso]

/-- The length `frameLength` of a rational vector `c` at the adelic matrix `mkAdelicGL (r, a)`, with
infinite part `r` and finite part `a`, is the Euclidean length of the vectors `(r v)⁻¹ (Φ v c)` over
all infinite places `v`, with embedding `Φ v`. -/
lemma frameLength_mkAdelicGL {s : ℕ} (r : InfinitePlace E → GL (Fin s) ℂ) (a : GL (Fin s) (𝔸f E))
    (c : Fin s → E) :
    frameLength (mkAdelicGL (r, a)) c =
      √(∑ v : InfinitePlace E, ∑ i : Fin s, ‖((r v)⁻¹.val *ᵥ Φ v ∘ c) i‖ ^ 2) := by
  have h_coord (z : InfinitePlace E → GL (Fin s) ℂ) (v : InfinitePlace E) (i : Fin s) :
      (((mkAdelicGL (z, a⁻¹)).val *ᵥ toAdele ∘ c) i).1 v = ((z v).val *ᵥ Φ v ∘ c) i := by
    simp [mulVec_eq_sum, fst_sum]
  simp only [frameLength, PiLp.norm_eq_of_L2, sum_prod_type, ← map_inv, Prod.inv_mk, h_coord,
    Pi.inv_apply]

/-- Let `u` be a finite adelic unitary matrix. If `u⁻¹ y Bᵀ` is integral, its `i`-th column shows
that the rational vector `y (B i)` lies in the lattice `((stdSpace E κ).move (1, u)).baseLattice`,
which is `E^κ ∩ u Ô^κ`. -/
lemma mulVec_mem_baseLattice (u : Gf E κ) {s : ℕ} {y : Matrix κ (Fin s) E}
    {B : Matrix (Fin s) (Fin s) E}
    (h_int : IsIntMatrix (Ô E) (u.val.inv * (finAdeleMatrix y * finAdeleMatrix Bᵀ))) (i : Fin s) :
    y *ᵥ B i ∈ ((stdSpace E κ).move (1, u)).baseLattice := by
  -- The finite part of the `j`-th coordinate of `u⁻¹ y (B i)` is the entry `(j, i)` of `u⁻¹ y Bᵀ`;
  -- `vecAtPoint_move` must fire before `vecAtPoint` is unfolded.
  intro j
  change (((stdSpace E κ).move (1, u)).vecAtPoint (y *ᵥ B i) j).2 ∈ Ô E
  simpa [↓vecAtPoint_move, mulVec, mul_apply, Space.vecAtPoint, dotProduct, snd_sum] using
    h_int j i

/-- Let `u` be a finite adelic unitary matrix. A nonzero vector of the lattice
`((stdSpace E κ).move (1, u)).baseLattice`, which is `E^κ ∩ u Ô^κ`, has Euclidean length at least
`1` over all infinite places. -/
lemma one_le_norm_archCoords (u : Gf E κ) {x : κ → E}
    (hx_mem : x ∈ ((stdSpace E κ).move (1, u)).baseLattice) (hx_ne : x ≠ 0) :
    1 ≤ ‖((stdSpace E κ).move (1, u)).archCoords x‖ :=
  (one_le_firstMinimum fun _ _ ↦ rfl).trans (firstMinimum_le hx_mem hx_ne)

/-- Minkowski's second theorem for the adelic matrix `(r, a)`, with infinite part `r` and finite
part `a`: there is an invertible `B` over `E` such that `a⁻¹ Bᵀ` is integral and the rows `B i`
satisfy `|det (r, a)| * ∏ (len (B i)) ^ (2 f) ≤ (2 f s rd) ^ (f s)`. Here `len c` is the length
`frameLength (mkAdelicGL (r, a)) c`: the Euclidean norm of the vectors `(r v)⁻¹ (Φ v c)` at all
infinite places `v` taken together, with `Φ v` the embedding at `v`. Further, `|·|` is the idele
absolute value, `f` the number of infinite places and `rd` the root discriminant. -/
lemma exists_det_ne_zero_prod_frameLength_le {s : ℕ} (r : InfinitePlace E → GL (Fin s) ℂ)
    (a : GL (Fin s) (𝔸f E)) :
    ∃ B : Matrix (Fin s) (Fin s) E, B.det ≠ 0 ∧
      IsIntMatrix (Ô E) (a.inv * finAdeleMatrix Bᵀ) ∧
      ideleAbs (mkAdelicGL (r, a)).det *
          ∏ i : Fin s, frameLength (mkAdelicGL (r, a)) (B i) ^ (2 * numInfPlaces E) ≤
        (2 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) := by
  have h_basis := minkowski_second_theorem (mkAdelicGL (r, a))
  rw [Fintype.card_fin] at h_basis
  obtain ⟨B, hB_indep, hB_int, -, h_mink⟩ := h_basis
  have hB_unit : IsUnit (of B) := Matrix.linearIndependent_rows_iff_isUnit.1 hB_indep
  refine ⟨of B, ((isUnit_iff_isUnit_det _).1 hB_unit).ne_zero, fun j i ↦ ?_, h_mink⟩
  rw [← show (((mkAdelicGL (r, a))⁻¹.val *ᵥ toAdele ∘ B i) j).2 =
    (a.inv * finAdeleMatrix (of B)ᵀ) j i from snd_sum]
  exact hB_int i j

end Steps

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- A form of Siegel's lemma (compare Bombieri–Vaaler). A subspace `T` of `E^κ` of codimension `s`
is (a) the hermitian orthogonal of `s` vectors `X i` that are (b) nonzero and in `E^κ ∩ u Ô^κ`, with
(c) `(∏ ‖X i‖) ^ (2 f) ≤ (8 f s rd) ^ (f s) * d`. The length is Euclidean over all `f` infinite
places together and `rd` is the root discriminant. -/
lemma siegel_lemma (u : Gf E κ) {T : Submodule E (κ → E)} {s : ℕ}
    (hs : Module.finrank E T + s = Fintype.card κ) :
    ∃ X : Matrix (Fin s) κ E,
      -- (a) `T` is the hermitian orthogonal of the rows of `X`
      Xᵀᴴ.mulVecLin.ker = T ∧
      -- (b) the rows are nonzero lattice vectors
      (∀ i : Fin s, X i ∈ ((stdSpace E κ).move (1, u)).baseLattice ∧ X i ≠ 0) ∧
      -- (c) the bound for the product of their lengths
      (∏ i : Fin s, ‖((stdSpace E κ).move (1, u)).archCoords (X i)‖) ^ (2 * numInfPlaces E) ≤
        (8 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) *
          sublatticeDiscriminant u.val.val_inv T := by
  -- Take lattice bases `x b` of `T` and `y a` of its orthogonal complement; by Jacobi's identity
  -- their discriminants agree. Minkowski's second theorem gives short lattice vectors `y B i`.
  unfold sublatticeDiscriminant
  set m : Matrix κ (Fin (Module.finrank E T)) (𝔸f E) := (sublatticeBasis u.val.val_inv T).val
  have hm_prim : IsPrimitiveMatrix (Ô E) (u.val.inv * m) :=
    isPrimitiveMatrix_mul_sublatticeBasis u.val.val_inv T
  obtain ⟨x, b, hx_inv, hx, hm⟩ :
      ∃ᵉ (x : Matrix κ (Fin (Module.finrank E T)) E) (b : GL (Fin (Module.finrank E T)) (𝔸f E)),
        HasLeftInv x ∧ colSpan x = T ∧ m = finAdeleMatrix x * b.val :=
    exists_sublatticeBasis_eq_finAdeleMatrix_mul u.val.val_inv T
  obtain ⟨y, a, ⟨l, hl⟩, hy, hy_prim⟩ : ∃ᵉ (y : Matrix κ (Fin s) E) (a : GL (Fin s) (𝔸f E)),
      HasLeftInv y ∧ colSpan y = xᴴ.mulVecLin.ker ∧
        IsPrimitiveMatrix (Ô E) (u.val.inv * (finAdeleMatrix y * a.val)) :=
    exists_isPrimitiveMatrix_mul_finAdeleMatrix u.val.val_inv _
      (finrank_ker_conjTranspose hs hx_inv)
  have h_jacobi :
      genIndex a.val.det ^ 2 * |(Algebra.norm ℚ (yᴴ * y).det : ℝ)| = genIndex (mᴴ * m).det := by
    rw [hm] at hm_prim ⊢
    exact genIndex_sq_mul_abs_norm_eq u hs (mul_eq_zero_of_colSpan_le_ker hy.le) hm_prim hy_prim
  -- At each infinite place make the columns of `y` orthonormal by `r v`.
  have h_orth (v : InfinitePlace E) :
      ∃ r : GL (Fin s) ℂ, (y.map (Φ v) * r.val)ᴴ * (y.map (Φ v) * r.val) = 1 :=
    have h_inv : l.map (Φ v) * y.map (Φ v) = 1 := by simp [← Matrix.map_mul, hl]
    (exists_orthonormal_mul id ⟨l.map (Φ v), h_inv⟩).imp fun _ ↦ And.right
  choose r hr using h_orth
  have h_vol : 1 ≤ ideleAbs (mkAdelicGL (r, a)).det * √(genIndex (mᴴ * m).det) := by
    rw [← h_jacobi]
    exact one_le_ideleAbs_det_mul_sqrt hr a
  -- Minkowski's second theorem for `(r, a)`: a rational basis `B i` with `a⁻¹ B i` integral and a
  -- bounded product of the lengths of the `r⁻¹ B i`, which are those of the `y B i`.
  obtain ⟨B, hB_det, haB, h_mink⟩ := exists_det_ne_zero_prod_frameLength_le r a
  simp only [frameLength_mkAdelicGL, ← norm_archCoords_mulVec u hr] at h_mink
  refine ⟨fun i ↦ y *ᵥ B i, ?_, fun i ↦ ⟨?_, fun h_zero : y *ᵥ B i = 0 ↦ ?_⟩, ?_⟩
  · exact (ker_conjTranspose_mul_transpose hy hB_det).trans hx
  · -- `u⁻¹ y Bᵀ = (u⁻¹ y a) (a⁻¹ Bᵀ)` is a product of integral matrices.
    obtain ⟨hy_int, -⟩ := hy_prim
    exact mulVec_mem_baseLattice u (by simpa [Matrix.mul_assoc] using hy_int.mul haB) i
  · have hBi : B i = 0 := by simpa [hl] using congrArg (l *ᵥ ·) h_zero
    exact hB_det (det_eq_zero_of_row_eq_zero i (congrFun hBi))
  · -- Trade the determinant of `(r, a)` for the discriminant by `h_vol`.
    have h_rootDiscr_pos : 0 < rootDiscr E := rootDiscr_pos E
    calc
      _ ≤ (ideleAbs (mkAdelicGL (r, a)).det *
            ∏ i : Fin s, ‖((stdSpace E κ).move (1, u)).archCoords (y *ᵥ B i)‖ ^
              (2 * numInfPlaces E)) * √(genIndex (mᴴ * m).det) := by
        grw [mul_right_comm, ← h_vol, one_mul, prod_pow]
      _ ≤ (8 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) *
          √(genIndex (mᴴ * m).det) := by
        grw [h_mink]
        gcongr
        norm_num

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Siegel's lemma, raised to the power `k + 1` with `k = #κ`, as a bound for one term of the height
zeta function. A subspace `T` of `E^κ` of codimension `s` is the hermitian orthogonal of `s` nonzero
vectors `X i` of `E^κ ∩ u Ô^κ` with `(d T)⁻¹ ^ (k + 1) ≤ ∏ (‖X i‖⁻¹ ^ (2 n) C)`, where
`n = f (k + 1)`, `C = (8 f k rd) ^ n`, `f` is the number of infinite places and `rd` the root
discriminant. -/
lemma exists_inv_sublatticeDiscriminant_pow_le_prod (u : Gf E κ) {T : Submodule E (κ → E)} {s : ℕ}
    (hs : Module.finrank E T + s = Fintype.card κ) :
    ∃ X : Matrix (Fin s) κ E,
      Xᵀᴴ.mulVecLin.ker = T ∧
      (∀ i : Fin s, X i ∈ ((stdSpace E κ).move (1, u)).baseLattice ∧ X i ≠ 0) ∧
      (sublatticeDiscriminant u.val.val_inv T ^ (Fintype.card κ + 1))⁻¹ ≤
        ∏ i : Fin s, ‖((stdSpace E κ).move (1, u)).archCoords (X i)‖⁻¹ ^
            (2 * (numInfPlaces E * (Fintype.card κ + 1))) *
          (8 * (numInfPlaces E * Fintype.card κ) * rootDiscr E) ^
            (numInfPlaces E * (Fintype.card κ + 1)) := by
  obtain ⟨X, h_ker, hX, h_siegel⟩ := siegel_lemma u hs
  refine ⟨X, h_ker, hX, ?_⟩
  set d : ℝ := sublatticeDiscriminant u.val.val_inv T
  set P : ℝ := ∏ i, ‖((stdSpace E κ).move (1, u)).archCoords (X i)‖
  set n : ℕ := numInfPlaces E * (card κ + 1) with hn
  set C : ℝ := (8 * (numInfPlaces E * card κ) * rootDiscr E) ^ n with hC
  have h_rootDiscr_nonneg : 0 ≤ rootDiscr E := Real.rpow_nonneg (by positivity) _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hP : 1 ≤ P := Finset.one_le_prod fun i _ ↦ one_le_norm_archCoords u (hX i).left (hX i).right
  have h_pow : P ^ (2 * n) ≤ C ^ s * d ^ (card κ + 1) :=
    calc
      _ = (P ^ (2 * numInfPlaces E)) ^ (card κ + 1) := by rw [hn, ← pow_mul, mul_assoc]
      _ ≤ ((8 * (numInfPlaces E * card κ) * rootDiscr E) ^ (numInfPlaces E * s) * d) ^
          (card κ + 1) := by
        grw [h_siegel]
        gcongr
        omega
      _ = C ^ s * d ^ (card κ + 1) := by
        rw [hC, hn, mul_pow, ← pow_mul, ← pow_mul, mul_right_comm _ s]
  calc
    _ ≤ C ^ s / P ^ (2 * n) := by
      rw [inv_eq_one_div]
      exact div_le_of_le_mul₀ (by positivity) (by positivity)
        (by rwa [div_mul_eq_mul_div, one_le_div (by positivity)])
    _ = _ := by simp [P, field, prod_pow, prod_mul_distrib]

/-- The height zeta function of the subspaces of codimension `s` converges at `k + 1`, `k = #κ`.
Then `∑ (d T)⁻¹ ^ (k + 1) ≤ (200 f k rd) ^ (f (k + 1) s)`, the sum over all subspaces `T` of `E^κ`
of codimension `s`. Here `rd` is the root discriminant of `E` and `f = numInfPlaces E` the number of
infinite places. -/
lemma tsum_sublatticeDiscriminant_inv_le (u : Gf E κ) (s : ℕ) :
    ∑' T : {T : Submodule E (κ → E) // Module.finrank E T + s = Fintype.card κ},
        ENNReal.ofReal (sublatticeDiscriminant u.val.val_inv T.val ^ (Fintype.card κ + 1))⁻¹ ≤
      ENNReal.ofReal
        ((200 * (numInfPlaces E * Fintype.card κ) * rootDiscr E) ^
          (numInfPlaces E * (Fintype.card κ + 1) * s)) := by
  -- By `siegel_lemma`, in the form `exists_inv_sublatticeDiscriminant_pow_le_prod`, each `T` is the
  -- orthogonal of a tuple `X` of nonzero lattice vectors whose weight bounds the term of `T`; the
  -- sum over tuples is a power of a sum over the lattice.
  let V : Space E κ 1 := (stdSpace E κ).move (1, u)
  let L : Set (κ → E) := {x ∈ V.baseLattice | x ≠ 0}
  let n : ℕ := numInfPlaces E * (card κ + 1)
  let C : ℝ := (8 * (numInfPlaces E * card κ) * rootDiscr E) ^ n
  let wt (x : L) : ℝ := ‖V.archCoords x.val‖⁻¹ ^ (2 * n) * C
  have h_rootDiscr_nonneg : 0 ≤ rootDiscr E := Real.rpow_nonneg (by positivity) _
  have h_wt (x : L) : 0 ≤ wt x := by positivity
  -- Nonzero lattice vectors have length at least `1`, so they are `1`-separated and the packing
  -- bound `∑ ‖x‖⁻¹ ^ (2 n) ≤ 5 ^ (2 n)` holds, as `2 n` exceeds the real dimension
  -- `2 * numInfPlaces E * card κ` by at least `2`.
  have h_long (x : L) : 1 ≤ ‖V.archCoords x.val‖ :=
    one_le_norm_archCoords u x.property.left x.property.right
  have h_sep (x y : L) (hxy : x ≠ y) : 1 ≤ ‖V.archCoords x.val - V.archCoords y.val‖ := by
    simpa using h_long ⟨x - y,
      sub_mem x.property.left y.property.left, sub_ne_zero.2 (Subtype.coe_injective.ne hxy)⟩
  obtain ⟨h_summable, h_packing⟩ := tsum_inv_pow_le_of_separated one_pos h_sep h_long
    (n := 2 * n) (by simp [n, finrank_real_of_complex, mul_add, NeZero.one_le])
  -- Multiply by `C`, using `200 = 5 ^ 2 * 8`.
  have h_sum : ∑' x, ENNReal.ofReal (wt x) ≤
      .ofReal ((200 * (numInfPlaces E * card κ) * rootDiscr E) ^ n) := by
    rw [← ofReal_tsum_of_nonneg h_wt (h_summable.mul_right C), tsum_mul_right]
    grw [h_packing, pow_mul, ← mul_pow]
    exact le_of_eq (by ring_nf)
  have h_term (T : {T : Submodule E (κ → E) // finrank E T + s = card κ}) :
      ∃ X : Fin s → L, (of fun i ↦ (X i).val)ᵀᴴ.mulVecLin.ker = T.val ∧
        (sublatticeDiscriminant u.val.val_inv T.val ^ (card κ + 1))⁻¹ ≤ ∏ i, wt (X i) := by
    obtain ⟨X, h_ker, hX, h_le⟩ := exists_inv_sublatticeDiscriminant_pow_le_prod u T.property
    exact ⟨fun i ↦ ⟨X i, hX i⟩, h_ker, h_le⟩
  choose tuple h_ker h_le using h_term
  -- A subspace is recovered from its tuple as the orthogonal.
  have h_inj : Function.Injective tuple := fun T T' h_eq ↦
    Subtype.ext (by rw [← h_ker T, ← h_ker T', h_eq])
  calc
    _ ≤ ∑' T, ∏ i, ENNReal.ofReal (wt (tuple T i)) := by
      gcongr with T
      grw [← ofReal_prod_of_nonneg fun i _ ↦ h_wt _, h_le]
    _ ≤ ∑' X : Fin s → L, ∏ i, ENNReal.ofReal (wt (X i)) :=
      tsum_comp_le_tsum_of_injective h_inj fun X : Fin s → L ↦ ∏ i, ENNReal.ofReal (wt (X i))
    _ ≤ ∏ _ : Fin s, ∑' x, ENNReal.ofReal (wt x) :=
      tsum_prod_le_prod_tsum fun x : L ↦ ENNReal.ofReal (wt x)
    _ ≤ _ := by grw [h_sum, Fin.prod_const, ← ofReal_pow (by positivity), ← pow_mul]

end SiegelLemma

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Discriminants
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Discriminants of lattices and sums over sublattices

Lattices of rational subspaces of a space with the standard hermitian form, written over `Ô`;
their discriminants; and a bound for the sum of a negative power of the index over all sublattices
of finite index.

The bound for the sum over sublattices is a consequence of Hey's formula for the zeta function of a
lattice. Here it is proved directly, by induction on the rank, over any
commutative ring whose ideals of finite index are principal.

The formula that compares the discriminant of `L ∩ W` with that of the dual lattice in `W^⊥` is
`New.Filling.jacobi_perp_discriminant`, stated for Gram determinants.
-/

noncomputable section

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.ENNReal

section SubmoduleZeta

variable {R N N' : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

/-- The index of the preimage of `M` under `f` is the index of `M ⊓ range f` in the range of `f`. -/
lemma cardQuot_comap (f : N →ₗ[R] N') (M : Submodule R N') :
    (M.comap f).cardQuot = M.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup :=
  M.toAddSubgroup.index_comap f.toAddMonoidHom

/-- Pulling back along a surjective linear map keeps the index. -/
lemma cardQuot_comap_of_surjective {f : N →ₗ[R] N'} (hf : Function.Surjective f)
    (M : Submodule R N') : (M.comap f).cardQuot = M.cardQuot :=
  M.toAddSubgroup.index_comap_of_surjective (f := f.toAddMonoidHom) hf

lemma submoduleZeta_anti {s t : ℕ} (hst : s ≤ t) : submoduleZeta R N t ≤ submoduleZeta R N s := by
  refine ENNReal.tsum_le_tsum fun M ↦ pow_le_pow_of_le_one zero_le ?_ hst
  exact ENNReal.inv_le_one.2 (Nat.one_le_cast.2 (Nat.pos_of_ne_zero M.2))

/-- The sum of `[range f : M] ^ (-s)` over the submodules `M` of finite index in the range of a
linear map `f` is at most the same sum over the submodules of finite index in its domain. -/
lemma tsum_relIndex_range_le_submoduleZeta (f : N →ₗ[R] N') (s : ℕ) :
    ∑' M : {M : Submodule R N' // M ≤ LinearMap.range f ∧
        M.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup ≠ 0},
      (M.1.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup : ℝ≥0∞)⁻¹ ^ s ≤
      submoduleZeta R N s := by
  let pull (M : {M : Submodule R N' // M ≤ LinearMap.range f ∧
      M.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup ≠ 0}) :
      {M : Submodule R N // M.cardQuot ≠ 0} :=
    ⟨M.1.comap f, (cardQuot_comap f M.1).trans_ne M.2.2⟩
  have h_inj : Function.Injective pull := by
    rintro ⟨M₁, h₁_le, _⟩ ⟨M₂, h₂_le, _⟩ h_eq
    have h_comap : M₁.comap f = M₂.comap f := congrArg Subtype.val h_eq
    simpa [Submodule.map_comap_eq_self, h₁_le, h₂_le] using congrArg (Submodule.map f) h_comap
  calc _ = ∑' M, ((pull M).1.cardQuot : ℝ≥0∞)⁻¹ ^ s :=
        tsum_congr fun M ↦ by simp only [pull, cardQuot_comap]
    _ ≤ submoduleZeta R N s := tsum_comp_le_tsum_of_injective h_inj fun M ↦
      (M.1.cardQuot : ℝ≥0∞)⁻¹ ^ s

/-- If `N` maps onto `N'`, then the sum of `[N' : M] ^ (-s)` over the submodules `M` of finite
index in `N'` is at most the same sum for `N`. -/
lemma submoduleZeta_le_of_surjective {f : N →ₗ[R] N'} (hf : Function.Surjective f) (s : ℕ) :
    submoduleZeta R N' s ≤ submoduleZeta R N s := by
  let pull (M : {M : Submodule R N' // M.cardQuot ≠ 0}) : {M : Submodule R N // M.cardQuot ≠ 0} :=
    ⟨M.1.comap f, (cardQuot_comap_of_surjective hf M.1).trans_ne M.2⟩
  have h_inj : Function.Injective pull := fun M₁ M₂ h_eq ↦
    Subtype.ext (Submodule.comap_injective_of_surjective hf (congrArg Subtype.val h_eq))
  calc _ = ∑' M, ((pull M).1.cardQuot : ℝ≥0∞)⁻¹ ^ s :=
        tsum_congr fun M ↦ by simp only [pull, cardQuot_comap_of_surjective hf]
    _ ≤ submoduleZeta R N s :=
      tsum_comp_le_tsum_of_injective h_inj fun M ↦ (M.1.cardQuot : ℝ≥0∞)⁻¹ ^ s

/-- The index of a submodule of a product is the index of its projection to the first factor times
the index of its intersection with the second factor. -/
lemma cardQuot_eq_cardQuot_map_fst_mul_comap_inr (M : Submodule R (N × N')) :
    M.cardQuot = (M.map (.fst R N N')).cardQuot * (M.comap (.inr R N N')).cardQuot := by
  let K : Submodule R (N × N') := LinearMap.range (.inr R N N')
  have h_sup : (M.map (.fst R N N')).comap (.fst R N N') = M ⊔ K := by
    rw [Submodule.comap_map_eq, LinearMap.ker_fst]
  have h_fst : (M ⊔ K).cardQuot = (M.map (.fst R N N')).cardQuot := by
    rw [← h_sup, cardQuot_comap_of_surjective LinearMap.fst_surjective]
  have h_snd : M.toAddSubgroup.relIndex (M ⊔ K).toAddSubgroup =
      (M.comap (.inr R N N')).cardQuot := by
    rw [cardQuot_comap, Submodule.sup_toAddSubgroup, sup_comm, AddSubgroup.relIndex_sup_right]
  rw [← h_fst, ← h_snd, mul_comm]
  exact (AddSubgroup.relIndex_mul_index (Submodule.toAddSubgroup_mono le_sup_left)).symm

/-- Let `M` be a submodule of `R × N` whose first coordinates are the multiples of `g`, and let
`(g, n) ∈ M`. Then `M` is spanned by `(g, n)` and its intersection with `N`. -/
lemma eq_span_sup_of_map_fst_eq_span {M : Submodule R (R × N)} {g : R} {n : N} (hn : (g, n) ∈ M)
    (hg : M.map (.fst R R N) = R ∙ g) :
    M = R ∙ (g, n) ⊔ (M.comap (.inr R R N)).map (.inr R R N) := by
  refine le_antisymm ?_
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hn) (Submodule.map_comap_le _ _))
  rintro ⟨a, x⟩ hax
  obtain ⟨c, rfl⟩ : ∃ c : R, c • g = a :=
    Submodule.mem_span_singleton.1 (hg.le (Submodule.mem_map_of_mem hax))
  have h_rest : ((0 : R), x - c • n) ∈ M := by simpa using M.sub_mem hax (M.smul_mem c hn)
  refine Submodule.mem_sup.2 ⟨c • (g, n), Submodule.mem_span_singleton.2 ⟨c, rfl⟩,
    (0, x - c • n), Submodule.mem_map_of_mem (f := .inr R R N) h_rest, ?_⟩
  simp

/-- For a submodule `M` of finite index in `N`, the sum of `[N : M] ^ (-(s + 1))` over the classes
modulo `M` is `[N : M] ^ (-s)`. -/
lemma tsum_quotient_cardQuot_inv_pow {M : Submodule R N} (hM : M.cardQuot ≠ 0) (s : ℕ) :
    ∑' _ : N ⧸ M, (M.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1) = (M.cardQuot : ℝ≥0∞)⁻¹ ^ s := by
  have : Finite (N ⧸ M) := Nat.finite_of_card_ne_zero hM
  have h_card : (ENat.card (N ⧸ M) : ℝ≥0∞) = M.cardQuot := by
    rw [ENat.card_eq_coe_natCard, Submodule.cardQuot_apply, ENat.toENNReal_coe]
  rw [ENNReal.tsum_const, h_card, pow_succ', ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hM) (natCast_ne_top _), one_mul]

/-- Write `ζ_X(s) = submoduleZeta R X s` for the sum of `[X : M] ^ (-s)` over the submodules `M` of
finite index in an `R`-module `X`. If the ideals of finite index of `R` are principal, then
`ζ_{R × N}(s + 1) ≤ ζ_R(s + 1) * ζ_N(s)`. -/
lemma submoduleZeta_prod_le (h_principal : ∀ I : Ideal R, I.cardQuot ≠ 0 → I.IsPrincipal) (s : ℕ) :
    submoduleZeta R (R × N) (s + 1) ≤ submoduleZeta R R (s + 1) * submoduleZeta R N s := by
  -- A submodule `M` is determined by the ideal `I = (g)` of its first coordinates, by its
  -- intersection `M'` with `N`, and by the class modulo `M'` of some `n` with `(g, n) ∈ M`.
  -- There are `[N : M']` classes, and `[R × N : M] = [R : I] [N : M']`.
  have h_generator (I : {I : Submodule R R // I.cardQuot ≠ 0}) : ∃ g : R, I.1 = R ∙ g :=
    (h_principal I.1 I.2).principal
  choose gen h_gen using h_generator
  let Data : Type _ := Σ (_ : {I : Submodule R R // I.cardQuot ≠ 0})
    (M' : {M' : Submodule R N // M'.cardQuot ≠ 0}), N ⧸ M'.1
  let build : Data → Submodule R (R × N) := fun ⟨I, M', c⟩ ↦
    R ∙ (gen I, c.out) ⊔ M'.1.map (.inr R R N)
  let weight : Data → ℝ≥0∞ := fun ⟨I, M', _⟩ ↦
    (I.1.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1) * (M'.1.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1)
  have h_data (M : {M : Submodule R (R × N) // M.cardQuot ≠ 0}) :
      ∃ d : Data, build d = M.1 ∧ weight d = (M.1.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1) := by
    have h_index : M.1.cardQuot =
        (M.1.map (.fst R R N)).cardQuot * (M.1.comap (.inr R R N)).cardQuot :=
      cardQuot_eq_cardQuot_map_fst_mul_comap_inr M.1
    obtain ⟨hI, hM'⟩ := mul_ne_zero_iff.1 (h_index.symm.trans_ne M.2)
    let I : {I : Submodule R R // I.cardQuot ≠ 0} := ⟨M.1.map (.fst R R N), hI⟩
    obtain ⟨⟨g, n⟩, hn, hg⟩ : gen I ∈ M.1.map (.fst R R N) :=
      (h_gen I).ge (Submodule.mem_span_singleton_self _)
    let M' : {M' : Submodule R N // M'.cardQuot ≠ 0} := ⟨M.1.comap (.inr R R N), hM'⟩
    let c : N ⧸ M'.1 := Submodule.Quotient.mk n
    have h_congr : c.out - n ∈ M'.1 := (Submodule.Quotient.eq _).1 c.out_eq
    have h_mem : (gen I, c.out) ∈ M.1 := by simpa [← hg] using M.1.add_mem hn h_congr
    have h_span : M.1 = build ⟨I, M', c⟩ := eq_span_sup_of_map_fst_eq_span h_mem (h_gen I)
    refine ⟨⟨I, M', c⟩, h_span.symm, ?_⟩
    rw [h_index, Nat.cast_mul, ENNReal.mul_inv (.inr (natCast_ne_top _)) (.inl (natCast_ne_top _)),
      mul_pow]
  choose data h_build h_weight using h_data
  have h_inj : Function.Injective data := fun M₁ M₂ h_eq ↦
    Subtype.ext (by rw [← h_build, h_eq, h_build])
  -- Summing over the classes modulo `M'` lowers the exponent of `[N : M']` by one.
  have h_classes (M' : {M' : Submodule R N // M'.cardQuot ≠ 0}) :
      ∑' _ : N ⧸ M'.1, (M'.1.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1) = (M'.1.cardQuot : ℝ≥0∞)⁻¹ ^ s :=
    tsum_quotient_cardQuot_inv_pow M'.2 s
  calc submoduleZeta R (R × N) (s + 1)
    _ = ∑' M, weight (data M) := tsum_congr fun M ↦ (h_weight M).symm
    _ ≤ ∑' d, weight d := tsum_comp_le_tsum_of_injective h_inj weight
    _ = submoduleZeta R R (s + 1) * submoduleZeta R N s := by
      simp only [Data, weight, ENNReal.tsum_sigma', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        submoduleZeta, h_classes]

/-- If the ideals of finite index of `R` are principal, then the sum of `[R ^ r : M] ^ (-(r + μ))`
over the submodules `M` of finite index is at most the `r`th power of the sum of `[R : I] ^ (-μ)`
over the ideals `I` of finite index. -/
lemma submoduleZeta_pi_le (h_principal : ∀ I : Ideal R, I.cardQuot ≠ 0 → I.IsPrincipal)
    (r μ : ℕ) : submoduleZeta R (Fin r → R) (r + μ) ≤ submoduleZeta R R μ ^ r := by
  induction r with
  | zero =>
    let top : {M : Submodule R (Fin 0 → R) // M.cardQuot ≠ 0} := ⟨⊤, by simp⟩
    rw [submoduleZeta,
      tsum_eq_single top fun M hM ↦ absurd (Subtype.ext (Subsingleton.elim M.1 top.1)) hM]
    simp [top]
  | succ r ih =>
    calc submoduleZeta R (Fin (r + 1) → R) (r + 1 + μ)
      _ ≤ submoduleZeta R (R × (Fin r → R)) (r + μ + 1) := by
        rw [add_right_comm]
        exact submoduleZeta_le_of_surjective (Fin.consLinearEquiv R fun _ ↦ R).surjective _
      _ ≤ submoduleZeta R R (r + μ + 1) * submoduleZeta R (Fin r → R) (r + μ) :=
        submoduleZeta_prod_le h_principal _
      _ ≤ submoduleZeta R R μ * submoduleZeta R R μ ^ r :=
        mul_le_mul' (submoduleZeta_anti (by omega)) ih
      _ = submoduleZeta R R μ ^ (r + 1) := (pow_succ' _ r).symm

end SubmoduleZeta

section Columns

variable {A l m n : Type} [CommRing A] {R : Subring A} [Fintype m] [Fintype n]

/-- The lattice of the columns of `B * C` is the image under `B` of that of the columns of `C`. -/
lemma colLattice_mul (B : Matrix l m A) (C : Matrix m n A) :
    colLattice R (B * C) = (colLattice R C).map (B.mulVecLin.restrictScalars R) := by
  rw [colLattice, colLattice, ← Submodule.map_comp, mulVecLin_mul, LinearMap.restrictScalars_comp]

/-- If the lattice of the columns of `C` lies in that of the columns of `B`, then `C = B U` for
some matrix `U` with entries in `R`. -/
lemma exists_isIntMatrix_mul_eq {B : Matrix l m A} {C : Matrix l n A}
    (h_le : colLattice R C ≤ colLattice R B) :
    ∃ U : Matrix m n A, IsIntMatrix R U ∧ B * U = C := by
  classical
  have h_col (j : n) : ∃ v ∈ intVectors R m, B *ᵥ v = C.col j := h_le (col_mem_colLattice j)
  choose v hv_int hv using h_col
  exact ⟨(of v)ᵀ, fun i j ↦ hv_int j i, ext_col hv⟩

/-- If `U` has entries in `R`, then the lattice of the columns of `B * U` lies in that of the
columns of `B`. -/
lemma colLattice_mul_le (B : Matrix l m A) {U : Matrix m n A} (hU : IsIntMatrix R U) :
    colLattice R (B * U) ≤ colLattice R B := by
  classical
  rw [colLattice_mul]
  exact Submodule.map_mono (colLattice_le fun j i ↦ hU i j)

omit [Fintype m] in
/-- Let `R` be a subring of a commutative ring `A`. The `R`-span `colLattice R B` of the columns of
an `m × n` matrix `B` over `A` is the range of an `R`-linear map from `R ^ n` to `A ^ m`. -/
lemma exists_range_eq_colLattice (B : Matrix m n A) :
    ∃ f : (n → R) →ₗ[R] (m → A), LinearMap.range f = colLattice R B := by
  let coeVec : (n → R) →ₗ[R] (n → A) := (Algebra.linearMap R A).compLeft n
  have h_range : LinearMap.range coeVec = intVectors R n := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨fun i ↦ ⟨v i, hv i⟩, rfl⟩⟩
    rintro ⟨w, rfl⟩ i
    exact (w i).2
  refine ⟨B.mulVecLin.restrictScalars R ∘ₗ coeVec, ?_⟩
  rw [LinearMap.range_comp, h_range, colLattice]

/-- If `R` is a valuation pair, that is, any `a`, `b` in `A` are `R`-multiples of `(1 - e) a + e b`
for some idempotent `e` of `R`, then every finitely generated ideal of `R` is principal. -/
lemma _root_.GRHReadable.New.IsValuationPair.isBezout (hR : IsValuationPair R) : IsBezout R := by
  refine IsBezout.iff_span_pair_isPrincipal.2 fun a b ↦ ?_
  -- `a` and `b` are multiples of `a - e * (a - b)`, which lies in the ideal they generate
  obtain ⟨e, -, h_le⟩ : ∃ e : R, e.val * e = e ∧
      R ∙ a.1 ⊔ R ∙ b.1 ≤ R ∙ (a.1 - e * (a.1 - b.1)) :=
    hR a b
  have h_mem (c : R) (hc : c.1 ∈ R ∙ (a - e * (a - b) : A)) : c ∈ R ∙ (a - e * (a - b)) := by
    simpa [Submodule.mem_span_singleton, Subtype.ext_iff, Subring.smul_def] using hc
  have ha' : a ∈ R ∙ (a - e * (a - b)) :=
    h_mem a (h_le (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
  have hb' : b ∈ R ∙ (a - e * (a - b)) :=
    h_mem b (h_le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have ha : a ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  have h_gen : a - e * (a - b) ∈ Ideal.span {a, b} :=
    sub_mem ha (Ideal.mul_mem_left _ e (sub_mem ha hb))
  exact ⟨a - e * (a - b), le_antisymm (Ideal.span_le.2 (Set.pair_subset ha' hb'))
    ((Submodule.span_singleton_le_iff_mem _ _).2 h_gen)⟩

end Columns

variable {E κ P : Type} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] [Fintype κ]
  [Fintype P] {r : ℕ}

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- If `x` has a left inverse over `E` and `a` is an invertible matrix over the finite adeles
`𝔸f E`, then `finAdeleMatrix x * a` (with `x` read over `𝔸f E`) has a left inverse over `𝔸f E`. -/
lemma hasLeftInv_finAdeleMatrix_mul {x : Matrix κ (Fin r) E} (hx : HasLeftInv x)
    (a : GL (Fin r) (𝔸f E)) : HasLeftInv (finAdeleMatrix x * a.1) := by
  obtain ⟨l, hl⟩ := hx
  have h_map : finAdeleMatrix l * finAdeleMatrix x = 1 := by
    rw [← Matrix.map_mul (f := algebraMap E (𝔸f E)), hl, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨a⁻¹.1 * finAdeleMatrix l, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (finAdeleMatrix l), h_map, Matrix.one_mul, a.inv_mul]

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. Let `B`, `C` be matrices over `𝔸f E` whose columns have the same `Ô E`-span, and
let `B` have a left inverse. Then the Gram determinants `det (Bᴴ * B)` and `det (Cᴴ * C)`, with `ᴴ`
the conjugate transpose, have the same generalised index: `genIndex a` is the inverse of the factor
by which a unit `a` scales Haar measure, and `0` for a non-unit. -/
lemma genIndex_det_gram_eq_of_colLattice_eq {B C : Matrix κ (Fin r) (𝔸f E)} (hB : HasLeftInv B)
    (h_eq : colLattice (Ô E) B = colLattice (Ô E) C) :
    genIndex (Bᴴ * B).det = genIndex (Cᴴ * C).det := by
  -- The bases differ by an integral matrix with integral inverse.
  obtain ⟨l, hl⟩ : ∃ l : Matrix (Fin r) κ (𝔸f E), l * B = 1 := hB
  obtain ⟨U, hU_int, rfl⟩ : ∃ U : Matrix (Fin r) (Fin r) (𝔸f E),
      IsIntMatrix (Ô E) U ∧ B * U = C :=
    exists_isIntMatrix_mul_eq h_eq.ge
  obtain ⟨V, hV_int, hV⟩ : ∃ V : Matrix (Fin r) (Fin r) (𝔸f E),
      IsIntMatrix (Ô E) V ∧ B * U * V = B :=
    exists_isIntMatrix_mul_eq h_eq.le
  have hUV : U * V = 1 :=
    calc U * V = l * B * (U * V) := by rw [hl, Matrix.one_mul]
      _ = l * (B * U * V) := by rw [Matrix.mul_assoc l, Matrix.mul_assoc B]
      _ = 1 := by rw [hV, hl]
  have h_gram : (B * U)ᴴ * (B * U) = Uᴴ * (Bᴴ * B) * U := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h_gram]
  exact genIndex_det_conj_of_isIntMatrix hU_int hV_int (mul_eq_one_comm.1 hUV) hUV

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. Let `x` be a matrix over `E` with a left inverse, `a` an invertible matrix over
`𝔸f E`, and `B = finAdeleMatrix x * a`, with `x` read over `𝔸f E`. The discriminant of the
`Ô E`-span of the columns of `B`, defined from a chosen basis of this form, can be computed from
`B`: it is `√(genIndex (Bᴴ * B).det)`. -/
lemma discriminant_colLattice {x : Matrix κ (Fin r) E} (hx : HasLeftInv x) (a : GL (Fin r) (𝔸f E)) :
    discriminant r (colLattice (Ô E) (finAdeleMatrix x * a.1)) =
      √(genIndex ((finAdeleMatrix x * a.1)ᴴ * (finAdeleMatrix x * a.1)).det) := by
  have hL : IsLatticeOfRank r (colLattice (Ô E) (finAdeleMatrix x * a.1)) := ⟨x, a, hx, rfl⟩
  rw [discriminant, dite_eq_left hL]
  -- The discriminant is defined by a chosen basis `y b`, which spans the same lattice as `x a`.
  set y : Matrix κ (Fin r) E := hL.choose
  set b : GL (Fin r) (𝔸f E) := hL.choose_spec.choose
  obtain ⟨-, h_chosen⟩ : HasLeftInv y ∧
      colLattice (Ô E) (finAdeleMatrix y * b.1) = colLattice (Ô E) (finAdeleMatrix x * a.1) :=
    hL.choose_spec.choose_spec
  rw [genIndex_det_gram_eq_of_colLattice_eq (hasLeftInv_finAdeleMatrix_mul hx a) h_chosen.symm]

open _root_.ComplexOrder in
omit [HasPrimitiveRoot5040 E] in
/-- Let `E` be a CM field, with `ᴴ` the conjugate transpose for its complex conjugation. If the
columns of `x` are independent over `E` (`x` has a left inverse), then their Gram determinant
`det (xᴴ * x)` for the standard hermitian form is not zero. -/
lemma det_gram_ne_zero {x : Matrix κ (Fin r) E} (hx : HasLeftInv x) : (xᴴ * x).det ≠ 0 := by
  -- At a complex embedding the Gram matrix of independent vectors is positive definite.
  obtain ⟨l, hl⟩ := hx
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have h_inj : (x.map φ).mulVec.Injective := HasLeftInv.injective_mulVec
    ⟨l.map φ, by rw [← Matrix.map_mul, hl, Matrix.map_one _ φ.map_zero φ.map_one]⟩
  have h_det : φ (xᴴ * x).det = ((x.map φ)ᴴ * x.map φ).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, map_conjTranspose]
  intro h_zero
  rw [h_zero, map_zero] at h_det
  exact (PosDef.conjTranspose_mul_self _ h_inj).det_pos.ne h_det

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. Let `L` be a lattice of rank `r` in `(𝔸f E) ^ κ`: the `Ô E`-span of the columns
of `x a`, where `x` has `r` independent columns over `E` and `a` is invertible over `𝔸f E`. Then
the discriminant of `L`, the square root of the generalised index `genIndex` of the Gram
determinant of such a basis, is positive. -/
lemma IsLatticeOfRank.discriminant_pos {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) : 0 < discriminant r L := by
  obtain ⟨x, a, hx, rfl⟩ := hL
  have h_gram : (finAdeleMatrix x * a.1)ᴴ * (finAdeleMatrix x * a.1) =
      a.1ᴴ * finAdeleMatrix (xᴴ * x) * a.1 := by
    simp [finAdeleMatrix_conjTranspose, Matrix.mul_assoc]
  have h_unit : IsUnit (finAdeleMatrix (xᴴ * x)).det := by
    simpa only [RingHom.map_det, RingHom.mapMatrix_apply] using
      (det_gram_ne_zero hx).isUnit.map (algebraMap E (𝔸f E))
  rw [discriminant_colLattice hx, h_gram, genIndex_det_conj]
  exact Real.sqrt_pos.2 (mul_pos (genIndex_pos h_unit.unit) (pow_pos (genIndex_pos a.det) 2))

/-- For an adelic matrix `B` and an invertible adelic matrix `A`, passing from `B` to `B * A`
multiplies the square root of the generalised index `genIndex` of the Gram determinant by the
generalised index of `det A`. -/
lemma sqrt_genIndex_det_gram_mul (B : Matrix κ (Fin r) (𝔸f E)) (A : GL (Fin r) (𝔸f E)) :
    √(genIndex ((B * A.val)ᴴ * (B * A.val)).det) =
      √(genIndex (Bᴴ * B).det) * genIndex A.val.det := by
  have h_gram : (B * A.val)ᴴ * (B * A.val) = A.valᴴ * (Bᴴ * B) * A.val := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h_gram, genIndex_det_conj, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq]
  exact (genIndex_pos A.det).le

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- The `Ô`-span `colLattice` of the columns of `B` lies in `preimageLattice (Ô E) H`, the vectors
that `H` maps to integral ones, if and only if `H * B` has all entries in `Ô`. -/
lemma colLattice_le_preimageLattice_iff {σ τ : Type} [Fintype τ] {H : Matrix σ κ (𝔸f E)}
    {B : Matrix κ τ (𝔸f E)} :
    colLattice (Ô E) B ≤ preimageLattice (Ô E) H ↔ IsIntMatrix (Ô E) (H * B) := by
  classical
  exact ⟨fun h_le i j ↦ h_le (col_mem_colLattice j) i,
    fun h_int ↦ colLattice_le fun j i ↦ h_int i j⟩

variable [DecidableEq κ]

omit [IsCMField E] [HasPrimitiveRoot5040 E] [DecidableEq κ] in
/-- The image under a rational matrix `η` of the lattice spanned by the columns of `x a` is the
lattice spanned by the columns of `(η x) a`. -/
lemma map_colLattice_finAdeleMatrix_mul (η : Matrix κ κ E) (x : Matrix κ (Fin r) E)
    (a : Matrix (Fin r) (Fin r) (𝔸f E)) :
    (colLattice (Ô E) (finAdeleMatrix x * a)).map
        ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E)) =
      colLattice (Ô E) (finAdeleMatrix (η * x) * a) := by
  have h_map : finAdeleMatrix (η * x) = finAdeleMatrix η * finAdeleMatrix x := Matrix.map_mul
  rw [h_map, Matrix.mul_assoc, colLattice_mul (finAdeleMatrix η)]

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- A matrix `η` over `E` with a left inverse maps a lattice of rank `r` in `(𝔸f E) ^ κ` (the
`Ô E`-span of the adelic basis `x a` of an `r`-dimensional subspace of `E ^ κ`) to a lattice of
rank `r`. -/
lemma IsLatticeOfRank.map_of_hasLeftInv {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) {η : Matrix κ κ E} (hη : HasLeftInv η) :
    IsLatticeOfRank r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) := by
  obtain ⟨x, a, ⟨xInv, hxInv⟩, rfl⟩ := hL
  obtain ⟨ηInv, hηInv⟩ := hη
  refine ⟨η * x, a, ⟨xInv * ηInv, ?_⟩, (map_colLattice_finAdeleMatrix_mul η x a.val).symm⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ηInv, hηInv, Matrix.one_mul, hxInv]

/-- An isometry `η` of the standard hermitian form over `E` (`ηᴴ * η = 1`) keeps the discriminant
of a lattice of rank `r`, that is, the square root of the generalised index of the Gram determinant
of a basis of the lattice. -/
lemma IsLatticeOfRank.discriminant_map_of_unitary {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) {η : Matrix κ κ E} (hη : ηᴴ * η = 1) :
    discriminant r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) =
      discriminant r L := by
  -- The basis `x a` is moved to `(η x) a`, which has the same Gram matrix.
  obtain ⟨x, a, ⟨xInv, hxInv⟩, rfl⟩ := hL
  have h_inv : xInv * ηᴴ * (η * x) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ηᴴ, hη, Matrix.one_mul, hxInv]
  have hη_adelic : (finAdeleMatrix η)ᴴ * finAdeleMatrix η = 1 := by
    simp [← finAdeleMatrix_conjTranspose, ← Matrix.map_mul, hη]
  have h_gram : (finAdeleMatrix (η * x) * a.val)ᴴ * (finAdeleMatrix (η * x) * a.val) =
      (finAdeleMatrix x * a.val)ᴴ * (finAdeleMatrix x * a.val) := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc (finAdeleMatrix η)ᴴ, hη_adelic]
  rw [map_colLattice_finAdeleMatrix_mul, discriminant_colLattice ⟨xInv * ηᴴ, h_inv⟩,
    discriminant_colLattice ⟨xInv, hxInv⟩, h_gram]

/-- An isometry `η` of the standard hermitian form over `E` (`ηᴴ * η = 1`) maps a lattice of rank
`r` to a lattice of rank `r` with the same discriminant. -/
lemma IsLatticeOfRank.map_of_unitary {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) {η : Matrix κ κ E} (hη : ηᴴ * η = 1) :
    IsLatticeOfRank r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) ∧
    discriminant r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) =
      discriminant r L :=
  ⟨hL.map_of_hasLeftInv ⟨ηᴴ, hη⟩, hL.discriminant_map_of_unitary hη⟩

section Saturated

variable {H' : Matrix κ P (𝔸f E)} {H : Matrix P κ (𝔸f E)}

/-- The saturated lattice of `V` is a lattice whose rank is the dimension of `V`. -/
lemma isLatticeOfRank_saturatedLattice (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    IsLatticeOfRank (finrank E V) (saturatedLattice h_left_inv V) := by
  obtain ⟨y, a, hy_inv, -, h_basis⟩ := exists_sublatticeBasis_eq_finAdeleMatrix_mul h_left_inv V
  exact ⟨y, a, hy_inv, by rw [saturatedLattice, h_basis]⟩

/-- The discriminant of the saturated lattice of `V` is `sublatticeDiscriminant h_left_inv V`, the
square root of the generalised index of the Gram determinant of its chosen basis. -/
lemma discriminant_saturatedLattice (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    discriminant (finrank E V) (saturatedLattice h_left_inv V) =
      sublatticeDiscriminant h_left_inv V := by
  obtain ⟨y, a, hy_inv, -, h_basis⟩ := exists_sublatticeBasis_eq_finAdeleMatrix_mul h_left_inv V
  rw [saturatedLattice, sublatticeDiscriminant, h_basis, discriminant_colLattice hy_inv]

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones. Let the matrix `H` over `𝔸f E` have the left inverse `H'`, and let `V` be a
subspace of `E ^ κ`. Suppose that, for every adelic matrix `m` with `finrank E V` columns, the Gram
matrix `mᴴ * m` has entries in `Ô E` whenever `H * m` has. Then the discriminant
`sublatticeDiscriminant h_left_inv V` is at least `1`. -/
lemma one_le_sublatticeDiscriminant (h_left_inv : H' * H = 1) (V : Submodule E (κ → E))
    (h_int : ∀ m : Matrix κ (Fin (finrank E V)) (𝔸f E),
      IsIntMatrix (Ô E) (H * m) → IsIntMatrix (Ô E) (mᴴ * m)) :
    1 ≤ sublatticeDiscriminant h_left_inv V := by
  -- The Gram determinant is integral, and it is a unit because the discriminant is positive.
  have h_pos : 0 < sublatticeDiscriminant h_left_inv V := by
    simpa [discriminant_saturatedLattice] using
      (isLatticeOfRank_saturatedLattice h_left_inv V).discriminant_pos
  set m : Matrix κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis h_left_inv V).val with hm
  rw [sublatticeDiscriminant, ← hm] at h_pos ⊢
  have h_unit : IsUnit (mᴴ * m).det := genIndex.apply_ne_zero_iff.1 (Real.sqrt_pos.1 h_pos).ne'
  have h_gram_int : IsIntMatrix (Ô E) (mᴴ * m) :=
    h_int m (isPrimitiveMatrix_mul_sublatticeBasis h_left_inv V).left
  exact Real.one_le_sqrt.2 (one_le_genIndex h_gram_int.det_mem h_unit)

/-- Let `E` be a CM field with a primitive 5040th root of unity, `𝔸f E` its finite adeles and `Ô E`
the integral ones, and let the matrix `H` over `𝔸f E` have the left inverse `H'`. Let `L` be a
lattice of rank `r` that `H` maps to integral vectors: the `Ô E`-span in `(𝔸f E) ^ κ` of the columns
of `x a`, with `r` independent columns of `x` over `E` and `a` invertible over `𝔸f E`. Then `L` is
spanned by the columns of `S * A` for some subspace `W` of `E ^ κ` of dimension `r` and some
integral `A` invertible over `𝔸f E`. Here `S = sublatticeBasis h_left_inv W` is the chosen basis of
the saturated lattice of `W`. The discriminant of a lattice is the square root of `genIndex` of the
Gram determinant of a basis, with `genIndex u` the inverse of the factor by which a unit `u` scales
Haar measure; that of `L` is `sublatticeDiscriminant h_left_inv W`, the one of `S`, times
`genIndex (det A)`. -/
lemma IsLatticeOfRank.exists_eq_colLattice_sublatticeBasis_mul {L : Submodule (Ô E) (κ → 𝔸f E)}
    {H' : Matrix κ P (𝔸f E)} {H : Matrix P κ (𝔸f E)} (h_left_inv : H' * H = 1)
    (hL : IsLatticeOfRank r L) (h_le : L ≤ preimageLattice (Ô E) H) :
    ∃ (W : Submodule E (κ → E)) (A : GL (Fin (finrank E W)) (𝔸f E)),
      finrank E W = r ∧
      IsIntMatrix (Ô E) A.val ∧
      colLattice (Ô E) ((sublatticeBasis h_left_inv W).val * A.val) = L ∧
      discriminant r L = sublatticeDiscriminant h_left_inv W * genIndex A.val.det := by
  classical
  -- Let `x a` be a basis of `L`, and `S = y b` the basis of the saturated lattice of the span `W`
  -- of `x`. Then `x = y T` with `T` invertible, and `A = b⁻¹ T a`.
  obtain ⟨x, a, hx, rfl⟩ := hL
  obtain ⟨W, hW⟩ : ∃ W : Submodule E (κ → E), colSpan x = W := ⟨colSpan x, rfl⟩
  obtain rfl : finrank E W = r := by
    rw [← hW, LinearMap.finrank_range_of_inj hx.injective_mulVec, Module.finrank_fin_fun]
  obtain ⟨y, b, -, hy_span, h_basis⟩ := exists_sublatticeBasis_eq_finAdeleMatrix_mul h_left_inv W
  set S : Matrix κ (Fin (finrank E W)) (𝔸f E) := (sublatticeBasis h_left_inv W).val with hS
  obtain ⟨T, hT : y * T = x⟩ := exists_mul_eq_of_col_mem_range fun i ↦
    hy_span.ge (hW.le ⟨Pi.single i 1, x.mulVec_single_one i⟩)
  have ⟨xInv, hxInv⟩ := hx
  have hT_unit : IsUnit T := .of_mul_eq_one_right (xInv * y) (by rw [Matrix.mul_assoc, hT, hxInv])
  let A : GL (Fin (finrank E W)) (𝔸f E) :=
    b⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) hT_unit.unit * a
  have hA : S * A.val = finAdeleMatrix x * a.val := by simp [h_basis, ← hT, A, Matrix.mul_assoc]
  -- `A` is integral: it is an integral left inverse of `H S` times the integral matrix `H (x a)`.
  have hA_int : IsIntMatrix (Ô E) A.val := by
    obtain ⟨p, hp_int, hp : p * (H * S) = 1⟩ :=
      (isPrimitiveMatrix_mul_sublatticeBasis h_left_inv W).right
    have h_int : IsIntMatrix (Ô E) (p * (H * (finAdeleMatrix x * a.val))) :=
      hp_int.mul (colLattice_le_preimageLattice_iff.1 h_le)
    rwa [← hA, ← Matrix.mul_assoc H, ← Matrix.mul_assoc p, hp, Matrix.one_mul] at h_int
  refine ⟨W, A, rfl, hA_int, by rw [← hS, hA], ?_⟩
  rw [discriminant_colLattice hx, ← hA, sqrt_genIndex_det_gram_mul, sublatticeDiscriminant, ← hS]

end Saturated

/-- Let `E` be a CM field with a primitive 5040th root of unity. Every ideal of finite index in the
ring `Ô E` of integral finite adeles is principal. -/
lemma isPrincipal_of_cardQuot_ne_zero (I : Ideal (Ô E)) (hI : I.cardQuot ≠ 0) : I.IsPrincipal := by
  -- `I` contains its index, a non-zero integer, so it is generated by an ideal of `𝓞 E`.
  have h_mem : algebraMap (𝓞 E) (Ô E) I.cardQuot ∈ I := by
    simpa [Submodule.cardQuot] using AddSubgroup.nsmul_index_mem I.toAddSubgroup 1
  have h_fg : I.FG := by
    rw [← map_under_Ô (Nat.cast_ne_zero.2 hI) h_mem]
    exact Ideal.FG.map (IsNoetherian.noetherian _) _
  exact (IsAdelic.isValuationPair.isBezout (R := Ô E)).isPrincipal_of_FG I h_fg

omit [Fintype κ] [DecidableEq κ] in
/-- For an adelic matrix `B` with `r` columns, the sum of `[L : M] ^ (-(r + μ))` over the submodules
`M` of finite index in the span `L = colLattice (Ô E) B` of its columns is at most `ζ(μ) ^ r`, where
`ζ(μ) = idealZeta (Ô E) μ` is the sum of `[Ô : I] ^ (-μ)` over the ideals `I` of finite index. -/
lemma tsum_submoduleIndex_colLattice_inv_pow_le (B : Matrix κ (Fin r) (𝔸f E)) (μ : ℕ) :
    ∑' M : {M : Submodule (Ô E) (κ → 𝔸f E) // M ≤ colLattice (Ô E) B ∧
        submoduleIndex M (colLattice (Ô E) B) ≠ 0},
      (submoduleIndex M.1 (colLattice (Ô E) B) : ℝ≥0∞)⁻¹ ^ (r + μ) ≤ idealZeta (Ô E) μ ^ r := by
  obtain ⟨f, hf⟩ := exists_range_eq_colLattice (R := Ô E) B
  rw [← hf, show idealZeta (Ô E) μ = submoduleZeta (Ô E) (Ô E) μ from rfl]
  exact (tsum_relIndex_range_le_submoduleZeta f (r + μ)).trans
    (submoduleZeta_pi_le isPrincipal_of_cardQuot_ne_zero r μ)

omit [DecidableEq κ] in
/-- For a lattice `L` of rank `r`, the sum of `[L : M] ^ (-(r + μ))` over the sublattices `M` of
finite index is at most `ζ(μ) ^ r`, where `ζ(μ) = idealZeta (Ô E) μ` is the sum of
`[Ô : I] ^ (-μ)` over the ideals `I` of finite index in `Ô`. (Hey's formula would give the sum
exactly, as a product of zeta values; only this bound is used, and it is proved without the
formula.) -/
theorem IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (μ : ℕ) :
    ∑' M : {M : Submodule (Ô E) (κ → 𝔸f E) // M ≤ L ∧ submoduleIndex M L ≠ 0},
      (submoduleIndex M.1 L : ℝ≥0∞)⁻¹ ^ (r + μ) ≤ idealZeta (Ô E) μ ^ r := by
  obtain ⟨x, a, -, rfl⟩ := hL
  exact tsum_submoduleIndex_colLattice_inv_pow_le _ μ

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Terms
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- For admissible data with size parameter `b`, the powers `b ^ e` with `e ≤ 10 ^ 5 n ^ 9 f` are at
most `τ = S.tailScale = b ^ (k f / 4)`. Here `n = ϱ + 1` is the number of frame vectors, `k` is the
rank of `X₀` and `f` is the number of infinite places. -/
lemma pow_le_tailScale [S.IsAdmissible] {e : ℕ} (he : e ≤ 10 ^ 5 * 𝔰.n ^ 9 * numInfPlaces E) :
    S.b ^ e ≤ S.tailScale := by
  -- compare the exponents
  have h_exponent : (e : ℝ) ≤ 𝔰.k * numInfPlaces E / 4 := by
    have hk : 1000 * (2 * 𝔰.ϱ + 2) ^ 9 ≤ 𝔰.k := S.pow_le_k
    rify at he hk
    grw [he, ← hk]
    grind
  simpa [tailScale] using rpow_le_rpow_of_exponent_le S.one_le_b h_exponent

/-- For admissible data, the fourth power of `tailScale` `τ = b ^ (k f / 4)` is `b ^ (k f)`, where
`k = 𝔰.k` and `f = numInfPlaces E` is the number of infinite places of `E`. -/
lemma tailScale_pow_four [S.IsAdmissible] :
    S.tailScale ^ 4 = S.b ^ (𝔰.k * numInfPlaces E) := by
  rw [tailScale, ← rpow_mul_natCast (by linarith [S.thousand_le_b]), ← rpow_natCast]
  push_cast
  ring_nf

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.ReducedPoints
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Eichler-type unipotent elements, colouring bounds and reduced points

This file gives explicit elements of the congruence subgroup `New.Filling.classUnipotent` of
`New.Shape.Form.besselU` by Eichler's formula along isotropic basis vectors `e_a`. It also proves
counting tools for the remaining terms: weighted sums are bounded by colouring, and the index of a
scaled lattice is computed.
Finally, every point at the infinite places is moved to a reduced point by exactly one coset of
unipotent elements, so that the indicator of the reduced points is a partition of unity in boxes.

## Main definitions and results

* `New.Filling.exists_mem_classUnipotent_eq_one_add_smul`: the general element, along several `e_a`
  at once.
* `New.Filling.exists_eichler_classUnipotent`: an element with one prescribed row.
* `New.Filling.tsum_le_of_encard_range_le`: a weighted sum is at most the number of colours times
  the bound for one colour; `New.Filling.tsum_le_relIndex_pow_mul`: colours are residue classes
  modulo a subgroup of finite index.
* `New.Filling.IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset`: exactly one coset of
  unipotent elements moves a point to a reduced point (`New.Filling.reducedPoints`).
* `New.Filling.IsResidueDomain.isBoxPartitionOfUnity`: the indicator of the reduced points has the
  properties `New.Filling.IsBoxPartitionOfUnity`.

Notions from other files:
* `New.Filling.classUnipotent c`: the group `𝖴_c(M)` of rational unipotent elements that lie in the
  principal congruence subgroup at the class `c`; `New.Filling.classUnipotent₀ c` is its subgroup
  fixing the frame `e_1, …, e_ϱ, z`, whose indices are given by `New.Shape.besselFrame`.
* `New.Filling.IsResidueDomain`: a measurable set `D` of representatives modulo `M 𝓞_E` of modulus
  at most `b ^ 26`; `New.Filling.reducedPoints D`: the points with all entries of their triangular
  matrix above the diagonal in `D`.
* `New.Filling.IsAdmissible`: the standing hypotheses, among them `|ϖ| ≤ b` and `1 ≤ |κ_v|` at
  every infinite place.

Here and below `M = S.M` is the level of the filling data `S`.
-/

namespace New.Filling

/-!
## Eichler-type elements of the unipotent congruence subgroups

Indices `𝔰.BesselIndex` come in three blocks: `.inl a` for `e_a`, a middle block, and
`.inr (.inr a)` for the dual vector `e*_a`. The middle block has the indices of the vector `z` and
those of the space `X₀`, given by `𝔰.indexX₀`. `S.ratGram` is the Gram matrix, `S.M` the level,
`New.Filling.finAdeleMatrix` maps a rational matrix to the finite adeles, and `S.classCoord c`
passes to coordinates in the basis `New.Filling.classBasis c` of the lattice of the class `c`.
-/

/-!
## Colouring bounds and the index of scaled lattices

Here `New.submoduleIndex M M'` is the index of `M ⊓ M'` in `M'`, and `New.genIndex c` is `[Ô : c Ô]`
for `c ∈ Ô`.
-/

section ColouringCounts

open _root_.GRHReadable.Set _root_.Set _root_.Fintype _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Pointwise _root_.ENNReal _root_.QuotientAddGroup _root_.NumberField

variable {α β ι E : Type*} [Fintype ι]

/-- Colouring by residue classes. Let `f a`, for `a ∈ A`, be a vector with entries in `K'`, and let
`K ⊓ K'` have finite index in `K'`. If every nonempty subset of `A` on which `f` is constant modulo
`K` has total weight at most `x`, then `A` has total weight at most `[K' : K ⊓ K'] ^ card ι * x`. -/
lemma tsum_le_relIndex_pow_mul {A : Set α} [AddCommGroup β] (f : α → ι → β) {K K' : AddSubgroup β}
    (h_index : relIndex K K' ≠ 0) (hf : ∀ a ∈ A, ∀ i : ι, f a i ∈ K') (w : α → ℝ≥0∞) (x : ℝ≥0∞)
    (h_class : ∀ B : Set α, B ⊆ A → ∀ b₀ : α, b₀ ∈ B →
      (∀ a ∈ B, ∀ b ∈ B, ∀ i : ι, f a i - f b i ∈ K) → ∑' a : B, w a ≤ x) :
    ∑' a : A, w a ≤ ENNReal.ofReal (K.relIndex K' ^ card ι) * x := by
  -- Colour `a` by the classes of the `f a i` in `K' / (K ⊓ K')`.
  have : Fintype (K' ⧸ K.addSubgroupOf K') := fintypeOfIndexNeZero h_index
  let colour (a : A) (i : ι) : K' ⧸ K.addSubgroupOf K' := mk' _ ⟨f a i, hf a a.2 i⟩
  refine tsum_le_of_encard_range_le colour ?_ (fun a b hab i ↦ ?_) h_class
  · grw [encard_le_card]
    simp [relIndex, index]
  · simpa [colour, eq_iff_sub_mem, mem_addSubgroupOf] using congrFun hab i

variable [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] {c : (𝔸f E)ˣ}

/-- The index of `c Ô^ι` in the lattice `intVectors (Ô E) ι = Ô^ι` of integral vectors of finite
adeles is `[Ô : c Ô] ^ card ι` (`genIndex c = [Ô : c Ô]`), for a unit `c` of the finite adeles that
lies in `Ô`. -/
lemma submoduleIndex_smul_intVectors (hc : ↑c ∈ Ô E) :
    submoduleIndex (c • intVectors (Ô E) ι) (intVectors (Ô E) ι) = genIndex c.val ^ card ι := by
  classical
  -- `c Ô^ι` is the lattice spanned by the columns of the scalar matrix `c • 1`, whose determinant
  -- is `c ^ card ι`.
  simpa [colLattice, c.smul_def] using!
    submoduleIndex_colLattice_intVectors (n := ι) (M := c • 1) (.smul hc .one)

/-- For a unit `c` of the finite adeles that lies in `Ô`, the index of `c Ô^ι` in `Ô^ι` is not
zero. -/
lemma submoduleIndex_smul_ne_zero (hc : (c : 𝔸f E) ∈ Ô E) :
    submoduleIndex (c • intVectors (Ô E) ι) (intVectors (Ô E) ι) ≠ 0 :=
  mod_cast (submoduleIndex_smul_intVectors hc).trans_ne (pow_pos (genIndex_pos c) _).ne'

end ColouringCounts

end New.Filling

/-!
## Reduced points

The elements of `S.classUnipotent c` that move a given point to a reduced one
(`New.Filling.reducedPoints`) form exactly one coset of `S.classUnipotent₀ c`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.FrameParts
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The part in `X₀` of a frame, moves, and lifts of a lattice

The lemmas that are used to count, round by round, the frames over a lattice `L ⊆ Λ ∩ X₀`, where `Λ`
is the lattice of a class. A move is a unipotent element of the congruence level `M` that fixes the
standard frame. For a term, `Ξ₀` consists of the first `ϱ` rows of the matrix of products, and `δ`
is the leading minor of that matrix whose order is the cell rank of the term.

Notions from other files:
* The frame is `e₁, …, e_ϱ, z`, `A` is the isotropic space spanned by the `e_i`, and `X₀` is the
  space with the indices `𝔰.κ`; `frameMiddle` takes the coordinates in `X₀ ⊕ Ez` of a frame.
* `frameProducts γ` is the matrix of products of the frame with its image under `γ`.
* `translateByClassReps c c' γ` is `h_c⁻¹ γ h_c'`, and `γ ∈ termsOver c s c'` says that it
  stabilises the standard lattice and has the reduction `s`.
* `classCoordX₀ c` gives the coordinates of vectors of `X₀` in the lattice `Λ` of the class `c`;
  `classLatticeX₀ c` is `Λ ∩ X₀`.
* `termLattice c c' γ` consists of the vectors `v` of `Λ ∩ X₀` such that some vector of
  `v + M (Λ ∩ A)` is orthogonal to the frame of `γ`.

## Main definitions and results

* `New.Filling.exists_framePartX₀_mul_eq_sub_smul`: every row `η` of vectors of `Λ ∩ X₀` gives a
  move, which subtracts `M η Ξ₀` from the part in `X₀` of a frame.
* `New.Filling.exists_isLift`, `New.Filling.exists_conjTranspose_mul_eq_of_row_mem`: if `L` lies in
  the lattice of a term, it lifts linearly to vectors orthogonal to the frame; two lifts in one
  coset of the products with vectors of `L` differ by the products with a rational row `η`.
* `New.Filling.complementLattice`: the lattice `P = Λ ∩ X₀ ∩ L^⊥`, which has the corank of `L` as
  its rank.
* `New.Filling.HasCellRank.exists_framePartX₀_sub_eq`: parts in `X₀` that are congruent modulo
  `M δ` differ by `M η Ξ₀`.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fintype _root_.ENNReal _root_.Pointwise

variable {E : Type} [Field E] [CMType E]

/-! ## Matrices and lattices over the finite adeles -/

/-- Multiplication by an adelic matrix with a left inverse is injective. -/
lemma injective_restrictScalars_mulVecLin {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    {m : Matrix κ τ (𝔸f E)} {l : Matrix τ κ (𝔸f E)} (hl : l * m = 1) :
    Function.Injective (m.mulVecLin.restrictScalars (Ô E)) :=
  Function.LeftInverse.injective (g := l.mulVec) fun v ↦ by simp [hl]

variable [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Let `m` have a left inverse, and let `A` be invertible over the finite adeles, with integral
entries. Then the lattice spanned by the columns of `m A` has index `[det A]`, the generalised
index, in the lattice spanned by the columns of `m`. -/
lemma submoduleIndex_colLattice_mul {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    {m : Matrix κ τ (𝔸f E)} (hm : HasLeftInv m) {A : GL τ (𝔸f E)} (hA : IsIntMatrix (Ô E) A.val) :
    submoduleIndex (colLattice (Ô E) (m * A.val)) (colLattice (Ô E) m) = genIndex A.val.det := by
  obtain ⟨l, hl⟩ := hm
  have h_inj : Function.Injective (m.mulVecLin.restrictScalars (Ô E)).toAddMonoidHom :=
    injective_restrictScalars_mulVecLin hl
  have h_unfold : colLattice (Ô E) m =
      (intVectors (Ô E) τ).map (m.mulVecLin.restrictScalars (Ô E)) := rfl
  rw [← submoduleIndex_colLattice_intVectors hA, colLattice_mul, h_unfold, submoduleIndex,
    Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup]
  exact congrArg Nat.cast (AddSubgroup.relIndex_map_map_of_injective _ _ h_inj)

/-! ## The part in `X₀` of a frame, and moves -/

/-! ## Lifts of a lattice -/

/-! ## The lattice orthogonal to `L` -/

/-! ## Congruent parts in `X₀` -/

/-! ## The moduli of the second and the third round -/

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.FramesOverLattice
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Counting frames over a lattice of small discriminant

Modulo moves, few frames of near terms have a lattice `L_γ^M` that contains a given lattice `L` of
small discriminant (`New.Filling.IsFrameSet.encard_le`, and for the terms of one label
`New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le`). After the cell rank and the matrix
of products are fixed, the frames are sorted in three rounds: by the lift of `L`, by the part in
`X₀`, and by the part in the isotropic space.

Notions from other files:

* `New.frameImage γ`: the frame `γ f` of `γ`, the image of the standard frame
  `f = (e₁, …, e_ϱ, z)` of `n = ϱ + 1` vectors; `S.frameProducts γ` is the matrix of products of
  `f` with `γ f`.
* `S.classUnipotent₀ c`: the group of moves for the class `c`.
* `S.HasCellRank j γ`: the element `γ` has cell rank `j ≤ ϱ + 1`: from the index `j` on, the flags
  of `f` and `γ f` share vectors whose two leading coefficients have the same norm, and the leading
  minor of order `j` of the matrix of products is nonzero; a further condition singles out
  `j = ϱ + 1`.
* `S.sharedVectors j γ`: the matrix whose columns `k ≥ j` are the coordinates in the isotropic
  space of the columns of `γ f · adj Y`, the others being `0`. Here `Y` consists of the first `j`
  rows of the matrix of products completed by rows of `1`; for `γ` of cell rank `j` these columns
  lie in the spans of both frames.
* `S.termLattice c c' γ`: the lattice `L_γ^M` of the `v ∈ Λ ∩ X₀` such that some vector of
  `v + M (Λ ∩ X)` is orthogonal to `γ f`, where `Λ` is the lattice of `c` and `X` is the isotropic
  space spanned by `e₁, …, e_ϱ`.
* `New.genIndex d`: the generalised index of an idele `d`, the inverse of the factor by which `d`
  scales Haar measure.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fintype _root_.ENNReal _root_.Pointwise

/-- Let `E` be a CM field with a primitive 5040-th root of unity. Let `K` and `K'` be modules of
vectors of finite adeles over the ring `Ô E` of integral finite adeles, with `K ∩ K'` of finite
index in `K'`. Attach to each element of `A` a family `f a`, indexed by `ι`, of vectors of `K'`. If
every nonempty subset of `A` whose families are congruent modulo `K` has at most `x` elements, then
`A` has at most `[K' : K ∩ K'] ^ card ι * x` elements. -/
lemma encard_le_of_colouring {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    {α ι σ : Type} [Fintype ι] {A : Set α} (f : α → ι → σ → 𝔸f E)
    {K K' : Submodule (Ô E) (σ → 𝔸f E)} (h_index : submoduleIndex K K' ≠ 0)
    (hf : ∀ a ∈ A, ∀ i : ι, f a i ∈ K') {x : ℝ≥0∞}
    (h_class : ∀ B : Set α, B ⊆ A → ∀ a₀ ∈ B,
      (∀ a ∈ B, ∀ b ∈ B, ∀ i : ι, f a i - f b i ∈ K) → B.encard ≤ x) :
    A.encard ≤ ENNReal.ofReal (submoduleIndex K K' ^ card ι) * x := by
  rw [← ENNReal.tsum_set_one]
  refine tsum_le_relIndex_pow_mul f h_index hf (fun _ ↦ 1) x fun B hB a ha h_pairs ↦ ?_
  rw [ENNReal.tsum_set_one]
  exact h_class B hB a ha h_pairs

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Climbing
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The classes `S.Classes` are the double cosets, in the finite adelic points of `U(X₀)`, of the
rational points `stdRatPoints` and the level subgroup `S.sourceLevel` of the filling data. At this
level the stabilisers are trivial, so the class sum of `f` (the sum over the double cosets weighted
by the inverse orders of the stabilisers) is the plain sum over the classes. -/
lemma classSum_sourceLevel_eq_sum (f : Gf E 𝔰.κ → ℝ) :
    classSum stdRatPoints S.sourceLevel f = (∑ c : S.Classes, f c.out : ℝ) := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_congr fun c ↦ by simp [classAut_eq_bot]

end New.Filling

/-! ## Terms that do not agree contribute `0` -/

/-!
## Common vectors of two flags

Two matrices `P`, `P'` with columns indexed by `Fin (n + 1)` give two flags, spanned by the first
columns. A common vector is a relation `P *ᵥ x = P' *ᵥ y`. Indices start at `0`.
-/

/-!
## Moving common vectors up the flags over `E`

Here `f = frameImage 1` is the frame `(e₁, …, e_ϱ, z)` and `γ f = frameImage γ` its image under the
rational element `γ`. The predicate `PairOccursAt γ` is `PairOccursInColumnsAt` for these two
matrices.
-/

/-!
## Common vectors of two frames modulo a place above `M`

For an element of the stabilizer of the lattice whose reduction agrees (`New.Filling.Agrees`), the
coefficients at one index of a common vector of the two flags modulo a place `w` above `M` are also
the coefficients at the next index of some common vector, and so up to the last index. Here `M` is
the product of the two level primes, and a place above `M` is a pair of a chosen place and a Boolean
that is true for its conjugate.
-/

/-! ## The cell rank of a term whose characters agree -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.LatticesOfCorank
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums over lattices of given corank and small discriminant

This file bounds the sum of `(disc L) ^ (-k)` over all classes and all lattices `L ⊂ Λ ∩ X₀` of
given corank and small discriminant (`sum_discriminant_inv_le`).

Notions from other files:
* `X₀ = E ^ κ` is the hermitian space with the standard form, `k` is the cardinality of `κ`, and
  `k₀ = 𝔰.k₀` is a distinguished element of `κ`. `Gf E κ` is the finite adelic unitary group of
  `X₀`, and `stdLevel E κ` is the stabiliser of the standard lattice `Ô ^ κ` in it.
* `S.piN` is the finite idele `π̄` with `π π̄ = N`, and in the bounds `f = numInfPlaces E`.
* `S.Classes` is the set of double cosets of `Gf E κ` under the rational points and the level
  `S.sourceLevel`. If `g` is the chosen representative of the class `c`, then the lattice
  `S.classLatticeX₀ c`, also written `Λ ∩ X₀`, consists of the vectors `v` for which `g⁻¹ v` is
  integral with entry `k₀` divisible by `π̄`.
* `discriminant r L` is the square root of the generalised index `genIndex` of the Gram determinant
  of a basis of the lattice `L` of rank `r`.
-/

noncomputable section

namespace New.Filling

/-! ## Means over the classes, and cosets told apart by one row -/

section ClassesAndCosets

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.DoubleCoset _root_.GRHReadable.Subgroup _root_.Subgroup

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Let `A` be finite and nonempty with elements mapped by `a` into the finite adelic unitary group
`Gf E κ`, and let `f` be a function on `S.Classes`, the double cosets of this group under the
rational points and the level. If for every `u` the sum of `f` over the classes of the translates
`u * a φ`, `φ ∈ A`, is at most `card A * b`, then the sum of `f` over all classes is at most
`card S.Classes * b` (for `b ≥ 0`). -/
lemma sum_classes_le_of_sum_translates_le {A : Type} [Fintype A] [Nonempty A] (a : A → Gf E 𝔰.κ)
    (f : S.Classes → ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b)
    (h_translates : ∀ u : Gf E 𝔰.κ, ∑ φ : A, f ⟦u * a φ⟧ ≤ .ofReal (card A * b)) :
    ∑ c : S.Classes, f c ≤ .ofReal (card S.Classes * b) := by
  -- `f` is finite, since every class is a term of one of the sums.
  have f_ne_top : ∀ c : S.Classes, f c ≠ ∞ := Quotient.ind fun g ↦ by
    obtain ⟨φ⟩ : Nonempty A := inferInstance
    simpa using
      sum_ne_top.mp (ne_top_of_le_ne_top ofReal_ne_top (h_translates (g / a φ))) φ (mem_univ φ)
  lift f to S.Classes → NNReal using f_ne_top
  -- The defect `δ = b - f` is a function on the double cosets.
  let δ (g : Gf E 𝔰.κ) : ℝ := b - f ⟦g⟧
  have δ_inv : ∀ γ ∈ stdRatPoints, ∀ k ∈ S.sourceLevel, ∀ g : Gf E 𝔰.κ, δ (γ * g * k) = δ g := by
    intro γ hγ k hk g
    have same_class : (⟦g⟧ : S.Classes) = ⟦γ * g * k⟧ :=
      Quotient.sound (DoubleCoset.rel_iff.mpr ⟨γ, hγ, k, hk, rfl⟩)
    simp only [δ, same_class]
  have δ_fixed : S.sourceLevel ≤ rightStabilizer δ := fun k hk g ↦ by
    simpa using δ_inv 1 (one_mem _) k hk g
  have δ_smooth : δ ∈ smoothInvariants stdRatPoints :=
    ⟨fun γ hγ g ↦ by simpa using δ_inv γ hγ 1 (one_mem _) g,
      isOpen_mono δ_fixed S.isLevel_sourceLevel.isOpen⟩
  -- The sum of the translates of `δ` is nonnegative, and the integral is translation invariant.
  have translates_nonneg (g : Gf E 𝔰.κ) : 0 ≤ ∑ φ : A, δ (g * a φ) := by
    have h_real : ((∑ φ : A, f ⟦g * a φ⟧ : NNReal) : ℝ) ≤ card A * b :=
      (le_ofReal_iff_toReal_le coe_ne_top (by positivity)).mp
        ((ofNNReal_finsetSum _ _).trans_le (h_translates g))
    simpa [δ] using h_real
  have integral_nonneg : 0 ≤ ∑ _φ : A, classIntegral stdRatPoints S.sourceLevel δ :=
    calc 0 ≤ classIntegral stdRatPoints S.sourceLevel fun g ↦ ∑ φ : A, δ (g * a φ) := by
          -- The integral is a weighted sum of values with nonnegative weights.
          refine mul_nonneg (by simp) (finsum_nonneg fun q ↦ mul_nonneg (by simp) ?_)
          exact translates_nonneg q.out
      _ = ∑ _φ : A, classIntegral stdRatPoints S.sourceLevel δ :=
          classIntegral_sum univ (fun _ ↦ AddMonoidHom.id ℝ) a (fun _ ↦ δ_smooth) fun _ ↦ rfl
  -- As `S.sourceLevel` fixes `δ`, its integral is the sum of `b - f c` over the classes `c`.
  have integral_eq :
      classIntegral stdRatPoints S.sourceLevel δ = ∑ c : S.Classes, (b - f c : ℝ) := by
    rw [classIntegral_eq_classSum δ_fixed, classSum_sourceLevel_eq_sum]
    exact sum_congr rfl fun c _ ↦ congrArg (fun d : S.Classes ↦ b - (f d : ℝ)) c.out_eq
  have h_real : ((∑ c : S.Classes, f c : NNReal) : ℝ) ≤ card S.Classes * b := by
    simpa [integral_eq, Fintype.card_pos] using integral_nonneg
  rw [← ofNNReal_finsetSum]
  exact (le_ofReal_iff_toReal_le coe_ne_top (by positivity)).mpr h_real

/-- Let `y`, `y'` be integral unitary matrices whose inverses have congruent rows `𝔰.k₀` modulo the
idele `S.piN` of the filling `S` (`InverseRowsCongruent`). Then `y` and `y'` lie in the same coset
of the subgroup of elements that the inclusion `S.inclHFin` of `Gf E κ` in the unitary group of the
large space maps into the subgroup `S.latticeStabilizer` of integral matrices in the lattice
basis. -/
lemma inv_mul_mem_of_inverseRowsCongruent {y y' : stdLevel E 𝔰.κ}
    (h_congr : S.InverseRowsCongruent y y') :
    y⁻¹ * y' ∈ (S.latticeStabilizer.comap S.inclHFin).subgroupOf (stdLevel E 𝔰.κ) := by
  -- It is enough that row `k₀` of `y⁻¹ y'` is congruent to that of `1`.
  refine S.inclHFin_mem_latticeStabilizer_iff.2 ⟨(y⁻¹ * y').2, fun _ j ↦ ?_⟩
  -- Apply the difference of the rows to the integral column `j` of `y'`.
  let Y : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := ((y⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ)
  let Y' : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := ((y'⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ)
  let M : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := (y' : Gf E 𝔰.κ)
  let row : Matrix Unit 𝔰.κ (𝔸f E) := replicateRow Unit (Y 𝔰.k₀) - replicateRow Unit (Y' 𝔰.k₀)
  have h_image : row *ᵥ Mᵀ j ∈ colLattice (Ô E) row :=
    ⟨Mᵀ j, y'.2.isIntMatrix.transpose j, rfl⟩
  have h_entry : ((Y - Y') * M) 𝔰.k₀ j ∈ Ô E ∙ S.piN.1 := h_congr h_image
  simpa [M, Y, Y', Matrix.sub_mul] using h_entry

end ClassesAndCosets

/-!
## Lattices of given corank

The lattice of a class is the kernel of a row modulo `piN` on a unimodular lattice. One averages
over the rows and counts the rows that vanish modulo `piN` on a given lattice. One then sums over
the sublattices of finite index of a primitive lattice, and finally over the primitive lattices.
-/

section CrudeLattices

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fintype _root_.ENNReal _root_.Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section Forms

variable {S : Filling E 𝔰}

/-! ### Unimodular lattices -/

omit [HasPrimitiveRoot5040 E] in
/-- Let the chosen representative of the class `c` be `η u y` with `η` rational and `y` integral,
and let `L` lie in the lattice `Λ ∩ X₀` of `c`, which consists of the vectors `v` for which
`(η u y)⁻¹ v` is integral with entry `k₀` divisible by `π̄ = S.piN`. Then `η⁻¹ L` lies in `u Ô ^ κ`,
and the form of `y` vanishes on it modulo `π̄`. -/
lemma map_le_and_rowVanishesModPiN_of_out_eq {c : S.Classes} {η : U (stdSpace E 𝔰.κ).J}
    {u : Gf E 𝔰.κ} {y : stdLevel E 𝔰.κ} (hc : c.out = (stdSpace E 𝔰.κ).embFin η * u * y)
    {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (h_le : L ≤ S.classLatticeX₀ c) :
    L.map ((finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val).mulVecLin.restrictScalars (Ô E)) ≤
      unimodularLattice u ∧
    S.RowVanishesModPiN u y
      (L.map ((finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val).mulVecLin.restrictScalars (Ô E))) := by
  let Y : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := ((y⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ)
  let H : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val
  have hH : H = ((stdSpace E 𝔰.κ).embFin η⁻¹ : Gf E 𝔰.κ) := by simp [H, -map_inv]
  have h_coord : S.classCoordX₀ c = middleInclusionMatrix 𝔰 S.piN * (Y * (u.1.inv * H)) := by
    rw [classCoordX₀, hc, _root_.mul_inv_rev, _root_.mul_inv_rev, ← map_inv, hH]
    -- The coercion to matrices respects products, and turns `u⁻¹` into `u.1.inv`.
    rfl
  -- For `v ∈ L` the vector `y⁻¹ u⁻¹ η⁻¹ v` is integral, with entry `k₀` divisible by `piN`.
  have h_vector (v : 𝔰.κ → 𝔸f E) (hv : v ∈ L) :
      Y *ᵥ u.1.inv *ᵥ H *ᵥ v ∈ intVectors (Ô E) 𝔰.κ ∧
      (Y *ᵥ u.1.inv *ᵥ H *ᵥ v) 𝔰.k₀ ∈ Ô E ∙ S.piN.1 := by
    have h_int : IsIntMatrix (Ô E)
        (middleInclusionMatrix 𝔰 S.piN * replicateCol Unit (Y *ᵥ u.1.inv *ᵥ H *ᵥ v)) := fun i j ↦ by
      -- `classLatticeX₀` consists of the vectors that `classCoordX₀` makes integral.
      have h_entry : (S.classCoordX₀ c *ᵥ v) i ∈ Ô E := h_le hv i
      rwa [h_coord, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at h_entry
    obtain ⟨h_all, h_row⟩ := S.isIntMatrix_middleInclusionMatrix_mul_iff.1 h_int
    exact ⟨fun i ↦ h_all i (), h_row ()⟩
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    exact (mulVec_mem_intVectors_iff (inv_mem y.2)).1 (h_vector v hv).left
  · rintro _ ⟨v, hv, rfl⟩
    exact (h_vector v hv).right

/-- Let `E` contain a primitive 5040th root of unity, let `S` be filling data over `E`, and let the
chosen representative of the class `c` be `η u y` with `η` rational and `y` integral. The sum of
`(disc L) ^ (-k)`, `k = #κ`, over the lattices `L` of rank `r` and discriminant at most
`S.discriminantBound` in `Λ ∩ X₀` is at most the same sum over those in `u Ô ^ κ` on which the form
"row `𝔰.k₀` of `y⁻¹ u⁻¹`" vanishes modulo `S.piN`. -/
lemma tsum_discriminant_inv_le_of_out_eq {c : S.Classes} {η : U (stdSpace E 𝔰.κ).J} {u : Gf E 𝔰.κ}
    {y : stdLevel E 𝔰.κ} (hc : c.out = (stdSpace E 𝔰.κ).embFin η * u * y) (r : ℕ) :
    ∑' L : S.BoundedDiscSublattice r (S.classLatticeX₀ c),
      ENNReal.ofReal (discriminant r L.val ^ 𝔰.k)⁻¹ ≤
      ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
        S.discWeightIfRowVanishes u y r L.val := by
  -- The rational isometry `η⁻¹` moves the lattices injectively and preserves the discriminant.
  let H : Matrix 𝔰.κ 𝔰.κ E := (η⁻¹ : GL 𝔰.κ E).val
  let P : (𝔰.κ → 𝔸f E) →ₗ[Ô E] 𝔰.κ → 𝔸f E := (finAdeleMatrix H).mulVecLin.restrictScalars (Ô E)
  have hH : Hᴴ * H = 1 := by simpa [H] using mem_U.1 η⁻¹.2
  have h_inv : finAdeleMatrix Hᴴ * finAdeleMatrix H = 1 := by
    simpa only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] using congrArg finAdeleMatrix hH
  have hP : Function.Injective P := injective_restrictScalars_mulVecLin h_inv
  have h_map (L : S.BoundedDiscSublattice r (S.classLatticeX₀ c)) :
      (IsLatticeOfRank r (L.1.map P) ∧ L.1.map P ≤ unimodularLattice u ∧
        discriminant r (L.1.map P) ≤ S.discriminantBound) ∧
      S.RowVanishesModPiN u y (L.1.map P) ∧ discriminant r (L.1.map P) = discriminant r L.1 := by
    obtain ⟨L, hL, h_le, h_small⟩ := L
    obtain ⟨h_rank, h_disc⟩ := hL.map_of_unitary hH
    obtain ⟨h_map_le, h_kills⟩ := map_le_and_rowVanishesModPiN_of_out_eq hc h_le
    exact ⟨⟨h_rank, h_map_le, h_disc.trans_le h_small⟩, h_kills, h_disc⟩
  let move (L : S.BoundedDiscSublattice r (S.classLatticeX₀ c)) :
    S.BoundedDiscSublattice r (unimodularLattice u) :=
    ⟨L.1.map P, (h_map L).1⟩
  have h_move : Function.Injective move := fun L L' h ↦
    Subtype.ext (Submodule.map_injective_of_injective hP (congrArg Subtype.val h))
  calc _ = ∑' L : S.BoundedDiscSublattice r (S.classLatticeX₀ c),
         S.discWeightIfRowVanishes u y r (move L).1 := by
        refine tsum_congr fun L ↦ ?_
        obtain ⟨-, h_kills, h_disc⟩ := h_map L
        rw [discWeightIfRowVanishes, Set.indicator_of_mem h_kills, h_disc]
    _ ≤ _ := tsum_comp_le_tsum_of_injective h_move fun L ↦ S.discWeightIfRowVanishes u y r L.1

omit [HasPrimitiveRoot5040 E] in
/-- Let `u` be in `Gf E 𝔰.κ`, and let `φ` be a coset in `stdLevel E 𝔰.κ` of the preimage under
`inclHFin` of `latticeStabilizer`, with chosen element `φ.out`. Then the chosen representative of
the class of `u * φ.out` in the double cosets `S.Classes` equals `embFin η * u * y`. Here `η` is
some rational point of the unitary group `U` of the standard form on `𝔰.κ`, and `y` is some element
of `stdLevel E 𝔰.κ` lying in the coset `φ`. Of the standing hypotheses `S.IsAdmissible`, only one is
used: the level `sourceLevel` of `S`, which defines the double cosets `S.Classes`, is the preimage
of K(M). -/
lemma exists_mk_out_eq_embFin_mul [S.IsAdmissible] (u : Gf E 𝔰.κ) (φ : S.LatticeStabilizerCoset) :
    ∃ (η : U (stdSpace E 𝔰.κ).J) (y : stdLevel E 𝔰.κ),
      (y : S.LatticeStabilizerCoset) = φ ∧
      (⟦u * φ.out⟧ : S.Classes).out = (stdSpace E 𝔰.κ).embFin η * u * y := by
  obtain ⟨_, ⟨η, rfl⟩, g, hg, h_out⟩ : ∃ γ ∈ stdRatPoints (E := E), ∃ g ∈ S.sourceLevel,
      (⟦u * φ.out⟧ : S.Classes).out = γ * (u * φ.out : Gf E 𝔰.κ) * g :=
    (DoubleCoset.eq ..).1 (DoubleCoset.out_eq' ..).symm
  have hg_level : S.inclHFin g ∈ S.principalLevel := IsAdmissible.sourceLevel_eq.le hg
  have hg_stab : S.inclHFin g ∈ S.latticeStabilizer :=
    (S.principalLevel_eq_unitaryLevel.le hg_level).1
  refine ⟨η, φ.out * ⟨g, S.isLevel_sourceLevel.le hg⟩, ?_, h_out.trans (by simp [mul_assoc])⟩
  exact (QuotientGroup.mk_mul_of_mem φ.out hg_stab).trans φ.out_eq

/-! ### Forms and sublattices -/

variable (S) in
/-- The generalised index of `S.piN` is `N ^ f`, where `N = π π̄` and `f` is the number of
infinite places of `E`. -/
lemma genIndex_piN_eq_pow : genIndex S.piN.val = S.N ^ numInfPlaces E := by
  have h_sq : genIndex S.piN.1 ^ 2 = (S.N ^ numInfPlaces E) ^ 2 := by
    rw [← genIndex_natCast, ← S.piN_mul_star, map_mul, genIndex_star, sq]
  exact (pow_left_inj₀ (genIndex_pos _).le (by positivity) two_ne_zero).1 h_sq

omit [HasPrimitiveRoot5040 E] in
/-- A vector lies in `d Ô ^ ι` if and only if its multiple by `d⁻¹` is integral. -/
lemma mem_smul_intVectors_iff {ι : Type} {d : (𝔸f E)ˣ} {v : ι → 𝔸f E} :
    v ∈ d • intVectors (Ô E) ι ↔ d⁻¹ • v ∈ intVectors (Ô E) ι := by
  refine ⟨?_, fun hv ↦ ⟨d⁻¹ • v, hv, smul_inv_smul d v⟩⟩
  rintro ⟨w, hw : w ∈ intVectors (Ô E) ι, rfl⟩
  simpa [inv_smul_smul, ← Units.smul_def] using hw

omit [HasPrimitiveRoot5040 E] in
/-- Let `U` be invertible with `U` and `U⁻¹` integral, and let `m` be its first `r` columns
`firstCols e U`. Two forms `v`, `w` are congruent modulo `d` if their values on the other columns
of `U` are, and if their values on `m A`, divided by `d`, differ by a combination of the rows of
`A` with integral coefficients. -/
lemma sub_mem_smul_intVectors_of_values {π : Type} [Fintype π] [DecidableEq π] {r l : ℕ}
    {e : Fin r ⊕ Fin l ≃ π} {U : GL π (𝔸f E)} (hU : U ∈ intGL π (Ô E))
    {A : GL (Fin r) (𝔸f E)} {d : (𝔸f E)ˣ} {v w : π → 𝔸f E}
    (h_rows : d⁻¹ • v ᵥ* (firstCols e U * A.val) - d⁻¹ • w ᵥ* (firstCols e U * A.val) ∈
      colLattice (Ô E) A.valᵀ)
    (h_rest : (fun i : Fin l ↦ (v ᵥ* U.val) (e (.inr i)) - (w ᵥ* U.val) (e (.inr i))) ∈
      d • intVectors (Ô E) (Fin l)) :
    v - w ∈ d • intVectors (Ô E) π := by
  obtain ⟨s, hs_int, hs : A.valᵀ *ᵥ s =
    d⁻¹ • v ᵥ* (firstCols e U * A.val) - d⁻¹ • w ᵥ* (firstCols e U * A.val)⟩ := h_rows
  let z : π → 𝔸f E := d⁻¹ • (v - w)
  have h_first : z ᵥ* firstCols e U = s := by
    refine vecMul_injective_of_isUnit A.isUnit ?_
    show (z ᵥ* firstCols e U) ᵥ* A.val = s ᵥ* A.val
    rw [← mulVec_transpose A.val s, hs, vecMul_vecMul, smul_vecMul, sub_vecMul, smul_sub]
  have h_values : z ᵥ* U.val ∈ intVectors (Ô E) π := by
    intro p
    obtain ⟨i | i, rfl⟩ := e.surjective p
    · rw [show (z ᵥ* U.val) (e (.inl i)) = s i from congrFun h_first i]
      exact hs_int i
    · simpa only [z, smul_vecMul, sub_vecMul, Pi.smul_apply, Pi.sub_apply] using
        mem_smul_intVectors_iff.1 h_rest i
  refine mem_smul_intVectors_iff.2 ?_
  simpa only [mulVec_transpose, vecMul_vecMul, U.mul_inv, vecMul_one] using
    hU.isIntMatrix_inv.transpose.mulVec h_values

/-- **Few forms vanish on a sublattice.** Let the CM field `E` contain a primitive 5040th root of
unity. Let `m` be a basis of a primitive sublattice of rank `r` and corank `l` in `Ô ^ π`, and let
`L` be its sublattice with the basis `m A`. For `a` in a set `B` let `Y a` be integral linear forms
whose values on `L` are divisible by the integral idele `d` and which are pairwise incongruent
modulo `d`. Then `B` has at most `[det A] [d] ^ l` elements, where `[·]` is the generalised index
and `[det A]` is the index of `L` in the primitive sublattice. -/
lemma encard_le_of_vecMul_mem_smul {α π : Type} [Fintype π] {r l : ℕ} {B : Set α}
    (Y : α → π → 𝔸f E) {m : Matrix π (Fin r) (𝔸f E)} {A : GL (Fin r) (𝔸f E)} {d : (𝔸f E)ˣ}
    (hY : ∀ a ∈ B, Y a ∈ intVectors (Ô E) π) (hm : IsPrimitiveMatrix (Ô E) m)
    (h_rank : r + l = card π) (hA : IsIntMatrix (Ô E) A.val) (hd : d.val ∈ Ô E)
    (h_kills : ∀ a ∈ B, Y a ᵥ* (m * A.val) ∈ d • intVectors (Ô E) (Fin r))
    (h_incongruent : ∀ a ∈ B, ∀ b ∈ B, Y a - Y b ∈ d • intVectors (Ô E) π → a = b) :
    B.encard ≤ ENNReal.ofReal (genIndex A.val.det * genIndex d.val ^ l) := by
  classical
  -- Extend `m` to a basis `U` of `Ô ^ π`, and write the values of `Y a` on `m A` as `d W a`. The
  -- class of `W a` modulo the rows of `A` fixes the values on `m` modulo `d`, and the values on the
  -- other `l` basis vectors have `[d] ^ l` classes modulo `d`.
  let e : Fin r ⊕ Fin l ≃ π := equivOfCardEq (by simpa using h_rank)
  obtain ⟨U, hU, rfl⟩ : ∃ U ∈ intGL π (Ô E), m = firstCols e U :=
    (isValuationPair_Ô.exists_firstCols_iff e).2 hm
  let W (a : α) : Fin r → 𝔸f E := d⁻¹ • Y a ᵥ* (firstCols e U * A.val)
  let rest (a : α) (i : Fin l) : 𝔸f E := (Y a ᵥ* U.val) (e (.inr i))
  have h_rest_int (a : α) (ha : a ∈ B) : rest a ∈ intVectors (Ô E) (Fin l) := fun i ↦ by
    simpa only [mulVec_transpose] using hU.isIntMatrix.transpose.mulVec (hY a ha) (e (.inr i))
  have hW_int (a : α) (ha : a ∈ B) : W a ∈ intVectors (Ô E) (Fin r) :=
    mem_smul_intVectors_iff.1 (h_kills a ha)
  have hA_pos : 0 < genIndex A.val.det := genIndex_pos A.det
  have h_index : (submoduleIndex (colLattice (Ô E) A.valᵀ) (intVectors (Ô E) (Fin r)) : ℝ) =
      genIndex A.val.det := by
    rw [← det_transpose]
    exact submoduleIndex_colLattice_intVectors (M := transposeGL A) hA.transpose
  have h_unique (a : α) (ha : a ∈ B) (b : α) (hb : b ∈ B)
      (h_rows : W a - W b ∈ colLattice (Ô E) A.valᵀ)
      (h_rest : rest a - rest b ∈ d • intVectors (Ô E) (Fin l)) : a = b :=
    h_incongruent a ha b hb (sub_mem_smul_intVectors_of_values hU h_rows h_rest)
  -- Sort the forms by the class of `W a`, and those in one such class by the class of `rest a`.
  have h_class (C : Set α) (hC : C ⊆ B)
      (h_rows : ∀ a ∈ C, ∀ b ∈ C, W a - W b ∈ colLattice (Ô E) A.valᵀ) :
      C.encard ≤ ENNReal.ofReal (genIndex d.val ^ l) := by
    refine (encard_le_of_colouring (fun a (_ : Unit) ↦ rest a) (submoduleIndex_smul_ne_zero hd)
      (fun a ha _ ↦ h_rest_int a (hC ha)) (x := 1) fun D hD _ _ h_rest ↦ ?_).trans_eq ?_
    · have h_single : D.encard ≤ 1 := Set.encard_le_one_iff.2 fun a b ha hb ↦
        h_unique a (hC (hD ha)) b (hC (hD hb)) (h_rows a (hD ha) b (hD hb)) (h_rest a ha b hb ())
      exact_mod_cast h_single
    · rw [submoduleIndex_smul_intVectors hd, card_unit, pow_one, mul_one, Fintype.card_fin]
  have h_finite : submoduleIndex (colLattice (Ô E) A.valᵀ) (intVectors (Ô E) (Fin r)) ≠ 0 :=
    mod_cast h_index.trans_ne hA_pos.ne'
  refine (encard_le_of_colouring (fun a (_ : Unit) ↦ W a) h_finite (fun a ha _ ↦ hW_int a ha)
    fun C hC _ _ h_rows ↦ h_class C hC fun a ha b hb ↦ h_rows a ha b hb ()).trans_eq ?_
  rw [h_index, card_unit, pow_one, ofReal_mul hA_pos.le]

/-- Let `E` contain a primitive 5040th root of unity, and let `S` be filling data over `E` with
prime `N = π π̄` and `π̄ = S.piN`. The set `S.LatticeStabilizerCoset` is the quotient of `stdLevel`,
the group of integral unitary matrices on `κ`, by its subgroup of matrices whose row `𝔰.k₀` is
congruent to that of `1` modulo `π̄`. Let `y φ` be an element of each such coset `φ`,
let `V` have codimension `l`, and let `A` be invertible over the finite adeles, with integral
entries. Let `m = sublatticeBasis u.val.val_inv V` be the basis of the adelic points of `V` in
`u Ô ^ κ`. Then for at most `[det A] (N ^ f) ^ l` cosets `φ` the form "row `𝔰.k₀` of
`(y φ)⁻¹ u⁻¹`" vanishes modulo `π̄` on the lattice with basis `m A`. Here `[·]` is the generalised
index and `f` is the number of infinite places. -/
lemma encard_rowVanishesModPiN_le (u : Gf E 𝔰.κ) {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {V : Submodule E (𝔰.κ → E)} {l : ℕ}
    (h_rank : finrank E V + l = 𝔰.k) {A : GL (Fin (finrank E V)) (𝔸f E)}
    (hA : IsIntMatrix (Ô E) A.val) :
    {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ)
        (colLattice (Ô E) ((sublatticeBasis u.val.val_inv V).val * A.val))}.encard ≤
      ENNReal.ofReal (genIndex A.val.det * (S.N ^ numInfPlaces E) ^ l) := by
  -- Count the rows `k₀` of the `(y φ)⁻¹` modulo `piN`; congruent rows belong to one coset.
  let m : Matrix 𝔰.κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis u.1.val_inv V).1
  let B : Set S.LatticeStabilizerCoset :=
    {φ | S.RowVanishesModPiN u (y φ) (colLattice (Ô E) (m * A.1))}
  let row (φ : S.LatticeStabilizerCoset) : 𝔰.κ → 𝔸f E :=
    (((y φ)⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ).val.val 𝔰.k₀
  have h_kills (φ : S.LatticeStabilizerCoset) (hφ : φ ∈ B) : row φ ᵥ* (u.1.inv * m * A.1) ∈
      S.piN • intVectors (Ô E) (Fin (finrank E V)) := by
    have h_entry (i : Fin (finrank E V)) : ∃ a ∈ Ô E,
        S.piN * a = (row φ ᵥ* (u.1.inv * m * A.1)) i := by
      rw [Matrix.mul_assoc]
      obtain ⟨a, ha, h_value⟩ := mem_span_singleton_iff_exists_mul.1 (hφ _ (col_mem_colLattice i))
      exact ⟨a, ha, h_value.symm⟩
    choose a ha h_value using h_entry
    exact ⟨a, ha, funext h_value⟩
  have h_apart (φ : S.LatticeStabilizerCoset) (_ : φ ∈ B) (φ' : S.LatticeStabilizerCoset)
    (_ : φ' ∈ B)
      (h_congr : row φ - row φ' ∈ S.piN • intVectors (Ô E) 𝔰.κ) : φ = φ' := by
    obtain ⟨a, ha, h_value⟩ := h_congr
    rw [← hy φ, ← hy φ']
    refine QuotientGroup.eq.2 (inv_mul_mem_of_inverseRowsCongruent (colLattice_le fun i ↦ ?_))
    -- Entry `i` of the difference of the two rows is `π̄ a i`.
    exact mem_span_singleton_iff_exists_mul.2 ⟨a i, ha i, (congrFun h_value i).symm⟩
  rw [← S.genIndex_piN_eq_pow]
  exact encard_le_of_vecMul_mem_smul row (fun φ _ ↦ (y φ).2.isIntMatrix_inv 𝔰.k₀)
    (isPrimitiveMatrix_mul_sublatticeBasis u.1.val_inv V) h_rank hA S.piN_mem h_kills h_apart

/-- Let `E` contain a primitive 5040th root of unity, and let `S` be filling data over `E` with
prime `N = π π̄` and `π̄ = S.piN`. The set `S.LatticeStabilizerCoset` is the quotient of `stdLevel`,
the group of integral unitary matrices on `κ`, by its subgroup of matrices whose row `𝔰.k₀` is
congruent to that of `1` modulo `π̄`. Let `y φ` be an element of each such coset `φ`, and let
`L ⊂ u Ô ^ κ` be a lattice of rank `r` and corank `l`. There is a subspace `V` of dimension `r` such
that `L` has a finite index `i` in the lattice `saturatedLattice` of adelic points of `V` in
`u Ô ^ κ`, `disc L` is `i` times the discriminant of that lattice, and for at most `i (N ^ f) ^ l`
of the `φ` the form "row `𝔰.k₀` of `(y φ)⁻¹ u⁻¹`" takes values divisible by `π̄` on `L`
(`RowVanishesModPiN`). -/
lemma exists_saturatedLattice_encard_rowVanishesModPiN_le (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ) {r l : ℕ}
    (h_rank : r + l = 𝔰.k)
    {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L) (h_le : L ≤ unimodularLattice u) :
    ∃ V : Submodule E (𝔰.κ → E),
      finrank E V = r ∧
      L ≤ saturatedLattice u.val.val_inv V ∧
      submoduleIndex L (saturatedLattice u.val.val_inv V) ≠ 0 ∧
      discriminant r L = sublatticeDiscriminant u.val.val_inv V *
        submoduleIndex L (saturatedLattice u.val.val_inv V) ∧
      {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard ≤ ENNReal.ofReal
        (submoduleIndex L (saturatedLattice u.val.val_inv V) * (S.N ^ numInfPlaces E) ^ l) := by
  -- `L` has a basis `m A`, with `m` a basis of the saturated lattice; the index is `[det A]`.
  obtain ⟨V, A, rfl, hA, rfl, h_disc⟩ :
      ∃ (V : Submodule E (𝔰.κ → E)) (A : GL (Fin (finrank E V)) (𝔸f E)),
        finrank E V = r ∧ IsIntMatrix (Ô E) A.1 ∧
        colLattice (Ô E) ((sublatticeBasis u.1.val_inv V).1 * A.1) = L ∧
        discriminant r L = sublatticeDiscriminant u.1.val_inv V * genIndex A.1.det :=
    hL.exists_eq_colLattice_sublatticeBasis_mul u.1.val_inv h_le
  let m : Matrix 𝔰.κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis u.1.val_inv V).1
  have hm : IsPrimitiveMatrix (Ô E) (u.1.inv * m) :=
    isPrimitiveMatrix_mul_sublatticeBasis u.1.val_inv V
  have h_inv : HasLeftInv m := by
    obtain ⟨p, -, hp⟩ := hm.right
    exact ⟨p * u.1.inv, by rw [Matrix.mul_assoc, hp]⟩
  have h_index : submoduleIndex (colLattice (Ô E) (m * A.1)) (saturatedLattice u.1.val_inv V) =
      genIndex A.1.det := submoduleIndex_colLattice_mul h_inv hA
  refine ⟨V, rfl, colLattice_mul_le m hA, ?_, by rw [h_index, h_disc], ?_⟩
  · exact Nat.cast_ne_zero.1 (h_index.trans_ne (genIndex_pos A.det).ne')
  · rw [h_index]
    exact encard_rowVanishesModPiN_le u hy h_rank hA

/-- Let `d, i ≥ 1` be real numbers with `d i ≤ H`, and let `r ≤ k`. Then `i (d i) ^ (-k)` is at most
`H ^ (μ + 2) d ^ (-k-1) i ^ (-r-μ)` for every `μ`. -/
lemma mul_inv_pow_le_of_mul_le {d i H : ℝ} (hd : 1 ≤ d) (hi : 1 ≤ i) (hH : d * i ≤ H) {r k : ℕ}
    (hr : r ≤ k) (μ : ℕ) :
    i * ((d * i) ^ k)⁻¹ ≤ H ^ (μ + 2) * ((d ^ (k + 1))⁻¹ * i⁻¹ ^ (r + μ)) := by
  have hi_le : i ≤ H := (le_mul_of_one_le_left (by positivity) hd).trans hH
  have hH_pos : 0 < H := by linarith
  calc i * ((d * i) ^ k)⁻¹
    _ = i * (d * i) ^ (μ + 1) * (d ^ (k + μ + 1) * i ^ (k + μ + 1))⁻¹ := by
      field_simp
      ring
    _ ≤ H * H ^ (μ + 1) * (d ^ (k + 1) * i ^ (r + μ))⁻¹ := by
      have hd_pow : d ^ (k + 1) ≤ d ^ (k + μ + 1) := pow_le_pow_right₀ hd (by lia)
      have hi_pow : i ^ (r + μ) ≤ i ^ (k + μ + 1) := pow_le_pow_right₀ hi (by lia)
      gcongr
    _ = H ^ (μ + 2) * ((d ^ (k + 1))⁻¹ * i⁻¹ ^ (r + μ)) := by ring

/-- For a finite adelic unitary `u` and a subspace `V` of `E ^ κ`, the lattice of the adelic points
of `V` in `u Ô ^ κ` has discriminant at least `1`. -/
lemma one_le_sublatticeDiscriminant_unimodular (u : Gf E 𝔰.κ) (V : Submodule E (𝔰.κ → E)) :
    1 ≤ sublatticeDiscriminant u.val.val_inv V := by
  refine one_le_sublatticeDiscriminant u.1.val_inv V fun m hm ↦ ?_
  -- As `u⁻¹` is unitary, the Gram matrix of `m` is that of the integral matrix `u⁻¹ m`.
  have h_unitary : (u.1.inv)ᴴ * u.1.inv = 1 := by simpa using mem_U.1 u⁻¹.2
  have h_gram : (u.1.inv * m)ᴴ * (u.1.inv * m) = mᴴ * m := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ u.1.inv, h_unitary,
      Matrix.one_mul]
  rw [← h_gram]
  exact hm.conjTranspose.mul hm

omit [HasPrimitiveRoot5040 E] in
/-- Let `u` be in `Gf E 𝔰.κ`, let `y` assign an element `y φ` of `stdLevel E 𝔰.κ` to each coset `φ`
in `S.LatticeStabilizerCoset`, and let `L` be an `Ô`-submodule of `𝔸f E ^ 𝔰.κ`. The sum over these
cosets `φ` of the weights `S.discWeightIfRowVanishes u (y φ) r L` equals the number of cosets `φ`
for which the form of `y φ` vanishes on `L` modulo `piN`, times `(discriminant r L ^ 𝔰.k)⁻¹`. -/
lemma sum_discWeightIfRowVanishes_eq_encard_mul [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    (y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ) (r : ℕ) (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L =
      {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard *
        ENNReal.ofReal (discriminant r L ^ 𝔰.k)⁻¹ := by
  rw [← tsum_set_const,
    _root_.tsum_subtype _ fun _ : S.LatticeStabilizerCoset ↦
      ENNReal.ofReal (discriminant r L ^ 𝔰.k)⁻¹,
    tsum_fintype]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  by_cases h_kills : S.RowVanishesModPiN u (y φ) L <;> simp [discWeightIfRowVanishes, h_kills]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `S` be filling data over `E` with shape `𝔰`, and let `u` be in `Gf E 𝔰.κ`. The set
`S.LatticeStabilizerCoset` is the quotient of `stdLevel`, the group of integral unitary matrices on
`κ`, by its subgroup of matrices whose row `k₀` is congruent to that of `1` modulo `S.piN`. Let
`y φ` be an element of each such coset `φ`, and call row `k₀` of `(y φ)⁻¹ u⁻¹` the form of `φ`. Let
`k = #κ`, let `r + l = k`, and let `L` be a lattice of rank `r` in `u Ô ^ κ` with discriminant at
most `H`. Then `L` has a finite index `i` in the lattice of the adelic points in `u Ô ^ κ` of some
subspace `V`. Moreover, the sum of `(disc L) ^ (-k)` over the `φ` whose form vanishes on `L` modulo
`S.piN` is at most `(N ^ f) ^ l H ^ (μ + 2) * subspaceDiscWeight u l V * i ^ (-dim V - μ)`, for any
natural number `μ`. Here `subspaceDiscWeight u l V` is `d ^ (-k-1)` if `V` has codimension `l`, with
`d` the discriminant of that lattice of `V`, and `0` otherwise. `N` is the prime of `S`, `H` is
`discriminantBound` and `f` is the number of infinite places. -/
lemma exists_sum_discWeightIfRowVanishes_le [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {r l : ℕ} (h_rank : r + l = 𝔰.k) (μ : ℕ) (L : S.BoundedDiscSublattice r (unimodularLattice u)) :
    ∃ V : Submodule E (𝔰.κ → E),
      (L.val ≤ saturatedLattice u.val.val_inv V ∧
        submoduleIndex L.val (saturatedLattice u.val.val_inv V) ≠ 0) ∧
      ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L.val ≤
        ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2)) *
          (subspaceDiscWeight u l V *
            (submoduleIndex L.val (saturatedLattice u.val.val_inv V) : ℝ≥0∞)⁻¹ ^
              (finrank E V + μ)) := by
  obtain ⟨L, hL, h_le, h_small⟩ := L
  -- At most `i (N ^ f) ^ l` forms vanish on `L`, and each of them contributes `(d i) ^ (-k)`.
  obtain ⟨V, rfl, h_sat, h_index, h_disc, h_forms⟩ :=
    exists_saturatedLattice_encard_rowVanishesModPiN_le u hy h_rank hL h_le
  refine ⟨V, ⟨h_sat, h_index⟩, ?_⟩
  set d : ℝ := sublatticeDiscriminant u.1.val_inv V
  set i : ℕ := submoduleIndex L (saturatedLattice u.1.val_inv V)
  have hd : 1 ≤ d := one_le_sublatticeDiscriminant_unimodular u V
  have hi : (1 : ℝ) ≤ i := Nat.one_le_cast.2 h_index.pos
  have hi_pos : (0 : ℝ) < i := one_pos.trans_le hi
  have h_di : d * i ≤ S.discriminantBound := h_disc.ge.trans h_small
  have h_exponents : i * ((d * i) ^ 𝔰.k)⁻¹ ≤
      S.discriminantBound ^ (μ + 2) * ((d ^ (𝔰.k + 1))⁻¹ * (i : ℝ)⁻¹ ^ (finrank E V + μ)) :=
    mul_inv_pow_le_of_mul_le hd hi h_di (Nat.le.intro h_rank) μ
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound :=
    (hL.discriminant_pos.trans_le h_small).le
  calc ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) (finrank E V) L
    _ = {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard *
          ENNReal.ofReal ((d * i) ^ 𝔰.k)⁻¹ := by
      rw [sum_discWeightIfRowVanishes_eq_encard_mul, h_disc]
    _ ≤ ENNReal.ofReal (i * (S.N ^ numInfPlaces E) ^ l) * ENNReal.ofReal ((d * i) ^ 𝔰.k)⁻¹ := by
      gcongr
    _ = ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * (i * ((d * i) ^ 𝔰.k)⁻¹)) := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm (i : ℝ), mul_assoc]
    _ ≤ ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2) *
          ((d ^ (𝔰.k + 1))⁻¹ * (i : ℝ)⁻¹ ^ (finrank E V + μ))) := by
      grw [h_exponents, mul_assoc]
    _ = ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2)) *
          (ENNReal.ofReal (d ^ (𝔰.k + 1))⁻¹ * ENNReal.ofReal (i : ℝ)⁻¹ ^ (finrank E V + μ)) := by
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (inv_pos.2 hi_pos).le,
        ← ENNReal.ofReal_mul (p := (d ^ (𝔰.k + 1))⁻¹) (by positivity)]
    _ = ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2)) *
          (subspaceDiscWeight u l V * (i : ℝ≥0∞)⁻¹ ^ (finrank E V + μ)) := by
      rw [subspaceDiscWeight, ite_eq_left h_rank, ENNReal.ofReal_inv_of_pos hi_pos,
        ENNReal.ofReal_natCast]

/-- Let `u` be in the finite adelic unitary group `Gf E 𝔰.κ`, let `V` be a subspace of `E ^ 𝔰.κ`,
and let `Λ = saturatedLattice u.1.val_inv V` be the lattice of adelic points of `V` in `u Ô ^ 𝔰.κ`.
Here `𝔰.k = #𝔰.κ` is the size of the index set of the shape `𝔰`, and `𝔰.ϱ` is its number of
hyperbolic planes. The sum of `[Λ : M] ^ (-dim V - 2 𝔰.ϱ - 4)` over the sublattices `M` of finite
index in `Λ` is at most `2 ^ 𝔰.k`. The filling data `S : Filling E 𝔰` are used only for a bound on
the degree of `E` in terms of `𝔰.ϱ`. -/
lemma tsum_index_saturatedLattice_le (S : Filling E 𝔰) (u : Gf E 𝔰.κ) (V : Submodule E (𝔰.κ → E)) :
    ∑' M : {M : Submodule (Ô E) (𝔰.κ → 𝔸f E) // M ≤ saturatedLattice u.val.val_inv V ∧
        submoduleIndex M (saturatedLattice u.val.val_inv V) ≠ 0},
      (submoduleIndex M.val (saturatedLattice u.val.val_inv V) : ℝ≥0∞)⁻¹ ^
        (finrank E V + (2 * 𝔰.ϱ + 4)) ≤ 2 ^ 𝔰.k := by
  -- The sum is bounded by a power of the ideal zeta sum at `2 ϱ + 4`, which is at most `2`.
  have h_zeta_pow : idealZeta (Ô E) (2 * 𝔰.ϱ + 4) ^ (𝔰.ϱ + 1) ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 0) := by
    simpa only [zero_add] using idealZeta_intAdeles_pow_le 0 S.mul_finrank_le_pow
  have h_zeta : idealZeta (Ô E) (2 * 𝔰.ϱ + 4) ≤ 2 := le_two_of_pow_le_ofReal h_zeta_pow
  have h_rank : finrank E V ≤ 𝔰.k := V.finrank_le.trans_eq (finrank_fintype_fun_eq_card E)
  calc _ ≤ idealZeta (Ô E) (2 * 𝔰.ϱ + 4) ^ finrank E V :=
      (isLatticeOfRank_saturatedLattice u.1.val_inv V).tsum_submoduleIndex_inv_pow_le _
    _ ≤ 2 ^ finrank E V := by gcongr
    _ ≤ 2 ^ 𝔰.k := pow_le_pow_right₀ one_le_two h_rank

/-! ### The sum over the forms and the lattices in a unimodular lattice -/

/-- Let `S` be filling data over the CM field `E` with shape `𝔰`, and let `u` be in the finite
adelic unitary group `Gf E 𝔰.κ`. The set `S.LatticeStabilizerCoset` is the quotient of `stdLevel`,
the group of integral unitary matrices on `κ`, by its subgroup of matrices whose row `k₀` is
congruent to that of `1` modulo `S.piN`. Let `y φ` be an element of each such coset `φ`, and call
row `k₀` of `(y φ)⁻¹ u⁻¹` the form of `φ`. Let `r + l = k = #κ`. Take the sum of `(disc L) ^ (-k)`
over the pairs of a coset `φ` and a lattice `L` of rank `r` in `u Ô ^ κ` with discriminant at most
`H` on which the form of `φ` vanishes modulo `S.piN`. This sum is at most `(N ^ f) ^ l H ^ (2 ϱ + 6)
(200 f k rd) ^ (f (k + 1) l) 2 ^ k`. Here `N` is the prime of `S`, `H` is `discriminantBound`, `ϱ`
is the number of hyperbolic planes of `𝔰`, `f` is the number of infinite places and `rd` is the root
discriminant of `E`. -/
lemma sum_tsum_discWeightIfRowVanishes_le [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {r l : ℕ} (h_rank : r + l = 𝔰.k) :
    ∑ φ : S.LatticeStabilizerCoset, ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
        S.discWeightIfRowVanishes u (y φ) r L.val ≤
      ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2)) *
        (ENNReal.ofReal ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^
          (numInfPlaces E * (𝔰.k + 1) * l)) * 2 ^ 𝔰.k) := by
  -- Each `L` is a sublattice of finite index in the saturated lattice of some subspace `V`. Sort
  -- the `L` by `V`, and sum first over the sublattices and then over the subspaces.
  set C : ℝ≥0∞ :=
    ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2))
  let Sub (V : Submodule E (𝔰.κ → E)) : Type :=
    {M : Submodule (Ô E) (𝔰.κ → 𝔸f E) // M ≤ saturatedLattice u.1.val_inv V ∧
      submoduleIndex M (saturatedLattice u.1.val_inv V) ≠ 0}
  let w (V : Submodule E (𝔰.κ → E)) (M : Sub V) : ℝ≥0∞ :=
    (submoduleIndex M.1 (saturatedLattice u.1.val_inv V) : ℝ≥0∞)⁻¹ ^ (finrank E V + (2 * 𝔰.ϱ + 4))
  have h_span (L : S.BoundedDiscSublattice r (unimodularLattice u)) :
      ∃ (V : Submodule E (𝔰.κ → E)) (M : Sub V), M.1 = L.1 ∧
        ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L.1 ≤ C *
          (subspaceDiscWeight u l V * w V M) := by
    obtain ⟨V, h_sub, h_term⟩ := exists_sum_discWeightIfRowVanishes_le u hy h_rank (2 * 𝔰.ϱ + 4) L
    exact ⟨V, ⟨L.1, h_sub⟩, rfl, h_term⟩
  choose span M hM h_term using h_span
  let sort (L : S.BoundedDiscSublattice r (unimodularLattice u)) : Σ V : Submodule E (𝔰.κ → E),
    Sub V :=
    ⟨span L, M L⟩
  have h_sort : Function.Injective sort := by
    intro L L' h
    have h_eq : (sort L).snd.val = (sort L').snd.val := by rw [h]
    exact Subtype.ext (by rwa [← hM L, ← hM L'])
  calc _ = ∑' L : S.BoundedDiscSublattice r (unimodularLattice u), ∑ φ : S.LatticeStabilizerCoset,
          S.discWeightIfRowVanishes u (y φ) r L.1 :=
      (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm
    _ ≤ ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
          C * (subspaceDiscWeight u l (span L) * w (span L) (M L)) := ENNReal.tsum_le_tsum h_term
    _ ≤ ∑' p : Σ V : Submodule E (𝔰.κ → E), Sub V, C * (subspaceDiscWeight u l p.1 * w p.1 p.2) :=
      tsum_comp_le_tsum_of_injective h_sort fun p ↦ C * (subspaceDiscWeight u l p.1 * w p.1 p.2)
    _ = C * ∑' V : Submodule E (𝔰.κ → E), subspaceDiscWeight u l V * ∑' M : Sub V, w V M := by
      simp only [ENNReal.tsum_sigma', ENNReal.tsum_mul_left]
    _ ≤ C * ((∑' V : Submodule E (𝔰.κ → E), subspaceDiscWeight u l V) * 2 ^ 𝔰.k) := by
      rw [← ENNReal.tsum_mul_right]
      gcongr with V
      exact S.tsum_index_saturatedLattice_le u V
    _ ≤ _ := by
      gcongr
      -- The weight vanishes off the subspaces of codimension `l`.
      have h_support : Function.support (subspaceDiscWeight u l) ⊆
          {V : Submodule E (𝔰.κ → E) | finrank E V + l = Fintype.card 𝔰.κ} :=
        fun V hV ↦ of_not_not fun h_codim ↦ hV (ite_eq_right h_codim)
      have h_weight (V : {V : Submodule E (𝔰.κ → E) // finrank E V + l = Fintype.card 𝔰.κ}) :
          subspaceDiscWeight u l V.val = ENNReal.ofReal
            (sublatticeDiscriminant u.1.val_inv V.val ^ (𝔰.k + 1))⁻¹ :=
        ite_eq_left V.property
      rw [← tsum_subtype_eq_of_support_subset h_support]
      exact (tsum_congr h_weight).trans_le (tsum_sublatticeDiscriminant_inv_le u l)

end Forms

/-! ### The constants and the sum over all classes -/

omit [HasPrimitiveRoot5040 E] in
/-- The number `S.tailScale = b ^ (k f / 4)` is nonnegative, as the size parameter `b` is. Here
`k = |κ|` and `f` is the number of infinite places of `E`. -/
lemma tailScale_nonneg (S : Filling E 𝔰) [S.IsAdmissible] : 0 ≤ S.tailScale := by
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  rw [tailScale]
  positivity

/-- For every natural number `ϱ`, with `n = ϱ + 1`, the number `1 + n ^ 3 (2 ϱ + 6) + 1` is at
most `10 ^ 5 n ^ 9`. This bounds an exponent of the size parameter in
`pow_mul_discriminantBound_pow_le`. -/
lemma add_mul_succ_pow_three_le (ϱ : ℕ) :
    1 + (ϱ + 1) ^ 3 * (2 * ϱ + 4 + 2) + 1 ≤ 10 ^ 5 * (ϱ + 1) ^ 9 := by
  have h_one : 1 ≤ (ϱ + 1) ^ 9 := Nat.one_le_pow _ _ ϱ.succ_pos
  have h_linear : 2 * ϱ + 4 + 2 ≤ 6 * (ϱ + 1) := by lia
  have h_cube : (ϱ + 1) ^ 3 ≤ (ϱ + 1) ^ 8 := Nat.pow_le_pow_right ϱ.succ_pos (by norm_num)
  calc 1 + (ϱ + 1) ^ 3 * (2 * ϱ + 4 + 2) + 1
    _ ≤ (ϱ + 1) ^ 9 + (ϱ + 1) ^ 8 * (6 * (ϱ + 1)) + (ϱ + 1) ^ 9 := by gcongr
    _ = 8 * (ϱ + 1) ^ 9 := by ring
    _ ≤ 10 ^ 5 * (ϱ + 1) ^ 9 := Nat.mul_le_mul_right _ (by norm_num)

section

omit [HasPrimitiveRoot5040 E]

/-- Let `S` be filling data that satisfy the standing hypotheses `IsAdmissible`. The product
`b ^ f H ^ (2 ϱ + 6) 2 ^ k` is at most `tailScale = b ^ (k f / 4)`. Here `b` is the size parameter
of `S`, `k = #κ`, `f` is the number of infinite places of `E`, and
`H = discriminantBound = b ^ (n ^ 3 f)` with `n = ϱ + 1`. -/
lemma pow_mul_discriminantBound_pow_le (S : Filling E 𝔰) [S.IsAdmissible] :
    S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * 2 ^ 𝔰.k ≤ S.tailScale := by
  have hb : 2 ≤ S.b := by linarith [S.thousand_le_b]
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound := pow_nonneg (zero_le_two.trans hb) _
  have h_two : (2 : ℝ) ^ 𝔰.k ≤ S.b ^ numInfPlaces E :=
    (by gcongr : (2 : ℝ) ^ 𝔰.k ≤ S.b ^ 𝔰.k).trans (pow_le_pow_right₀ S.one_le_b S.k_le_f)
  have h_exponent : 1 + 𝔰.n ^ 3 * (2 * 𝔰.ϱ + 4 + 2) + 1 ≤ 10 ^ 5 * 𝔰.n ^ 9 :=
    add_mul_succ_pow_three_le 𝔰.ϱ
  calc S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * 2 ^ 𝔰.k
    _ ≤ S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * S.b ^ numInfPlaces E := by
      gcongr
    _ = S.b ^ ((1 + 𝔰.n ^ 3 * (2 * 𝔰.ϱ + 4 + 2) + 1) * numInfPlaces E) := by
      rw [discriminantBound]
      ring
    _ ≤ S.tailScale := pow_le_tailScale (Nat.mul_le_mul_right _ h_exponent)

/-- Let `S` be filling data that satisfy the standing hypotheses `IsAdmissible`, among them
`N ≤ b ^ (60 (ϱ + 1))`. The product `N ^ f (200 f k rd) ^ (f (k + 1))` is at most
`tailScale = b ^ (k f / 4)`. Here `N` is the prime and `b` the size parameter of `S`, `k = #κ`, `f`
is the number of infinite places and `rd` the root discriminant of `E`. -/
lemma pow_mul_mul_rootDiscr_pow_le_tailScale (S : Filling E 𝔰) [S.IsAdmissible] :
    S.N ^ numInfPlaces E *
      (200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1)) ≤
      S.tailScale := by
  -- Compare the thousandth powers, which are bounded by powers of `b`.
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have h_rd : 0 < rootDiscr E := rootDiscr_pos E
  have h_exponent : 60 * 𝔰.n * 1000 + (𝔰.k + 1) ≤ 250 * 𝔰.k := by
    have hk : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k := S.thousand_mul_le_k
    have hn : 𝔰.n = 𝔰.ϱ + 1 := rfl
    lia
  refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) S.tailScale_nonneg ?_
  set X : ℝ := 200 * (numInfPlaces E * 𝔰.k) * rootDiscr E
  have hX : 0 ≤ X := by positivity
  calc (S.N ^ numInfPlaces E * X ^ (numInfPlaces E * (𝔰.k + 1))) ^ 1000
    _ = (S.N ^ 1000 * (X ^ 1000) ^ (𝔰.k + 1)) ^ numInfPlaces E := by
      simp only [mul_pow, ← pow_mul]
      ring_nf
    _ ≤ ((S.b ^ (60 * 𝔰.n)) ^ 1000 * S.b ^ (𝔰.k + 1)) ^ numInfPlaces E := by
      gcongr
      exacts [IsAdmissible.N_le, S.mul_rootDiscr_pow_le]
    _ ≤ (S.b ^ (250 * 𝔰.k)) ^ numInfPlaces E := by
      rw [← pow_mul, ← pow_add]
      gcongr
      exact S.one_le_b
    _ = (S.b ^ (𝔰.k * numInfPlaces E)) ^ 250 := by ring
    _ = S.tailScale ^ 1000 := by rw [← tailScale_pow_four, ← pow_mul]

/-- Let `S` be filling data that satisfy the standing hypotheses `IsAdmissible`, among them
`N ≤ b ^ (60 (ϱ + 1))`. For every `l`, the constant `(N ^ f) ^ l H ^ (2 ϱ + 6) (200 f
k rd) ^ (f (k + 1) l) 2 ^ k` of `sum_tsum_discWeightIfRowVanishes_le` is at most
`tailScale ^ (l + 1) / b ^ f`. Here `N` is the prime and `b` the size parameter of `S`, `k = #κ`,
`f` is the number of infinite places and `rd` the root discriminant of `E`,
`H = discriminantBound = b ^ ((ϱ + 1) ^ 3 f)` and `tailScale = b ^ (k f / 4)`. -/
lemma mul_rootDiscr_pow_le_tailScale_pow_div (S : Filling E 𝔰) [S.IsAdmissible] (l : ℕ) :
    (S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) *
        ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1) * l) *
          2 ^ 𝔰.k) ≤
      S.tailScale ^ (l + 1) / S.b ^ numInfPlaces E := by
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have h_rd : 0 < rootDiscr E := rootDiscr_pos E
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound := pow_nonneg hb.le _
  have hτ : 0 ≤ S.tailScale := S.tailScale_nonneg
  rw [le_div_iff₀ (by positivity)]
  calc _ = S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * 2 ^ 𝔰.k *
        (S.N ^ numInfPlaces E *
          (200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1))) ^ l := by
        rw [pow_mul _ _ l]
        ring
    _ ≤ S.tailScale * S.tailScale ^ l := by
      gcongr
      · exact S.pow_mul_discriminantBound_pow_le
      · exact S.pow_mul_mul_rootDiscr_pow_le_tailScale
    _ = S.tailScale ^ (l + 1) := by ring

end

/-- **Lattices of given corank.** Let `S` be filling data, with prime `N = π π̄` and size parameter
`b`, that satisfy the standing hypotheses `IsAdmissible`; those used are the form of the level,
`N ≤ b ^ (60 (ϱ + 1))`, the lower bounds `1000 ≤ b` and `5 ≤ N`, and a lower bound for an index. Let
`k₀ = 𝔰.k₀` be the distinguished index in `κ` given by the shape `𝔰`, and let `r + l = k = #κ`. For
a class `c` in the double coset space `S.Classes` of `U(X₀)`, with chosen representative `g`, the
lattice `classLatticeX₀ c` consists of the adelic vectors `v` such that `g⁻¹ v` is integral with
entry `k₀` divisible by `π̄`. Take the sum of `(disc L) ^ (-k)` over all `c` and all lattices `L` of
rank `r` in that lattice with `disc L ≤ discriminantBound = b ^ ((ϱ + 1) ^ 3 f)`. This sum is at
most `tailScale ^ (l + 1)` times the number of classes divided by `N ^ (k f)`. -/
theorem sum_discriminant_inv_le_oai {S : Filling E 𝔰} [S.IsAdmissible] {r l : ℕ}
    (h_rank : r + l = 𝔰.k) :
    ∑ c : S.Classes, ∑' L : {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) // IsLatticeOfRank r L ∧
        L ≤ S.classLatticeX₀ c ∧ discriminant r L ≤ S.discriminantBound},
      ENNReal.ofReal (discriminant r L.val ^ 𝔰.k)⁻¹ ≤
      .ofReal (card S.Classes / S.N ^ (𝔰.k * numInfPlaces E) * S.tailScale ^ (l + 1)) := by
  -- The mean over the classes is a mean over `u` of the mean over the lattice stabilizer cosets
  -- `φ`, of which there are at least `(N ^ k / b) ^ f`.
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have hN : (0 : ℝ) < S.N := by linarith [S.five_le_N]
  have hτ : 0 ≤ S.tailScale := S.tailScale_nonneg
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound := pow_nonneg hb.le _
  have h_rd : 0 < rootDiscr E := rootDiscr_pos E
  have h_card : (S.N ^ 𝔰.k / S.b) ^ numInfPlaces E ≤ (Nat.card S.LatticeStabilizerCoset : ℝ) :=
    IsAdmissible.le_relIndex
  have h_card_pos : (0 : ℝ) < Nat.card S.LatticeStabilizerCoset := h_card.trans_lt' (by positivity)
  have : Fintype S.LatticeStabilizerCoset :=
    Subgroup.fintypeOfIndexNeZero (Nat.cast_pos.1 h_card_pos).ne'
  rw [mul_comm_div]
  refine sum_classes_le_of_sum_translates_le (fun φ : S.LatticeStabilizerCoset ↦ φ.out.1) _
    (by positivity) fun u ↦ ?_
  have h_rep : ∀ φ : S.LatticeStabilizerCoset, ∃ (η : U (stdSpace E 𝔰.κ).J) (y : stdLevel E 𝔰.κ),
      (y : S.LatticeStabilizerCoset) = φ ∧
        (⟦u * φ.out⟧ : S.Classes).out = (stdSpace E 𝔰.κ).embFin η * u * y :=
    exists_mk_out_eq_embFin_mul u
  choose η y hy h_out using h_rep
  calc ∑ φ : S.LatticeStabilizerCoset, ∑' L :
         S.BoundedDiscSublattice r (S.classLatticeX₀ ⟦u * φ.out⟧),
        ENNReal.ofReal (discriminant r L.1 ^ 𝔰.k)⁻¹
    _ ≤ ∑ φ : S.LatticeStabilizerCoset, ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
          S.discWeightIfRowVanishes u (y φ) r L.1 :=
      Finset.sum_le_sum fun φ _ ↦ tsum_discriminant_inv_le_of_out_eq (h_out φ) r
    _ ≤ ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) *
          ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1) * l) *
            2 ^ 𝔰.k)) := by
      refine (sum_tsum_discWeightIfRowVanishes_le u hy h_rank).trans_eq ?_
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow two_pos.le,
        ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (S.tailScale ^ (l + 1) / S.b ^ numInfPlaces E) :=
      ENNReal.ofReal_le_ofReal (S.mul_rootDiscr_pow_le_tailScale_pow_div l)
    _ = ENNReal.ofReal ((S.N ^ 𝔰.k / S.b) ^ numInfPlaces E *
          (S.tailScale ^ (l + 1) / S.N ^ (𝔰.k * numInfPlaces E))) := by
      congr 1
      rw [div_pow, ← pow_mul]
      field_simp
    _ ≤ ENNReal.ofReal
          (card S.LatticeStabilizerCoset *
            (S.tailScale ^ (l + 1) / S.N ^ (𝔰.k * numInfPlaces E))) := by
      grw [h_card, Nat.card_eq_fintype_card]

end CrudeLattices

end New.Filling

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Filling.sum_discriminant_inv_le_oai := @GRHReadable.New.Filling.sum_discriminant_inv_le_oai
