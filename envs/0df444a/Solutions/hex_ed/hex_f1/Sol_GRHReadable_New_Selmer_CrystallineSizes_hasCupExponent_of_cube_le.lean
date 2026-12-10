-- Prove2me | solution 1 for GRHReadable.New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:09:08.532561+00:00
-- url     : https://prove2.me/submissions/e78dfc20-6962-4a2c-b86e-82512357b66a

import Mathlib
import Definitions.hex_df.hex_80.Def_GRHReadableT167
import Theorems.hex_b2.hex_4b.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_SidePairing_isSafeMoveFst_of_neg_le_jumps
import Theorems.hex_eb.hex_ff.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_SidePairing_isSafeMoveFst_of_orders
import Theorems.hex_ee.hex_34.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_SidePairing_isSafeMoveSnd_of_killsCokernel
import Theorems.hex_b2.hex_63.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_SidePairing_isSafeMoveSnd_of_up
import Theorems.hex_79.hex_6a.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_SidePairing_isScaledCupCoboundary_of_stops
import Theorems.hex_bf.hex_f4.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_exists_isOperatorOfCost_and_mem_deepElements
import Theorems.hex_79.hex_b0.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_exists_z_pow_mem_liftIdeal
import Theorems.hex_66.hex_1a.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_killsCokernel_of_isKillingCut
import Theorems.hex_ce.hex_47.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_mem_liftIdeal_of_mul_eq_mul_smul_sub
import Theorems.hex_ff.hex_30.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_pointsOver_nonempty_of_killsCokernel
import Theorems.hex_e6.hex_85.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_pointsOver_nonempty_of_long_gap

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
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartDeRham
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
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
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- φ^l sends ω(i)⁻¹ to ω(j)⁻¹, where j is the image of i under the l-th power of i ↦ i^p. -/
lemma phi_pow_smul_letterTeich :
    φ ^ l • (k.letterTeich i⁻¹).val = k.letterTeich ((k.letterFrob ^ l) i)⁻¹ := by
  -- `φ ^ l` raises the Teichmüller lift `letterTeich i⁻¹` to the power `p ^ l`, as `letterFrob ^ l`
  -- does with `i`. We use `erw`, as `frobEnd` is `x ↦ x ^ p` only up to unfolding.
  erw [phi_pow_smul, k.letterFrob.coe_pow, pow_iterate, map_pow, k.S.coe_pow, Subtype.coe_mk,
    map_teichmuller]
  simp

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

/-- `φ ^ a • x` lies in the part at the letter i exactly when x lies in the part at `i.stepBack a`,
the letter whose `p ^ a`-th power is i. -/
lemma phi_pow_smul_mem_letterPart_iff :
    φ ^ a • x ∈ letterPart i ↔ x ∈ letterPart (i.stepBack a) := by
  have h_comm (y : L.Ambient) :
      φ ^ a • L.letterProj (i.stepBack a) y = L.letterProj i (φ ^ a • y) := by
    simpa using smul_letterProj (phi_pow_smul_letterTeich (l := a) (i := i.stepBack a)) y
  simp [mem_letterPart_iff_letterProj, ← h_comm, smul_left_cancel_iff]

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
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- If `x` has orders `c` at the letter `i`, `u` is a jump at the letter `i.stepBack a` and `μ`
is a form of type `u` at that letter, then `L.valueAt a μ x` lies in `hodgeFil (c a u)`. -/
lemma valueAt_mem_hodgeFil_of_mem_withOrders (hx : x ∈ L.withOrders i c)
    (hu : u ∈ L.jumpSet (i.stepBack a)) (hμ : μ ∈ L.formsOfType (i.stepBack a) u) :
    L.valueAt a μ x ∈ hodgeFil (c a u) :=
  (mem_withOrders_iff.1 hx).right.right a u hu μ hμ

/-- To raise orders it is enough to check the values where they go up. Let L be a lattice with
Galois action over the Kummer chart, and let i be a letter. Let x in `L.Ambient` = W(C^♭) ⊗ L have
orders c at i. This means three things. First, x lies in `L.kisinLocAinf`, the A_inf-span of the
Kisin module with all φ^a E inverted. Second, x lies in the part at i. Third,
`valueAt a μ x` = μ(φ^{−a}x) lies in t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
j = `i.stepBack a` and all forms μ of type u at j. Suppose μ(φ^{−a}x) lies in t^{c'(a,u)}B_dR^+ for
all such a, u and μ with c(a, u) < c'(a, u). Then x has orders c' at i. -/
lemma mem_withOrders_of_mem_hodgeFil {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_raise : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c a u < c' a u →
      ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c' a u)) :
    x ∈ L.withOrders i c' := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨h_span, h_letter, fun a u hu μ hμ ↦ ?_⟩
  obtain h_lt | h_ge := lt_or_ge (c a u) (c' a u)
  exacts [h_raise a u hu h_lt μ hμ, hodgeFil_anti h_ge (h_exp a u hu μ hμ)]

/-- An element with orders `c` also has all smaller orders `c'`; only the values at the
jumps are compared. -/
lemma mem_withOrders_of_le {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_le : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c' a u ≤ c a u) : x ∈ L.withOrders i c' :=
  mem_withOrders_of_mem_hodgeFil hx fun a u hu h_lt ↦ absurd h_lt (h_le a u hu).not_gt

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

/-- The map `E ^ h • φ` preserves the Kisin module `L.kisinModule`. Here `h = L.jumpBound` is the
least natural number with all Hodge–Tate jumps of `L` over `Γ'` in `[-h, h]`, and `k.frobEUnit 0` is
`E` as a unit of `W(C^♭)`. This is a part of `frame_theorem`. -/
lemma frobEUnit_pow_smul_phi_smul_mem_kisinModule {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule :=
  L.frame_theorem.frobEUnit_pow_smul_phi_smul_mem_kisinModule x hx

/-- Frobenius φ maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted, into itself. -/
lemma phi_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ • x ∈ L.kisinLoc := by
  refine kisinLoc_induction (C := fun y ↦ φ • y ∈ L.kisinLoc) hx (fun y hy ↦ ?_) fun a y _ ih ↦ ?_
  · rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := 0) (n := L.jumpBound), zpow_natCast]
    exact kisinModule_le_kisinLoc (frobEUnit_pow_smul_phi_smul_mem_kisinModule hy)
  · -- `φ (p_a • y) = p_(a+1) • φ y`, and `p_(a+1)` can be cancelled
    rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := a + 1) (n := 1)]
    simpa [val_frobE, pow_succ', mul_smul, frobGroup_smul_smul] using ih

/-- Every power φ^l of Frobenius maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted,
into itself. -/
lemma phi_pow_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ ^ l • x ∈ L.kisinLoc := by
  induction l with
  | zero => simpa using hx
  | succ l ih => simpa only [pow_succ', mul_smul] using phi_smul_mem_kisinLoc ih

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

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.Submodule _root_.DistribSMul _root_.algebraMap

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient}
  (Q : Submodule Ainf L.Ambient)

lemma improvedOrders_le {lo hi : ℕ → ℤ → ℤ} {u : ℤ} : improvedOrders lo hi a u ≤ hi a u :=
  min_le_left _ _

lemma min_pos_of_improvedOrders_pos {lo hi : ℕ → ℤ → ℤ} {u : ℤ}
    (h_pos : 0 < improvedOrders lo hi a u) : 0 < min (lo a u) (hi a u) := by
  grind

/-- If `y` in `B_dR` is fixed modulo `hodgeFil n` by the Galois group `k.galMonoid` of the chart,
then `y` is congruent modulo `hodgeFil n` to a constant in the fixed field of `Γ'`. -/
lemma exists_const_sub_mem_hodgeFil_of_smul_sub_mem {y : BdR}
    (h_fix : ∀ g : k.galMonoid, g • y - y ∈ hodgeFil n) :
    ∃ c : localFieldOf k.subgroup, y - c ∈ hodgeFil n :=
  BdR.exists_sub_mem_of_smul_sub_mem k.subgroup (hodgeFil n) fun γ ↦
    h_fix ⟨FrobGroup.inr γ.val, γ, rfl⟩

/-- Let `x` lie in `L.kisinLocAinf` and let `μ` be a `Γ'`-equivariant form. If the value
`valueAt a μ` on `g • x - x` lies in `hodgeFil n` for all `g` in `k.galMonoid`, then the value on
`x` is congruent modulo `hodgeFil n` to a constant in the fixed field of `Γ'`. -/
lemma exists_valueAt_sub_mem_hodgeFil {μ : L.Functional} (hx : x ∈ L.kisinLocAinf)
    (hμ : μ ∈ L.forms) (h_smul_sub : ∀ g : k.galMonoid, valueAt a μ (g • x - x) ∈ hodgeFil n) :
    ∃ c : localFieldOf k.subgroup, valueAt a μ x - c ∈ hodgeFil n :=
  exists_const_sub_mem_hodgeFil_of_smul_sub_mem fun g ↦ by
    simpa only [valueAt_smul_sub hx hμ] using h_smul_sub g

/-- The Galois group `k.galMonoid` of the chart fixes the image in `B_dR` of its fixed field
`localFieldOf k.subgroup`. -/
lemma galMonoid_smul_localFieldOf (c : localFieldOf k.subgroup) (g : k.galMonoid) :
    g • (c : BdR) = c := by
  obtain ⟨γ, hγ⟩ : ∃ γ : k.subgroup, FrobGroup.inr γ.val = g.val := g.prop
  have h_fix : toGp γ.val (c : PadicAlgCl p) = c := mem_localFieldOf.1 c.prop γ
  change g • ((c : PadicAlgCl p) : BdR) = ((c : PadicAlgCl p) : BdR)
  rw [galMonoid_smul_eq_toGp_smul hγ, BdR.smul_algebraMap_padicAlgCl, h_fix]

/-- Let `x` lie in `L.kisinLocAinf` and let `μ` be a `Γ'`-equivariant form. If the value
`valueAt a μ x` is congruent modulo `hodgeFil n` to a constant `c` in the fixed field of `Γ'`, then
the value on `g • x - x` lies in `hodgeFil n` for every `g` in `k.galMonoid`. -/
lemma valueAt_smul_sub_mem_hodgeFil_of_sub_const_mem {μ : L.Functional}
    {c : localFieldOf k.subgroup}
    (hx : x ∈ L.kisinLocAinf) (hμ : μ ∈ L.forms) (h_close : valueAt a μ x - c ∈ hodgeFil n)
    (g : k.galMonoid) : valueAt a μ (g • x - x) ∈ hodgeFil n := by
  -- `g` fixes `c`, so the value is `g • (v - c) - (v - c)` for `v = valueAt a μ x`.
  simpa only [valueAt_smul_sub hx hμ, smul_sub, galMonoid_smul_localFieldOf,
    sub_sub_sub_cancel_right] using sub_mem (galMonoid_smul_mem_hodgeFil g h_close) h_close

/-- Let `i` be a letter and let `x` lie in `L.kisinLocAinf`, the `A_inf`-span of the Kisin module
`L.kisinLoc` (all `φ^a E` inverted) in `W(C^♭) ⊗ L`, and in `L.letterPart i`. Then `x` is in
`invariantsMod (L.withOrders i o)`, that is, `g x - x` has orders `o` at `i` for every `g` in the
Galois group `Γ'` of the chart, if and only if the following holds for every `a`, every `u` in the
finite set `L.jumpSet j` of jumps at the letter `j = i.stepBack a` (the one with `j ^ p ^ a = i`)
and every form `μ` of type `u` at `j` (a linear map to `B_dR`, `Γ'`-equivariant on `1 ⊗ L`, sending
its projection to `j` into `hodgeFil (-u)`): the value `valueAt a μ x = μ (φ^{-a} x)` is congruent
modulo `hodgeFil (o a u) = t^(o a u)B_dR⁺` to a constant in the fixed field of `Γ'`. -/
lemma mem_invariantsMod_withOrders_iff {i : Letter} {x : L.Ambient} {o : ℕ → ℤ → ℤ}
    (h_span : x ∈ L.kisinLocAinf) (h_letter : x ∈ L.letterPart i) :
    x ∈ invariantsMod (L.withOrders i o) ↔
      ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), ∀ μ ∈ L.formsOfType (i.stepBack a) u,
        ∃ c : localFieldOf k.subgroup, valueAt a μ x - c ∈ hodgeFil (o a u) := by
  refine ⟨fun h_inv a u hu μ hμ ↦ ?_, fun h_const g ↦ mem_withOrders_iff.2
    ⟨sub_mem (galMonoid_smul_mem_kisinLocAinf h_span) h_span,
      sub_mem ((gal_smul_mem_letterPart g).2 h_letter) h_letter, fun a u hu μ hμ ↦ ?_⟩⟩
  · exact exists_valueAt_sub_mem_hodgeFil h_span hμ.1 fun g ↦
      valueAt_mem_hodgeFil_of_mem_withOrders (h_inv g) hu hμ
  · obtain ⟨c, h_close⟩ := h_const a u hu μ hμ
    exact valueAt_smul_sub_mem_hodgeFil_of_sub_const_mem h_span hμ.1 h_close g

/-- Let `i` be a letter and `x` an element of `L.Ambient = W(C^♭) ⊗ L` with orders `lo` at `i`: it
lies in `L.kisinLocAinf` and in the part at `i`, and for all natural numbers `a`, all jumps `u` at
the letter `i.stepBack a` and all forms `μ` of type `u` there, `μ (φ^{-a} x)` lies in
`t^(lo a u)B_dR⁺`. Let `x` be invariant modulo the elements with orders `hi`: `g • x - x` has orders
`hi` at `i` for all `g` in the Galois group `Γ'` of the chart. Then `x` has the orders
`improvedOrders lo hi`. -/
lemma mem_withOrders_improvedOrders {i : Letter} {x : L.Ambient} {lo hi : ℕ → ℤ → ℤ}
    (hx : x ∈ L.withOrders i lo) (h_inv : x ∈ invariantsMod (L.withOrders i hi)) :
    x ∈ L.withOrders i (improvedOrders lo hi) := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨h_span, h_letter, fun a u hu μ hμ ↦ ?_⟩
  -- The value is a constant `y` modulo `hodgeFil (hi a u)`.
  obtain ⟨y, h_close⟩ : ∃ y : localFieldOf k.subgroup, valueAt a μ x - y ∈ hodgeFil (hi a u) :=
    (mem_invariantsMod_withOrders_iff h_span h_letter).1 h_inv a u hu μ hμ
  -- The constant lies in the step `min (lo a u) (hi a u)`, so it is zero if both are positive.
  have h_min : (y : BdR) ∈ hodgeFil (min (lo a u) (hi a u)) :=
    (sub_mem_iff_right _ (hodgeFil_anti (min_le_left _ _) (h_exp a u hu μ hμ))).1
      (hodgeFil_anti (min_le_right _ _) h_close)
  have h_const : (y : BdR) ∈ hodgeFil (improvedOrders lo hi a u) :=
    coe_mem_hodgeFil_iff.2 fun h_pos ↦
      coe_mem_hodgeFil_iff.1 h_min (min_pos_of_improvedOrders_pos h_pos)
  exact (sub_mem_iff_left _ h_const).1 (hodgeFil_anti improvedOrders_le h_close)

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.HodgeExpansion
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponents of lattice elements in a Hodge basis and the length of one step on a line

Let `L` be a crystalline lattice over a Kummer chart `k` with prime `p` and residue degree
`f = k.f`. A letter is a unit of the field with `p ^ f` elements; it singles out some of the
embeddings of the coefficients into `ℂ_p`, and `i.stepBack a` is the letter `j` with `j^(p^a) = i`.
Take an element `x` of `L.kisinLocAinf` lying in the letter `i`. Then `x ∈ L.withOrders i c` says
the following: for every level `a : ℕ` and every form `μ` of a type `u ∈ L.jumpSet j` at the letter
`j = i.stepBack a`, the value `valueAt a μ x = μ (φ^(-a) x)` lies in `t^(c a u) B_dR⁺`. The file
shows how exponents behave under coordinates and Frobenius. It then shows that among sufficiently
many elements with given exponents some primitive `ℤ_[p]`-combination gains a step: it splits into
parts with raised exponents. The line `u` of a system `c` of exponents is the family `a ↦ c a u`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`: the standard exponents
  `New.Lift.KummerChart.stdOrders l` cut out, at the letter, the span
  `New.Lift.KummerChart.JumpLattice.frobKisinAinf l`, the image of `L.kisinAinf` under `φ^l`.
  On the line `u` these exponents are `0` below level `l` and `-u` from level `l` on.
* `New.Lift.KummerChart.JumpLattice.prod_frobEUnit_zpow_smul_mem_kisinLoc_and_withOrders_iff`:
  for a product `F` of integer powers of the `φ^a(E)`, the module `F` times the `S`-span of the
  image under `φ^l` of the Kisin module `L.kisinModule` is cut out in `L.kisinLoc`, at the letter,
  by the standard exponents raised by those of `F`.
* `New.Lift.KummerChart.JumpLattice.wittPairing_mem_withOrders`: exponents add under an
  equivariant bilinear map of lattices.
* `New.Lift.KummerChart.JumpLattice.raiseOrder`, `New.Lift.KummerChart.JumpLattice.raiseOrdersAt`:
  the system of exponents `o` with the single value `o a u`, or all values at the level `a`, raised
  by one.
* `New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup`: let the chart be
  unramified and the jump `u` of multiplicity at most `n` at the letter `b` steps before `l`. Let
  `o b u < o b v` on the lines `v < u` in `L.jumpSet (l.stepBack b)`. Then any `k.f * n + 1`
  elements of `L.kisinLoc` with exponents `o` at the letter `l` have a `ℤ_[p]`-combination with one
  coefficient `1` that is the sum of two elements of `L.kisinLoc`: one with all exponents at level
  `0` raised by one, and one with the exponent at level `b` on the line `u` raised by one.

Notions from other files:
* `JumpLattice O`: a finite free `O`-module `L` with a crystalline action and, for each letter `i`,
  a finite set `L.jumpSet i` that holds its jumps. `L.Ambient` is `W(C^♭) ⊗ L`, and `L.Functional`
  is the type of `A_inf`-linear maps `L.Ambient → B_dR`.
* `L.forms`, `L.formsOfType i u`: the functionals that are `Γ'`-equivariant on `1 ⊗ L`, and those
  among them that send the letter-`i` projection of `1 ⊗ L` into `t^(-u) B_dR⁺`.
* `L.ainfLattice` is the `A_inf`-span of `1 ⊗ L`. `L.kisinAinf` consists of the `x` in
  `A_inf[1/τ] ⊗ L` with `μ (φ^n x) ∈ B_dR⁺` for all forms `μ` and all `n ≥ 1`, and
  `L.kisinLocAinf` is its saturation by the elements `k.frobE a = φ^a(E)`.
* `saturateBy M P`: the elements that some member of the submonoid `M` multiplies into `P`.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` and `New.Congruences.Lifting.CupOrthogonalityBounds` for
related work. For sources see `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

namespace New.Lift.KummerChart.JumpLattice

/-! ## Standard exponents, Frobenius on exponents, and additivity of exponents -/

section HodgeExpansion

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Matrix _root_.Matrix

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}
  {L A C : JumpLattice O}

section StandardExponents

variable {l a : ℕ} {i : k.Letter} {n : ℤ} {μ : L.Functional} {c : ℕ → ℤ → ℤ}
  {x : L.Ambient} {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier}

/-- Let `μ` be a form. Let `x` lie in `L.kisinLocAinf`, that is, a product of elements `φ^j(E)`
multiplies it into `L.kisinAinf`, the module of the `z` in `A_inf[1/τ] ⊗ L` with `ν (φ^j z) ∈ B_dR⁺`
for all forms `ν` and all `j ≥ 1`. Then `μ (φ ^ (m + 1) • x)` lies in `hodgeFil 0 = B_dR⁺`. -/
lemma apply_phi_pow_succ_smul_mem_hodgeFil_zero (hμ : μ ∈ L.forms) (hx : x ∈ L.kisinLocAinf)
    (m : ℕ) : μ (φ ^ (m + 1) • x) ∈ hodgeFil 0 := by
  -- True on `L.kisinAinf` by definition; it remains to cancel a factor `k.frobE j`.
  refine saturateBy_induction hx (fun y ⟨_, hy_int⟩ ↦ hy_int m μ hμ) fun j y hy ↦ ?_
  -- Frobenius turns the factor into `k.frobE (m + 1 + j)`, which `k.frobE 0` does not divide.
  have h_not_dvd : ¬(k.frobE 0 : Ainf) ∣ k.frobE (m + 1 + j) := not_frobE_dvd_frobE_of_ne (by lia)
  have h_factor : φ ^ (m + 1) • (k.frobE j).val • y =
      (k.frobE (m + 1 + j)).val • φ ^ (m + 1) • y := by
    simp [val_frobE, pow_add, mul_smul, frobGroup_smul_smul]
  have h_mul : phiInvToBdR 0 (k.frobE (m + 1 + j)).val * μ (φ ^ (m + 1) • y) ∈ hodgeFil 0 := by
    rwa [h_factor, ← valueAt_zero, map_smulₛₗ, valueAt_zero] at hy
  exact (mul_mem_hodgeFil_iff_of_not_frobE_dvd h_not_dvd 1).1 (by rwa [zpow_one])

/-- Frobenius shifts exponents. If `x` has exponents `c` at `i.stepBack l`, then `φ ^ l • x` has the
following exponents at `i`: `0` at levels `a < l`, and `c (a - l)` at levels `a ≥ l`. -/
lemma phi_pow_smul_mem_withOrders (hx : x ∈ L.withOrders (i.stepBack l) c) :
    φ ^ l • x ∈ L.withOrders i (shiftedOrders l 0 c) := by
  obtain ⟨⟨hx_loc, hx_letter⟩, hx_value⟩ := hx
  refine ⟨⟨span_kisinLoc.le <| mapsTo_span (f := semilinearAct (φ ^ l))
    (fun _ ↦ phi_pow_smul_mem_kisinLoc) (span_kisinLoc.ge hx_loc),
    phi_pow_smul_mem_letterPart_iff.2 hx_letter⟩, fun a u hu μ hμ ↦ ?_⟩
  -- The value of φ^l x at level a is μ(φ^{l-a} x).
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, l = a + m + 1 ∨ a = l + m := ⟨max (l - a - 1) (a - l), by lia⟩
  · -- The value is μ(φ^{m+1} x), and the exponent is 0.
    simpa [valueAt, pow_add, mul_smul, Nat.lt_succ_iff] using
      apply_phi_pow_succ_smul_mem_hodgeFil_zero hμ.1 hx_loc m
  · -- The value is that of x at level m.
    rw [show i.stepBack (l + m) = (i.stepBack l).stepBack m by simp [pow_add]] at hu hμ
    simpa [valueAt, pow_add, mul_smul] using hx_value m u hu μ hμ

/-! ### The standard exponents -/

end StandardExponents

/-! ### Exponents add -/

end HodgeExpansion

/-!
## The length of one step on one line of exponents

`New.Lift.KummerChart.JumpLattice.withOrders l o` is the module of elements at the letter `l`
with exponent at least `o a v` at every level `a` on every line `v`.
-/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CupProductBound
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- The `l`-th power of Frobenius sends the constant of `c ∈ C` at the letter `i` to its constant at
the letter `σ^l(i) = i ^ (p ^ l)`, where σ is `k.letterFrob`. -/
lemma phi_pow_smul_constantAt {S : PairingSide O} {l : ℕ} {i : Letter}
    (c : S.paramLattice.Carrier) :
    φ ^ l • S.constantAt i c = S.constantAt ((k.letterFrob ^ l) i) c := by
  simp [constantAt, smul_letterProj phi_pow_smul_letterTeich]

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

/-- Let `S : PairingSide O` be a pairing side and `i` a letter. This lemma repeatedly lowers the
power of the coordinate `z = k.z` of the Kummer chart `k`. If `p ^ c * z ^ n` lies in
`S.liftIdeal r 0 i`, `m ≤ n` and `c + n + v_p(n!) ≤ κ + m + v_p(m!)`, then `p ^ κ * z ^ m` lies in
the same ideal. -/
lemma p_pow_mul_z_pow_mem_liftIdeal_of_le {S : PairingSide O} {r c κ m n : ℕ} {i : Letter}
    (h_exponent : m ≤ n) (h_mem : (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal r 0 i)
    (h_cost : c + n + padicValNat p n.factorial ≤ κ + m + padicValNat p m.factorial) :
    (p : Ainf) ^ κ * k.z.val ^ m ∈ S.liftIdeal r 0 i := by
  induction h_exponent generalizing c with
  | refl => exact mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _) h_mem
  | @step n _ ih =>
    -- The step costs `v_p(n + 1) + 1`, and `v_p((n + 1)!) = v_p(n + 1) + v_p(n!)`.
    have h_pred : (p : Ainf) ^ (c + padicValNat p (n + 1) + 1) * k.z.val ^ n ∈
        S.liftIdeal r 0 i :=
      p_pow_mul_z_pow_pred_mem_liftIdeal n.succ_pos h_mem
    rw [Nat.factorial_succ, padicValNat.mul n.add_one_ne_zero n.factorial_ne_zero] at h_cost
    exact ih h_pred (by omega)

/-- Let the Kummer chart `k` be unramified (`k.E = k.z + p` and `k.e = 1`) and `p ≥ 5`. If at every
letter `j` all elements of `S.jumpSet j`, the jump set of the lattice Y of `S`, are at most
`(p - 3) (s + t)`, then `p ^ s * k.E ^ t` kills the cokernel at the letter `i`: it multiplies the
constants at `i` into the image of the elements of the extension with the standard exponents of
level `0`. -/
lemma killsCokernel_of_isUnramified {S : PairingSide O} {i : Letter} (s t : ℕ)
    (h_jumps : ∀ j : Letter, ∀ u ∈ S.jumpSet j, u ≤ ↑((p - 3) * (s + t))) (h_unram : k.IsUnramified)
    (hp : 5 ≤ p) : S.KillsCokernel i s t := by
  -- All `p ^ (s + t - m) * z ^ m` lie in the ideal modulo `p ^ (s + t + 1)`. By Nakayama the
  -- modulus can be dropped, and `p ^ s * (z + p) ^ t` is a combination of these monomials.
  obtain ⟨b, hb_mem, hb_le⟩ : ∃ b : ℕ,
      (∀ i : Letter, k.z.1 ^ b ∈ S.liftIdeal (p ^ (s + t + 1)) 0 i) ∧
        (p - 1) * b ≤ k.e * ((p - 3) * (s + t) + (s + t)) :=
    exists_z_pow_mem_liftIdeal h_jumps (s + t)
  obtain ⟨hE : k.E = k.z + p, he : k.e = 1, -⟩ := h_unram
  -- Legendre's formula gives `(p - 1) v_p(b!) ≤ b`.
  have legendre : (p - 1) * padicValNat p b.factorial ≤ b :=
    (sub_one_mul_padicValNat_factorial b).trans_le (Nat.sub_le _ _)
  have val_le : b + padicValNat p b.factorial ≤ s + t := by
    refine Nat.le_of_mul_le_mul_left (c := p - 2) ?_ (by omega)
    calc (p - 2) * (b + padicValNat p b.factorial)
        ≤ (p - 2) * b + (p - 1) * padicValNat p b.factorial := by
          rw [mul_add]
          gcongr
          omega
      _ ≤ (p - 2) * b + b := by gcongr
      _ = (p - 1) * b := by rw [← Nat.succ_mul, show (p - 2).succ = p - 1 by omega]
      _ ≤ (p - 3) * (s + t) + (s + t) := by simpa [he] using hb_le
      _ = (p - 2) * (s + t) := by rw [← Nat.succ_mul, show (p - 3).succ = p - 2 by omega]
  -- Lowering `z ^ max b m` to `z ^ m` costs `b + v_p(b!) - (m + v_p(m!)) ≤ s + t - m` if `m < b`.
  have monomial_mem (m : ℕ) :
      p ^ (s + t - m) * k.z.1 ^ m ∈ S.liftIdeal (p ^ (s + t + 1)) 0 i := by
    have h_max : p ^ 0 * k.z.1 ^ max b m ∈ S.liftIdeal (p ^ (s + t + 1)) 0 i :=
      mem_of_dvd _ (by simp [pow_dvd_pow]) (hb_mem i)
    have h_cost : 0 + max b m + padicValNat p (max b m).factorial ≤
        s + t - m + m + padicValNat p m.factorial := by
      rcases max_cases b m with ⟨h_max_eq, -⟩ | ⟨h_max_eq, -⟩ <;> rw [h_max_eq] <;> omega
    exact p_pow_mul_z_pow_mem_liftIdeal_of_le (le_max_right b m) h_max h_cost
  apply liftIdeal_le_of_p_pow_mem (c := s + t) (by simpa using monomial_mem 0)
  suffices h_sum : ∑ m ∈ Finset.range (t + 1), p ^ s * (k.z.1 ^ m * p ^ (t - m) * t.choose m) ∈
      S.liftIdeal (p ^ (s + t + 1)) 0 i by
    simpa [hE, add_pow, Finset.mul_sum] using h_sum
  refine sum_mem fun m _ ↦ mem_of_dvd _ ?_ (monomial_mem m)
  grw [add_tsub_le_assoc]
  exact ⟨t.choose m, by ring⟩

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SidePoints
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Lift.Pairing end GRHReadable.New.Lift.Pairing
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Jump windows, the gap condition and points of the sides of a Kummer chart

This file defines windows of integers in which the jumps of lattices in a Kummer chart are required
to lie. It defines the gap condition that `p` divides no non-zero integer near 0, `b` or `-b`, and
it bounds sums of `p`-adic valuations over two windows. For one side it defines deep elements of
the extension, operators of a given cost and points of the extension over constants, and moves
points by Frobenius. It also defines pairings of sides and the standard points, stops and rule
bound used by the walk.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.pointsOver`: points of the extension over `p ^ e c`, with
  orders and a depth.
* `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_killsCokernel`,
  `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_costs`: points exist, and their depth can
  be raised at a cost in powers of `p`.

Notions from other files:
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart, that is, the multiplicative group of
  the field with p^f elements in O^♭.
* `New.Lift.KummerChart.PairingSide`: lattices Y and C with an O-linear map `cocycleMap` from C to
  the crystalline cocycles of Y, and for each letter a finite set of jumps that contains 0.
* `New.Lift.Pairing`: a pairing of Y and L modulo p^m, that is, an O-linear ψ: Y ⊗ L → O(1) with
  gψ − ψ = p^m c(g) for a crystalline cocycle c, and a Z_p-linear f: O → Z_p.
* `New.Lift.Pairing.IsSafe`: the pair (w, y) is safe for κ if p^κ times the pairing of the first
  components of w and y lies in the image of W(𝔪^♭).

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work.
-/

noncomputable section

/-! ## Low and far windows of jumps, the gap condition, valuation sums -/

section Windows

open _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int

namespace New.Lift

/-- Among the integers within `n` of `c` at most `2 n / q + 1` are multiples of `q`. -/
lemma card_filter_dvd_Icc_le (c : ℤ) (n : ℕ) {q : ℕ} (hq : 0 < q) :
    #{k ∈ Icc (c - n) (c + n) | (q : ℤ) ∣ k} ≤ 2 * n / q + 1 := by
  -- The map `k ↦ ⌊(k - (c - n)) / q⌋` is injective on the multiples, with values in `[0, 2 n / q]`.
  have hq_pos : (0 : ℤ) < q := natCast_pos.2 hq
  have h_card : #(Icc (0 : ℤ) (2 * n / q : ℕ)) = 2 * n / q + 1 := by
    rw [Int.card_Icc, sub_zero]
    norm_cast
  rw [← h_card]
  refine card_le_card_of_injOn (fun k ↦ (k - (c - n)) / q) ?_ ?_
  · intro k hk
    obtain ⟨h_lower, h_upper⟩ := mem_Icc.1 (mem_filter.1 hk).1
    refine mem_coe.2 (mem_Icc.2 ⟨ediv_nonneg (by omega) hq_pos.le, ?_⟩)
    exact_mod_cast Int.ediv_le_ediv hq_pos (by omega : k - (c - n) ≤ 2 * n)
  · intro k hk l hl h_eq
    obtain ⟨-, x, rfl⟩ := mem_filter.1 hk
    obtain ⟨-, y, rfl⟩ := mem_filter.1 hl
    simp only [sub_eq_neg_add _ (c - n), add_mul_ediv_left _ _ hq_pos.ne', add_right_inj] at h_eq
    rw [h_eq]

/-- Let `p` be prime, `n ≤ p m` and `|c| + n ≤ H`. The valuations `v_p(k)` of the integers `k`
within `n` of `c` add up to at most `4 m + ⌊log_p H⌋`, with `v_p(0) = 0`. -/
lemma sum_padicValInt_Icc_le {n p m H : ℕ} {c : ℤ} (hp : p.Prime) (hn : n ≤ p * m)
    (hH : |c| + n ≤ H) : ∑ k ∈ Icc (c - n) (c + n), padicValInt p k ≤ 4 * m + p.log H := by
  -- The valuation of `k` is at most the number of `i < log_p H` with `p ^ (i + 1) ∣ k`. For each
  -- `i`, count the multiples of `p ^ (i + 1)` in the interval.
  have : Fact p.Prime := ⟨hp⟩
  have h_val (k : ℤ) (hk : k ∈ Icc (c - n) (c + n)) :
      padicValInt p k ≤ #{i ∈ range (p.log H) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} := by
    have hk_le : k.natAbs ≤ H := by grind
    have h_log : padicValInt p k ≤ p.log H :=
      (padicValNat_le_nat_log _).trans (Nat.log_mono_right hk_le)
    refine (card_range _).ge.trans (card_le_card fun i hi ↦ mem_filter.2 ⟨?_, ?_⟩)
    · exact mem_range.2 ((mem_range.1 hi).trans_le h_log)
    · exact_mod_cast (padicValInt_dvd_iff _ _).2 (.inr (mem_range.1 hi))
  have h_count (i : ℕ) :
      #{k ∈ Icc (c - n) (c + n) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} ≤ 2 * m / p ^ i + 1 := by
    refine (card_filter_dvd_Icc_le c n (pow_pos hp.pos _)).trans (Nat.add_le_add_right ?_ 1)
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (Nat.div_le_of_le_mul (by linarith))
  have h_geom : ∑ i ∈ range (p.log H), 2 * m / p ^ i ≤ 4 * m := by
    have hp_le : p ≤ 2 * (p - 1) := by grind [hp.two_le]
    refine (Nat.geom_sum_le hp.two_le _ _).trans (Nat.div_le_of_le_mul ?_)
    linarith [Nat.mul_le_mul_left (2 * m) hp_le]
  calc
    _ ≤ ∑ k ∈ Icc (c - n) (c + n), #{i ∈ range (p.log H) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} :=
        sum_le_sum h_val
    _ = ∑ i ∈ range (p.log H), #{k ∈ Icc (c - n) (c + n) | ((p ^ (i + 1) : ℕ) : ℤ) ∣ k} := by
        simpa only [card_filter] using sum_comm
    _ ≤ ∑ i ∈ range (p.log H), (2 * m / p ^ i + 1) := sum_le_sum fun i _ ↦ h_count i
    _ ≤ 4 * m + p.log H := by simpa [sum_add_distrib] using h_geom

/-- Let `p` be prime, `n ≤ p m` and `|c| + n ≤ H`. The sum of `v_p(k) + d` over the integers `k`
within `n` of `0` or of `c` is at most `8 m + 2 ⌊log_p H⌋ + (4 n + 2) d`. -/
lemma sum_twoWindows_le {n p d : ℕ} {c : ℤ} (hp : p.Prime) (m H : ℕ) (hn : n ≤ p * m)
    (hH : |c| + n ≤ H) :
    ∑ k ∈ twoWindows n c, (padicValInt p k + d) ≤ 8 * m + 2 * p.log H + (4 * n + 2) * d := by
  have h_zero : ∑ k ∈ Icc (-n : ℤ) n, padicValInt p k ≤ 4 * m + p.log H := by
    simpa using sum_padicValInt_Icc_le (c := 0) hp hn (by grw [← hH, abs_zero, ← abs_nonneg c])
  have h_val : ∑ k ∈ twoWindows n c, padicValInt p k ≤ 8 * m + 2 * p.log H := by
    grw [le_of_add_le_left sum_union_inter.le, h_zero, sum_padicValInt_Icc_le hp hn hH]
    omega
  have h_card : #(twoWindows n c) ≤ 4 * n + 2 := by
    grw [card_union_le, card_Icc, card_Icc]
    omega
  grw [sum_add_distrib, sum_const, smul_eq_mul, h_val, h_card]

end New.Lift

end Windows

/-!
## Points of a side and safe-move criteria for pairings

A side `S` (`New.Lift.KummerChart.PairingSide`) is a lattice `Y` with crystalline cocycles indexed
by a lattice `C`. These cocycles define the extension `S.extensionLattice` of the trivial lattice
`S.trivialLattice` by `S.kerLattice` (that is, `Y`). All of these are taken over `W(C^♭)` and cut
into letters `i`.

`L.withOrders i o` holds the elements at the letter `i` with orders at least `o a u` (`a` stands for
the prime `φ ^ a E`, `u` is a jump), `i.stepBack a` is the letter `a` steps before `i`, `k.zTauUnit`
is `z τ`, and `k.galMonoid` is the group `Γ'` of the chart.

The invariant forms `L.forms` are the `Ainf`-linear maps `μ` from `W(C^♭) ⊗ L` to `BdR` that are
`Γ'`-equivariant on `1 ⊗ L`. Such a form has type `u` at a letter if it sends the part of `1 ⊗ L` at
that letter into `hodgeFil (-u)`, where `hodgeFil n` is `tⁿ B_dR⁺`.
-/

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Lift.Pairing _root_.Equiv _root_.Fintype _root_.LinearMap _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : k.Coeffs}

/-- A gap in the jumps is a gap in the pole orders. Let `L` be a lattice with a Galois action and
with a finite set `L.jumpSet i` of integers, its jumps, at each letter `i` of the chart `k`. Let `x`
in `W(C^♭) ⊗ L` have a pole of order at most `t` at `E`. Let `x` be fixed by `Γ'` modulo the vectors
without pole, which have orders `raisedOrdersAtZero 0`. If `0 ≤ h₀` and no jump at `i` lies in
`[-t, -h₀)`, then the pole of `x` has order at most `h₀`. -/
lemma JumpLattice.mem_withOrders_raisedOrdersAtZero_of_gap {L : k.JumpLattice O}
    {i : k.Letter} {x : L.Ambient} {t h₀ : ℤ} (h₀_nonneg : 0 ≤ h₀)
    (h_gap : ∀ u ∈ L.jumpSet i, -t ≤ u → -h₀ ≤ u)
      (hx : x ∈ L.withOrders i (raisedOrdersAtZero (-t)))
    (h_deep : x ∈ invariantsMod (L.withOrders i (raisedOrdersAtZero 0))) :
    x ∈ L.withOrders i (raisedOrdersAtZero (-h₀)) := by
  -- At `E` a line of jump `u < -t` has the positive order `-t - u`, which improves to `-u`; a line
  -- of jump `u ≥ -h₀` has the order `min (-u) 0`. Away from `E` all orders are `-u`.
  refine mem_withOrders_of_le (mem_withOrders_improvedOrders hx h_deep) fun a u hu ↦ ?_
  have h_out : a = 0 → u < -t ∨ -h₀ ≤ u := by
    rintro rfl
    exact (lt_or_ge u (-t)).imp_right (h_gap u hu)
  simp only [improvedOrders, raisedOrdersAtZero]
  omega

namespace PairingSide

variable {S S' : PairingSide O} {c : S.paramLattice} {i : k.Letter}

section Points

variable {c' : S'.paramLattice} {l κ s e e' : ℕ} {o o' o₁ o₂ o₃ : ℕ → ℤ → ℤ}
  {x w : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}

/-- Let `x` lie over a constant at the letter `i` and be deep for `o`. An operator of cost `e` sends
`x` into every submodule `M` that holds `x` and the points over `0` with orders `o`. -/
lemma IsOperatorOfCost.apply_mem_of_kerWithOrders_le
    {A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc}
    {M : Submodule ℤ_[p] S.extensionLattice.kisinLoc} {x : S.extensionLattice.kisinLoc}
    (hA : S.IsOperatorOfCost e A) (h_ker_le : locKisinPart (S.kerWithOrders i o) ≤ M)
    (hx_mem : x ∈ M) (hx_deep : x ∈ S.deepElements i o) : A x ∈ M := by
  exact (sub_mem_iff_left M (nsmul_mem hx_mem (p ^ e))).1 (h_ker_le (hA hx_deep))

/-! ### Strictness of the inclusion, and points of one side -/

/-- Let `S.pointsOver c i e orders depth` be the points of the extension of the side `S` that
project to `p ^ e` times the component of `1 ⊗ c` at the letter `i`, have the given orders, and are
fixed by `Γ'` modulo the vectors with orders `depth`. Let `x` be such a point. If `I` contains the
steps `(a, n)` from `depth` to `depth'` at all jumps `u` at the letter `a` steps before `i`, and
`e'` is at least `e` plus their costs `cost a n = v_p(n) + k.differentBound + 3 a`, then there is a
point over `p ^ e' • c` with depth `depth'` and orders `improvedOrders orders depth'`. -/
lemma pointsOver_nonempty_of_costs {e e' : ℕ} {depth depth' orders : ℕ → ℤ → ℤ}
    {x : S.extensionLattice.Ambient} (hx : x ∈ S.pointsOver c i e orders depth)
    (I : Finset ((_ : ℕ) × ℤ))
    (cover : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ n : ℤ,
      depth a u ≤ n → n < depth' a u → ⟨a, n⟩ ∈ I)
    (h_cost : e + ∑ q ∈ I, cost q.1 q.2 ≤ e') :
    (S.pointsOver c i e' (improvedOrders orders depth') depth').Nonempty := by
  -- Apply the operator `A` of `exists_isOperatorOfCost_and_mem_deepElements` to `y = p ^ s • x`,
  -- where `s` is the slack in `h_cost`.
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, e + ∑ q ∈ I, cost q.1 q.2 + s = e' := h_cost.dest
  obtain ⟨A, A_cost, A_deep⟩ := S.exists_isOperatorOfCost_and_mem_deepElements I
  obtain ⟨x_mem, pr_x, x_exp, x_deep⟩ := hx
  let y : S.extensionLattice.kisinLoc := p ^ s • ⟨x, x_mem⟩
  have y_deep {d : ℕ → ℤ → ℤ} (deep : x ∈ invariantsMod (S.extensionLattice.withOrders i d)) :
      y ∈ S.deepElements i d :=
    smul_of_tower_mem _ _ ⟨⟨p ^ e • c, by simp [pr_x]⟩, deep⟩
  have y_own : y ∈ S.deepElements i orders := y_deep (smul_sub_mem_withOrders x_exp)
  obtain ⟨-, deep⟩ : A y ∈ S.deepElements i depth' := A_deep (y_deep x_deep) depth' cover
  -- `A` keeps `orders`, as `y` is deep for them; the new depth then improves them
  have exp : A y ∈ locKisinPart (S.extensionLattice.withOrders i orders) :=
    A_cost.apply_mem_of_kerWithOrders_le (fun _ ⟨h_exp, _⟩ ↦ h_exp) (nsmul_mem x_exp _) y_own
  refine ⟨A y, (A y).2, ?_, mem_withOrders_improvedOrders exp deep, deep⟩
  -- `A y` and `p ^ (∑ q ∈ I, cost q.1 q.2) • y` lie over the same constant
  calc S.projTrivial.wittMap (A y).1
      = S.projTrivial.wittMap (p ^ (∑ q ∈ I, cost q.1 q.2) • y).1 :=
        sub_mem_ker_iff.1 (A_cost y_own).2
    _ = p ^ (∑ q ∈ I, cost q.1 q.2) • p ^ s • p ^ e • S.constantAt i c := by simp [y, pr_x]
    _ = p ^ (e + ∑ q ∈ I, cost q.1 q.2 + s) • S.constantAt i c := by module

/-- Let `x` lie in `S.pointsOver c i e o₁ o`: it lies over `p ^ e` times the constant of `c` at the
letter `i`, with orders `o₁`, and is fixed by `Γ'` modulo orders `o`. Then for `g` in `k.galMonoid`
the element `(g • x - x) / (z τ)` (`k.zTauUnit⁻¹ • (g • x - x)`) lies in `S.kerWithOrders i o`. -/
lemma zTauUnit_inv_smul_sub_mem_kerWithOrders (hx : x ∈ S.pointsOver c i e o₁ o) (g : k.galMonoid) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ S.kerWithOrders i o := by
  obtain ⟨x_mem, pr_x, -, x_deep⟩ := hx
  refine ⟨JumpLattice.zTauUnit_inv_smul_sub_mem_withOrders x_mem (x_deep g), ?_⟩
  simp [k.galMonoid.smul_def, pr_x, smul_comm, constantAt, gal_smul_letterProj]

/-- Two points `x` and `w` over the same constant, with orders `o₁` and `o₂`, differ by a vector
over `0` with orders `o₁ ⊓ o₂`. -/
lemma sub_mem_kerWithOrders_of_pointsOver (hx : x ∈ S.pointsOver c i e o₁ o)
    (hw : w ∈ S.pointsOver c i e o₂ o₃) : w - x ∈ S.kerWithOrders i (o₁ ⊓ o₂) := by
  obtain ⟨-, pr_x, x_exp, -⟩ := hx
  obtain ⟨-, pr_w, w_exp, -⟩ := hw
  exact ⟨sub_mem (mem_withOrders_of_le w_exp (by simp))
    (mem_withOrders_of_le x_exp (by simp)), by simp [pr_w, pr_x]⟩

/-- Let `φ` be the Frobenius and `S.pointsOver c j e o o'` the points over `p ^ e` times the
constant of `c` at the letter `j` with orders `o` that are fixed by `Γ'` modulo orders `o'` (the
depth). The power `φ ^ l` moves such a point at the letter `i.stepBack l`, `l` steps before `i`, to
a point at `i` over the same constant, with orders `shiftedOrders l 0 o` and depth
`shiftedOrders l 1 o'`. -/
lemma phi_pow_smul_mem_pointsOver (hw : w ∈ S.pointsOver c (i.stepBack l) e o o') :
    φ ^ l • w ∈ S.pointsOver c i e (shiftedOrders l 0 o) (shiftedOrders l 1 o') := by
  have ⟨w_mem, pr_w, w_exp, _⟩ := hw
  refine ⟨phi_pow_smul_mem_kisinLoc w_mem, ?_, phi_pow_smul_mem_withOrders w_exp, fun g ↦ ?_⟩
  · simp [pr_w, smul_comm, phi_pow_smul_constantAt, Perm.coe_inv]
  -- `g • w - w` is divisible by `k.zTau`, and `φ ^ l • k.zTau` vanishes at the levels `a < l`,
  -- which raises the order there from `0` to `1`
  have quot : φ ^ l • k.zTauUnit⁻¹ • (g • w - w) ∈
      S.extensionLattice.withOrders i (shiftedOrders l 0 o') :=
    phi_pow_smul_mem_withOrders (zTauUnit_inv_smul_sub_mem_kerWithOrders hw g).1
  have factor : g • φ ^ l • w - φ ^ l • w =
      (φ ^ l • k.zTau) • φ ^ l • k.zTauUnit⁻¹ • (g • w - w) := by
    simp [← frobGroup_smul_smul, ← zTauUnit_smul, smul_sub, smul_phi_pow_comm]
  rw [factor]
  refine mem_withOrders_of_mem_hodgeFil (smul_mem _ _ quot) fun a u hu h_lt μ hμ ↦ ?_
  -- the order to reach differs from the order of the quotient only at the levels below `l`
  have ha : a < l := by lia
  have h_zTau : phiInvToBdR a (φ ^ l • k.zTau) ∈ hodgeFil 1 := by
    rw [phiInvToBdR_mem_hodgeFil_one_iff, zTau, smul_mul']
    exact (frobE_dvd_phi_pow_tau ha).mul_right _
  simpa [ha] using mul_mem_hodgeFil h_zTau (quot.2 a u hu μ hμ)

end Points

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SafeMoves
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Lift.Pairing end GRHReadable.New.Lift.Pairing
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Safe moves and the walk for pairings of sides of a Kummer chart

This file concerns two sides of a Kummer chart with a pairing `P` modulo `p ^ m`. From numerical
conditions on orders it derives safe moves. It then walks along Frobenius orbits to derive the
condition `New.Lift.Pairing.IsScaledCupCoboundary`. It shows that at plain cuts deep enough standard
points are stops, and it sorts jumps in the windows into sides that are down or up.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.SidePairing.isSafe_of_orders`: for `w`, `y` over `0`, the
  pairs `(z τ w, y)` and `(w, z τ y)` are safe (`New.Lift.Pairing.IsSafe`) if the orders of `w`, `y`
  and a point of the Tate dual side `New.Lift.Pairing.tateDualSide` add up to a positive number.
* `New.Lift.KummerChart.PairingSide.SidePairing.isSafeMoveFst_of_killsCokernel`,
  `New.Lift.KummerChart.PairingSide.SidePairing.isSafeMoveSnd_of_killsCokernel`: the rule. A move is
  safe if a power of `p` times a power of `E` kills the cokernel of the Tate dual side and the
  orders of the move and the depth of the point at rest add up to at least `ruleBound`.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops`: the walk. Standard
  points at the cuts are carried along by Frobenius; at each cut one side moves to a stop, rests
  there while the other side moves, and goes on to its own point.
* `New.Lift.KummerChart.PairingSide.SidePairing.exists_mem_stopPoints_isSafeMoveSnd`,
  `New.Lift.KummerChart.PairingSide.SidePairing.exists_mem_stopPoints_isSafeMoveFst`: at a plain
  cut, where one side is down and the other is up, a deep enough standard point is a stop.

Notions from other files:
* `New.Lift.KummerChart.PairingSide`: lattices Y and C with an O-linear map `cocycleMap` from C to
  the crystalline cocycles of Y, and for each letter a finite set of jumps that contains 0.
* `New.Lift.Pairing`: a pairing of Y and L modulo p^m, that is, an O-linear ψ: Y ⊗ L → O(1) with
  gψ − ψ = p^m c(g) for a crystalline cocycle c, and a Z_p-linear f: O → Z_p.
* `New.Lift.KummerChart.PairingSide.pointsOver`: points of the extension over `p ^ e c`, with
  exponents and a depth.
* `New.Lift.KummerChart.PairingSide.stopPoints`: the points over `p ^ e c` with the exponents
  `stopOrders η l` of a stop, where one side rests while the other side moves.
* `New.Lift.KummerChart.PairingSide.ruleBound`: the least sum of the orders of a move and the depth
  of the point at rest that the rule for `l` allows.

## Relation to the literature

Explicit powers of p and of the Eisenstein polynomial kill cokernels of Kisin modules on crystalline
extensions, and Galois operators buy divisibility at known cost. A walk along Frobenius orbits makes
cup products of crystalline classes vanish up to powers of p, and these tools bound the loss above p
in the Selmer bound. Zero cokernel for weights of one sign, cup products via Ext and torsion bounds
by Sen operators are known in the literature. Related work: Čoupek–Gazaki–Marmora, Exactness
property of Breuil–Kisin functors and Bloch–Kato Selmer groups, 2026; Gao–Liu, Integral Sen theory
and integral Hodge filtration, 2024; Chang–Diamond, Extensions of rank one (φ,Γ)-modules and
crystalline representations, 2011.

The file `New.Congruences.Lifting.CutExponentBounds` applies the walk to two choices of cuts.
-/

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Lift.Pairing _root_.Equiv _root_.Fintype _root_.LinearMap _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : k.Coeffs}

namespace PairingSide

variable {S S' : PairingSide O} {c : S.paramLattice} {i : k.Letter}

/-- A point over `p ^ e c` with orders `o₁` and depth `d₁` has also the orders `o₂` and the depth
`d₂` if, at all jumps, `o₂` is at most `o₁` and `d₂` is at most `d₁`. -/
lemma mem_pointsOver_of_le {e : ℕ} {o₁ o₂ d₁ d₂ : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e o₁ d₁)
    (h_exponent : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), o₂ a u ≤ o₁ a u)
    (h_depth : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), d₂ a u ≤ d₁ a u) :
    x ∈ S.pointsOver c i e o₂ d₂ := by
  obtain ⟨x_mem, x_over, x_exp, x_deep⟩ := hx
  exact ⟨x_mem, x_over, mem_withOrders_of_le x_exp h_exponent,
    fun g ↦ mem_withOrders_of_le (x_deep g) h_depth⟩

/-- Let `x` lie in `S.pointsOver c i e o d`: a point over `p ^ e` times the constant of `c` at the
letter `i`, with orders `o` and depth `d`. Suppose that at all jumps `u` in `S.jumpSet` at the
letters `a` steps before `i`, `o` is at least `raisedOrdersAtZero (-t)`, and `d` is at least
`raisedOrdersAtZero 0`. The first bound means a pole of order at most `t` at `E`, the Eisenstein
polynomial of the chart: `-u`, lowered by `t` at `a = 0`. If `0 ≤ h₀` and no jump at `i` lies in
`[-t, -h₀)`, then `x` has orders `raisedOrdersAtZero (-h₀)`, a pole of order at most `h₀` at `E`,
with the same depth. -/
lemma mem_pointsOver_raisedOrdersAtZero_of_gap {e : ℕ} {t h₀ : ℤ} {o d : ℕ → ℤ → ℤ}
    {x : S.extensionLattice.Ambient} (hx : x ∈ S.pointsOver c i e o d) (h₀_nonneg : 0 ≤ h₀)
    (h_gap : ∀ u ∈ S.jumpSet i, -t ≤ u → -h₀ ≤ u)
    (h_pole : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), raisedOrdersAtZero (-t) a u ≤ o a u)
    (h_depth : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), raisedOrdersAtZero 0 a u ≤ d a u) :
    x ∈ S.pointsOver c i e (raisedOrdersAtZero (-h₀)) d := by
  obtain ⟨-, -, x_pole, x_deep⟩ : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-t))
    (raisedOrdersAtZero 0) :=
    mem_pointsOver_of_le hx h_pole h_depth
  obtain ⟨x_mem, x_over, -, x_depth⟩ := hx
  exact ⟨x_mem, x_over, mem_withOrders_raisedOrdersAtZero_of_gap h₀_nonneg h_gap x_pole x_deep,
    x_depth⟩

/-- A point over `p ^ e c` whose exponents are at least the exponents `stopOrders η l` of a stop
lies in `stopPoints`, the set of the points with these exponents, whatever its depth. -/
lemma mem_stopPoints_of_le {e η l : ℕ} {o d : ℕ → ℤ → ℤ} {q : S.extensionLattice.Ambient}
    (hq : q ∈ S.pointsOver c i e o d)
    (h_exponent : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), stopOrders η l a u ≤ o a u) :
    q ∈ S.stopPoints c i e η l := by
  obtain ⟨q_mem, q_over, q_exp, -⟩ := hq
  have q_stop : q ∈ S.extensionLattice.withOrders i (stopOrders η l) :=
    mem_withOrders_of_le q_exp h_exponent
  exact ⟨q_mem, q_over, q_stop, smul_sub_mem_withOrders q_stop⟩

/-- A point over `p ^ e c` with the exponents `stopOrders η l` of a stop lies in
`stopPoints`, whatever its depth. -/
lemma mem_stopPoints_of_mem_pointsOver {e η l : ℕ} {d : ℕ → ℤ → ℤ} {q : S.extensionLattice.Ambient}
    (hq : q ∈ S.pointsOver c i e (stopOrders η l) d) : q ∈ S.stopPoints c i e η l :=
  mem_stopPoints_of_le hq fun a u _ ↦ le_refl (stopOrders η l a u)

/-- The orders of `φ ^ l` of a point of the Tate dual side with a pole of order `t`, on the line of
jump `-u - u' - 1`, and `ruleBound l t` add up to `1`. With `s = u + u'`, at the levels `a` below,
at and above `l` the first term is `0`, `s + 1 - t`, `s + 1` (`shiftedOrders l 0 o` is `0` below `l`
and `o` shifted up by `l` levels from there on) and the second is `1`, `t - s`, `-s`. -/
lemma shiftedOrders_raisedOrdersAtZero_add_ruleBound (l t a : ℕ) (u u' : ℤ) :
    shiftedOrders l 0 (raisedOrdersAtZero (-t)) a (-u - u' - 1) + ruleBound l t a (u + u') = 1 := by
  simp only [shiftedOrders, raisedOrdersAtZero, ruleBound]
  split_ifs <;> omega

/-- The orders `raisedOrdersAtZero t a u`, which are `t - u` at the level `0` and `-u` above it,
decrease in the jump `u`. -/
lemma antitone_raisedOrdersAtZero (t : ℤ) (a : ℕ) : Antitone (raisedOrdersAtZero t a) :=
  fun _ _ h_le ↦ sub_le_sub_left h_le (if a = 0 then t else 0)

/-- Let `p ^ κ * E ^ t` kill the cokernel of the Tate dual side `Hom(Y ⊗ Y', O(1))` of the pairing
`P` of the sides `S`, `S'` at the letter `l` steps before `i`, `E` being the Eisenstein polynomial
of the chart. Let `y` be a vector over `0` with orders `o` at `i` (`kerWithOrders`) and `x'` a point
of the second side over `p ^ e' c'`, fixed by `Γ'` modulo orders `d'` (its depth). If at all jumps
`u`, `u'` these add up to at least `ruleBound l t`, then the move by `y` is safe with `x'` at rest:
`p ^ κ` times the pairing of `y` and `g • x' - x'` lies in the image of `W(𝔪^♭)` for all `g` in
`Γ'`. -/
lemma SidePairing.isSafeMoveFst_of_killsCokernel {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e' l t : ℕ} {o o' d' : ℕ → ℤ → ℤ}
    {y : S.extensionLattice.Ambient} {x' : S'.extensionLattice.Ambient}
    (h_kill : P.tateDualSide.KillsCokernel (i.stepBack l) κ t) (hy : y ∈ S.kerWithOrders i o)
    (hx' : x' ∈ S'.pointsOver c' i e' o' d')
    (h_sum : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ u' ∈ S'.jumpSet (i.stepBack a),
      ruleBound l t a (u + u') ≤ o a u + d' a u') :
    P.IsSafeMoveFst κ y x' := by
  obtain ⟨n, hn⟩ := pointsOver_nonempty_of_killsCokernel h_kill 1
  refine P.isSafeMoveFst_of_orders hn (antitone_raisedOrdersAtZero (-t)) hy hx' fun a u hu u' hu' ↦
    ?_
  linarith [shiftedOrders_raisedOrdersAtZero_add_ruleBound l t a u u', h_sum a u hu u' hu']

/-- The case where the side `S` is down. Let `x` be a standard point over `p ^ e c` at the letter
`i`: it has orders `raisedOrdersAtZero (-η)` (`-u` on the line of jump `u`, lowered by `η` at the
level `0`) and depth `standardDepth t η l` (`-u`, raised by `t` at `0` and by `η` below `l`).
Suppose `0 < l` and all jumps of `S` (`S.jumpSet`) at the `l` letters up to `i` are at most `η`.
Then `x` lies in `stopPoints`: it has the orders `stopOrders η l`, which are `max 0 (-u - η)` below
`l` and `-u` from there on. -/
lemma mem_stopPoints_of_down {e t η l : ℕ} {x : S.extensionLattice.Ambient} (hl : 0 < l)
    (h_down : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), u ≤ η)
    (hx : x ∈ S.standardPoints c i e t η l) : x ∈ S.stopPoints c i e η l := by
  -- At the levels below `l` the depth is at least `η - u ≥ 0`, so the exponent is at least `0`.
  obtain ⟨x_mem, x_over, x_exp, x_deep⟩ := hx
  have x_improved : x ∈ S.pointsOver c i e
      (improvedOrders (raisedOrdersAtZero (-η)) (standardDepth t η l)) (standardDepth t η l) :=
    ⟨x_mem, x_over, mem_withOrders_improvedOrders x_exp x_deep, x_deep⟩
  refine mem_stopPoints_of_le x_improved fun a u hu ↦ ?_
  have h_le : a < l → u ≤ η := (h_down a · u hu)
  simp only [stopOrders, stdOrders, improvedOrders, raisedOrdersAtZero, standardDepth]
  split_ifs <;> omega

/-- A point with a pole of order at most `η` and the depth `plainDepth t η l η₀` asked at a plain
cut is standard, as this depth is at least `standardDepth t η l`. -/
lemma mem_standardPoints_of_plainDepth {e t η l η₀ : ℕ} {x : S.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (plainDepth t η l η₀)) :
    x ∈ S.standardPoints c i e t η l :=
  mem_pointsOver_of_le hx (fun _ _ _ ↦ le_rfl) fun _ _ _ ↦ le_add_of_nonneg_right (by positivity)

/-- A plain cut: at the `l` letters up to `i` the jumps of the first side are at most `η` (it is
down) and those of the second at least `-η` (it is up). Let `p ^ κ * E ^ t` kill the cokernel of the
Tate dual side at `i` (`E` the Eisenstein polynomial), let `x₀'`, `x'` have poles of order at most
`η₀`, `η` at `E`, and let `x` have a pole of order at most `η` and be fixed by `Γ'` modulo orders
`plainDepth t η l η₀`. Then some stop `q` of the first side can rest while the move by
`φ ^ l x₀' - x'` is safe, `φ` being the Frobenius; `x` is one. -/
lemma SidePairing.exists_mem_stopPoints_isSafeMoveSnd {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' t η l η₀ : ℕ} {d' d₀' : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient}
    {x₀' x' : S'.extensionLattice.Ambient} (hl : 0 < l)
      (h_kill : P.tateDualSide.KillsCokernel i κ t)
    (h_down : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), u ≤ η)
    (h_up : ∀ a : ℕ, a < l → ∀ u ∈ S'.jumpSet (i.stepBack a), -η ≤ u)
    (hx : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (plainDepth t η l η₀))
    (hx' : x' ∈ S'.pointsOver c' i e' (raisedOrdersAtZero (-η)) d')
    (hx₀' : x₀' ∈ S'.pointsOver c' (i.stepBack l) e' (raisedOrdersAtZero (-η₀)) d₀') :
    ∃ q ∈ S.stopPoints c i e η l, P.IsSafeMoveSnd κ q (φ ^ l • x₀' - x') :=
  ⟨x, mem_stopPoints_of_down hl h_down (mem_standardPoints_of_plainDepth hx),
    P.isSafeMoveSnd_of_up hl h_kill h_up hx' hx₀' hx⟩

/-- A plain cut: at the `l` letters up to `i` the jumps of the second side are at most `η` (it is
down) and those of the first at least `-η` (it is up). Let `p ^ κ * E ^ t` kill the cokernel of the
Tate dual side at `i` (`E` the Eisenstein polynomial), let `x₀`, `x` have poles of order at most
`η₀`, `η` at `E`, and let `x'` have a pole of order at most `η` and be fixed by `Γ'` modulo orders
`plainDepth t η l η₀`. Then some stop `q'` of the second side can rest while the move by
`φ ^ l x₀ - x` is safe, `φ` being the Frobenius; `x'` is one. -/
lemma SidePairing.exists_mem_stopPoints_isSafeMoveFst {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' t η l η₀ : ℕ} {d d₀ : ℕ → ℤ → ℤ} {x₀ x : S.extensionLattice.Ambient}
    {x' : S'.extensionLattice.Ambient} (hl : 0 < l) (h_kill : P.tateDualSide.KillsCokernel i κ t)
    (h_down : ∀ a : ℕ, a < l → ∀ u ∈ S'.jumpSet (i.stepBack a), u ≤ η)
    (h_up : ∀ a : ℕ, a < l → ∀ u ∈ S.jumpSet (i.stepBack a), -η ≤ u)
    (hx' : x' ∈ S'.pointsOver c' i e' (raisedOrdersAtZero (-η)) (plainDepth t η l η₀))
    (hx : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) d)
    (hx₀ : x₀ ∈ S.pointsOver c (i.stepBack l) e (raisedOrdersAtZero (-η₀)) d₀) :
    ∃ q' ∈ S'.stopPoints c' i e' η l, P.IsSafeMoveFst κ (φ ^ l • x₀ - x) q' :=
  ⟨x', mem_stopPoints_of_down hl h_down (mem_standardPoints_of_plainDepth hx'),
    P.isSafeMoveFst_of_neg_le_jumps hl h_kill h_up hx hx₀ hx'⟩

/-- A jump `u` of `U` in the windows (`FitsWindows η σ β V`: the low window `[-η, η]` or the far
window `σ [β, β + V]`) is low, or `u` lies in `[β, β + V]`, or `-u` does. -/
lemma low_or_far_of_fitsWindows {η β V : ℕ} {σ : ℤˣ} {U : Finset ℤ} {u : ℤ}
    (hU : FitsWindows η σ β V U) (hu : u ∈ U) :
    -η ≤ u ∧ u ≤ η ∨ β ≤ u ∧ u ≤ β + V ∨ β ≤ -u ∧ -u ≤ β + V :=
  (hU u hu).imp_right (Or.imp And.right And.right)

/-- A side is down, that is, its jumps are at most `η`, at a letter where they lie in the windows
`[-η, η]` and `σ [β, β + V]` and the far window is negative or ends at or below `η`. -/
lemma jump_le_of_fitsWindows {η β V : ℕ} {σ : ℤˣ} (hU : FitsWindows η σ β V (S.jumpSet i))
    (h_sign : σ = -1 ∨ β + V ≤ η) : ∀ u ∈ S.jumpSet i, u ≤ η := by
  intro u hu
  obtain h_low | ⟨h_pos, h_far⟩ | ⟨-, h_far⟩ := hU u hu
  · omega
  · obtain rfl | h_small := h_sign
    · exact absurd h_pos (by decide)
    · omega
  · omega

/-- A side is up, that is, its jumps are at least `-η`, at a letter where they lie in the windows
`[-η, η]` and `σ [β, β + V]` and the far window is positive or ends at or below `η` in modulus. -/
lemma neg_le_jump_of_fitsWindows {η β V : ℕ} {σ : ℤˣ} (hU : FitsWindows η σ β V (S.jumpSet i))
    (h_sign : σ = 1 ∨ β + V ≤ η) : ∀ u ∈ S.jumpSet i, -η ≤ u := by
  intro u hu
  obtain h_low | ⟨-, h_far⟩ | ⟨h_neg, h_far⟩ := hU u hu
  · omega
  · omega
  · obtain rfl | h_small := h_sign
    · exact absurd h_neg (by decide)
    · omega

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CutExponentBounds
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponent bounds by cuts for paired sides of a Kummer chart: sparse thick letters, two sizes

This file concerns two paired sides `S`, `S'` over a Kummer chart, whose distinguished element is
written `E`. Letters `i : k.Letter` are permuted by Frobenius `k.letterFrob`. The jumps
`S.jumpSet i`, `S'.jumpSet i` lie in `[-η, η] ∪ ∓ε i • [β i, β i + V]` (`New.Lift.FitsWindows`),
with opposite far windows, and `V + 4η ≤ W`. A cut a bounded number of letters back from each
letter then gives the bound for the exponent in `New.Lift.Pairing.IsScaledCupCoboundary`; two
choices of cuts treat the cases of two sizes of far windows: one where the thick letters, those
with the larger size, are sparse, and one where they form any pattern.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut`: at a cut `i`, `p ^ κ * E ^ s i`
  kills the cokernel.
* `New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_hasSignBefore`,
  `New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap`: the stop of the walk at a
  plain cut and at a cut with a long gap.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows`: the scheme.
  It derives the bound from a cut 1 to `2J + 1` letters back from each letter.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_sparse_thick`,
  `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_any_pattern`: two choices of
  cuts and constants.

Notions from other files:
* `New.Lift.KummerChart`: a ring `k.S` = Λ⟦z⟧ in A_inf, where Λ = `WittFq k.f` = W(𝔽_{p^f}), and a
  subgroup Γ' of Γ of index prime to p that fixes Λ. It is unramified (`IsUnramified`) if E = z + p
  and the ramification index `k.e` is 1. The number `k.differentBound` is 0 if `k.e = 1` and
  v_p(e) + 1 otherwise.
* `New.Lift.KummerChart.Coeffs`: a ring of coefficients O, a finite free Z_p-algebra with an element
  ζ such that ζ^{p^f−1} = 1; ζ cuts out the letters.
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart, that is, the multiplicative group of
  the field with p^f elements in the tilt of the ring of integers of C_p; `i.stepBack a` is the
  letter `a` Frobenius steps back.
* `New.Lift.KummerChart.PairingSide`, `New.Lift.KummerChart.PairingSide.KillsCokernel`: one side
  of a pairing: lattices Y and C (`paramLattice`), an O-linear map `cocycleMap` from C to the
  crystalline cocycles Z_f(Y), and for each letter a finite set of integers that contains 0, the
  jumps. The extension `extensionLattice` of C by Y maps by `projTrivial` to `trivialLattice`, the
  lattice C with trivial action. `KillsCokernel`: `p ^ κ * E ^ s` multiplies the part of A_inf ⊗ C
  at a letter into the image of the standard module of level 0 of the extension.
* `New.Lift.KummerChart.PairingSide.pointsOver`: `S.pointsOver c i e o d` is the set of the vectors
  `x` of the Kisin module of the extension, with all φ^a E inverted, that lie over `p ^ e c` at `i`,
  have the orders `o` and have the depth `d`: every `g • x - x` with `g` in Γ' has exponents `d`.
* `New.Lift.raisedOrdersAtZero`: the orders `raisedOrdersAtZero t` are `-u` on the jump `u`, raised
  by `t` at E. The vectors with orders `raisedOrdersAtZero (-s)` have a pole of order at most `s` at
  E.
* `New.Lift.Pairing.IsSafeMoveFst`, `New.Lift.Pairing.IsSafeMoveSnd`: one side moves by a vector
  while the other rests at a point `x`. The move is safe for `κ` if, for all `g` in Γ', `p ^ κ`
  times the pairing of `g • x - x` with the move (for the second side, with `g` times the move) lies
  in the image of W(𝔪^♭).

## Relation to the literature

Take crystalline lattices with weights in short windows near 0 and near large weights, in the cases
of no small negative weight, two sizes, or sparse large weights. For these, an explicit power of p,
independent of the rank, makes crystalline classes cup to zero with those of congruent dual
lattices. This bounds the loss at the places above p in the Selmer bound. The case of small weights
and a rank-free factorial torsion bound by Sen operators are known in the literature. Related work:
Gao–Liu, Integral filtered Sen theory and applications, 2024; Iovita–Marmora, Continuity of the
finite Bloch–Kato cohomology, 2015; Y. Min, Congruences of first syntomic cohomology groups, 2026.
-/

namespace New.Lift.KummerChart

section SparseThickLetters

open _root_.GRHReadable.New.Period _root_.GRHReadable.Finset _root_.Finset

variable {p : ℕ} [j : ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ}

/-- If `i` satisfies `i.IsKillingCut s β W J G s₀ κ`, then either the shift `s i` is `0`, or
`s i < β i` and `k.differentBound = 0`. -/
lemma Letter.IsKillingCut.shift_eq_zero_or_lt {i : k.Letter} {s β : k.Letter → ℕ} {W J G s₀ κ : ℕ}
    (h_cut : i.IsKillingCut s β W J G s₀ κ) : s i = 0 ∨ s i < β i ∧ k.differentBound = 0 := by
  obtain h_zero | ⟨h_lt, ⟨-, -, h_diff⟩⟩ := h_cut
  exacts [.inl h_zero, .inr ⟨h_lt, h_diff⟩]

/-- The steps `i.windowSteps σ s β W J` are the pairs `(a, m)` of a level `a < 2 J + 2` and an
integer `m` near `0` or near `-σ j • β j`, where `j = i.stepBack a` and `σ j` is any sign; near
means within `s i + W` at the level `0` and within `W` at the others. The step `(a, m)` costs
`k.cost a m = v_p(m) + d + 3 a`, with `v_p(0) = 0` and `d = k.differentBound`, which is `0` if the
ramification index `k.e` is `1` and `v_p(k.e) + 1` otherwise. Assume the size conditions `CutSizes`:
they make the cost `X` of a level large against `n`, `log_p (2 b)`, `W` and `G`, make `κ` exceed
`12 ((J + 1) X + δ)`, and bound every `β j + s j + W` by `2 b`. With `W ≥ 4` and `s i + W ≤ p n`,
and if `s i` or `d` is `0`, the steps then cost at most `24 κ - 4 δ` together. -/
lemma CutSizes.sum_cost_windowSteps_le {σ : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {W X δ κ b n J s₀ G : ℕ} (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) (hW : 4 ≤ W)
    {i : k.Letter} (h_shift : s i + W ≤ p * n) (h_zero : s i = 0 ∨ k.differentBound = 0) :
    κ + 4 * δ + ∑ q ∈ i.windowSteps σ s β W J, k.cost q.1 q.2 ≤ 25 * κ := by
  -- By `sum_twoWindows_le` each of the `2 J + 2` levels costs at most `30 X`.
  have h_level (a : ℕ) (ha : a ∈ range (2 * J + 2)) :
      ∑ m ∈ twoWindows ((if a = 0 then s i else 0) + W)
        ((if σ (i.stepBack a) = 1 then -1 else 1) * β (i.stepBack a)), k.cost a m ≤ 30 * X := by
    set centre : ℤ := (if σ (i.stepBack a) = 1 then -1 else 1) * β (i.stepBack a) with h_centre
    -- The shift `r` occurs only at the level `0`, where it is `0` or the steps cost only `v_p(m)`.
    obtain ⟨r, hr, hr_le, hr_zero⟩ : ∃ r : ℕ, (if a = 0 then s i else 0) = r ∧
        r ≤ min (s i) (s (i.stepBack a)) ∧ (r = 0 ∨ k.differentBound + 3 * a = 0) := by
      obtain rfl | ha_pos := a.eq_zero_or_pos
      · exact ⟨s i, rfl, (min_self (s i)).ge, h_zero⟩
      · exact ⟨0, ite_eq_right ha_pos.ne', Nat.zero_le _, .inl rfl⟩
    have h_far : β (i.stepBack a) + s (i.stepBack a) + W ≤ 2 * b := h_sizes.far_le _
    have h_abs : |centre| = β (i.stepBack a) := by simp [h_centre, apply_ite]
    have h_rest : (4 * (r + W) + 2) * (k.differentBound + 3 * a) ≤
        5 * W * (6 * (J + 1 + k.differentBound)) := by
      rw [mem_range] at ha
      obtain rfl | h_free := hr_zero
      · exact Nat.mul_le_mul (by omega) (by omega)
      · simp [h_free]
    have h_width : r + W ≤ p * n := by omega
    have h_range : |centre| + (r + W : ℕ) ≤ (2 * b : ℕ) := by omega
    rw [hr]
    calc _ ≤ 8 * n + 2 * p.log (2 * b) + (4 * (r + W) + 2) * (k.differentBound + 3 * a) :=
          sum_twoWindows_le (Fact.out : p.Prime) n (2 * b) h_width h_range
      _ ≤ 30 * X := by linarith [h_sizes.le_cost, Nat.zero_le (k.differentBound * G)]
  have h_sum : ∑ q ∈ i.windowSteps σ s β W J, k.cost q.1 q.2 ≤ (2 * J + 2) * (30 * X) := by
    simpa [Letter.windowSteps, sum_sigma] using sum_le_card_nsmul _ _ _ h_level
  linarith [h_sizes.cost_lt]

/-- A set that lies in the union of the low window `[-η, η]` and a far window `± [b, b + V]` is
bounded above by `b + W` if `V + η ≤ W`. -/
lemma _root_.GRHReadable.New.Lift.FitsWindows.le_add {η b V W : ℕ} {ρ : ℤˣ} {U : Finset ℤ}
    (hU : FitsWindows η ρ b V U) (hW : V + η ≤ W) {u : ℤ} (hu : u ∈ U) : u ≤ b + W := by
  obtain h_low | h_pos | h_neg := hU u hu <;> omega

namespace PairingSide

variable {O : k.Coeffs} {S S' : PairingSide O}

/-- The points `S.pointsOver c i e o₁ o₀` are the vectors of the extension of `C = S.paramLattice`
at the letter `i` over `p ^ e c` that have the orders `o₁` (divisibility by `t ^ (o₁ a u)` at
`φ^a E` on the jump `u`) and the depth `o₀` (the orders of all `g • x - x`, `g` in `Γ'`). Let `x` be
one. Let `steps` contain every pair `(a, m)` with `o₀ a u ≤ m < o a u` for a jump `u` at
`i.stepBack a`, the letter `a` steps before `i`, and let `e'` be at least `e` plus the costs
`k.cost a m = v_p(m) + k.differentBound + 3 a` of the steps. Then there is a point over `p ^ e' c`
of depth `o` with any orders `o'` that are at most `o` where `o₁` is positive and at most `min o 0`
elsewhere. -/
lemma pointsOver_nonempty_of_sum_cost_le {c : S.paramLattice} {i : k.Letter} {e e' : ℕ}
    {o₁ o₀ o o' : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient} (hx : x ∈ S.pointsOver c i e o₁ o₀)
    (steps : Finset (Σ _ : ℕ, ℤ)) (h_cost : e + ∑ q ∈ steps, k.cost q.1 q.2 ≤ e')
    (h_steps : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ m : ℤ, o₀ a u ≤ m → m < o a u →
      ⟨a, m⟩ ∈ steps)
    (h_exponent : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a),
      o' a u ≤ JumpLattice.improvedOrders o₁ o a u) :
    (S.pointsOver c i e' o' o).Nonempty := by
  exact (pointsOver_nonempty_of_costs hx steps h_steps h_cost).mono fun y hy ↦
    mem_pointsOver_of_le hy h_exponent fun _ _ _ ↦ le_rfl

/-- The standard point of a side `S` at a cut `i`. Let the jumps of `S` lie in `[-η, η]` and in the
far windows `σ j • [β j, β j + V]` of signs `σ j`. Let `η ≥ 1`, `V + 4 η ≤ W`, let the shifts `s`
have `s i + W ≤ p n`, let the size conditions `CutSizes` hold, let the cut be of a kind at which the
cokernel is killed, and let `l ≤ 2 J + 1` be its distance to the cut before. Then for `c` in
`S.paramLattice` the extension has a point at `i` over `p ^ (25 κ) c` with the orders
`cutOrders (s i) η l` and with depth `standardDepth (s i) η (l + 1)`: `-u`, raised by `s i` at the
level `0` and by `η` at the levels up to `l`. -/
lemma pointsOver_cutOrders_nonempty {s β : k.Letter → ℕ} {η V W X δ κ b n J s₀ G : ℕ}
    {σ : k.Letter → ℤˣ} (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (S.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    (h_cut : i.IsKillingCut s β W J G s₀ κ) {l : ℕ} (hl : l ≤ 2 * J + 1) (c : S.paramLattice) :
    (S.pointsOver c i (25 * κ) (cutOrders (s i) η l)
      (standardDepth (s i) η (l + 1))).Nonempty := by
  obtain ⟨x, hx⟩ : (S.pointsOver c i κ (raisedOrdersAtZero (-s i))
    (raisedOrdersAtZero (-s i))).Nonempty :=
    pointsOver_nonempty_of_killsCokernel
      (killsCokernel_of_isKillingCut h_sizes (fun j u ↦ (hU j).le_add (by omega)) h_cut) c
  have h_cost : κ + 4 * δ + ∑ q ∈ i.windowSteps σ s β W J, cost q.1 q.2 ≤ 25 * κ :=
    h_sizes.sum_cost_windowSteps_le (by omega) h_shift
      (h_cut.shift_eq_zero_or_lt.imp_right And.right)
  refine pointsOver_nonempty_of_costs hx (i.windowSteps σ s β W J) (fun a u hu m hm_ge hm_lt ↦ ?_)
    (by omega)
  -- The steps lie at the levels up to `l`, within `s i + η` or `η` of `-u`.
  simp only [Letter.windowSteps, mem_sigma, mem_range, mem_union, mem_Icc, ← Units.val_eq_one]
  grind [raisedOrdersAtZero, standardDepth, hU (i.stepBack a) u hu]

/-- Let the jumps of the side `S` at the letter `i` lie in `[-η, η]` and in the far window
`σ • [β i, β i + V]`, and let `i` be a cut of a kind at which the cokernel is killed, with shift
`s i`. Let `x` be a standard point at `i` over `p ^ e c`: the depth (the orders of all `g • x - x`)
is `standardDepth (s i) η (l + 1)`, that is `-u` raised by `s i` at the level `0` and by `η` at the
levels up to `l`, and the orders `cutOrders (s i) η l` are `-u - s i` at the level `0` and `-u`
above, improved by this depth. As no jump lies in `[-s i, -η)`, the point `x` has the orders
`raisedOrdersAtZero (-η)`, a pole of order at most `η` at the distinguished element `E`, and it has
the depth `plainDepth (s i) η l η` that a cut without long gap asks. -/
lemma mem_pointsOver_plainDepth_of_cutOrders {s β : k.Letter → ℕ} {η V W κ J s₀ G e : ℕ}
    {σ : ℤˣ} {i : k.Letter} {l : ℕ} {c : S.paramLattice} {x : S.extensionLattice.Ambient}
    (hU : FitsWindows η σ (β i) V (S.jumpSet i)) (h_cut : i.IsKillingCut s β W J G s₀ κ)
    (hx : x ∈ S.pointsOver c i e (cutOrders (s i) η l) (standardDepth (s i) η (l + 1))) :
    x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (plainDepth (s i) η l η) := by
  have h_shift : s i = 0 ∨ s i < β i := h_cut.shift_eq_zero_or_lt.imp_right And.left
  have h_gap : ∀ u ∈ S.jumpSet i, -(s i : ℤ) ≤ u → -(η : ℤ) ≤ u := by
    intro u hu hu_ge
    obtain h_low | h_pos | h_neg := low_or_far_of_fitsWindows hU hu <;> omega
  have h_pole : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (standardDepth (s i) η (l + 1)) :=
    mem_pointsOver_raisedOrdersAtZero_of_gap hx (Int.natCast_nonneg η) h_gap
      (fun a u _ ↦ by grind [cutOrders, raisedOrdersAtZero, standardDepth])
      fun a u _ ↦ by grind [raisedOrdersAtZero, standardDepth]
  refine mem_pointsOver_of_le h_pole (fun a u _ ↦ le_rfl) fun a u _ ↦ ?_
  simp only [plainDepth, standardDepth]
  omega

/-- The stop at `i` when the nearest cut before it, `i.stepBack l` (`l` letters back), is followed
by a long gap. Let `S` have its jumps in `[-η, η]` and in far windows of width `V` at `β` with signs
`σ`. The long gap at the pivot `i.stepBack t`, `J + 1` letters after the cut, means that its far
window starts beyond `s₀ + ω (1 + ⋯ + p ^ J)`, where `ω` bounds the windows before it; its signs
`ε` are not tied to `σ`. Let `σ` be `-1` at the pivot, and let the jumps at the other letters after
the cut be at least `-η`. Let the size conditions hold: `2 b` bounds the shifted far windows
`β + s + W`, `G` the windows of the `J` letters after a thin cut, `n` bounds `G / (p - 1)`, and
`κ` is large against the costs. Let `η ≥ 1`, `V + 4 η ≤ W`, `s i + W ≤ p n`, `l ≤ 2 J + 1`, and let
the cut be of a kind at which the cokernel is killed. Then `S` has a point over `p ^ (25 κ) c` at
which it can rest (a stop): its orders `stopOrders η l` are `max 0 (-u - η)` below the level `l` and
`-u` from `l` on, and its depth `longGapDepth l t (2 b)` is `2 b` at the level `t`, `1` at the
others below `l` and `-u` from `l` on. -/
lemma pointsOver_longGapDepth_nonempty {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {η V W X δ κ b n J s₀ G ω : ℕ} {σ : k.Letter → ℤˣ} (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (S.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    {l t : ℕ} (hl : l ≤ 2 * J + 1) (h_cut : (i.stepBack l).IsKillingCut s β W J G s₀ κ)
    (h_gap : i.IsLongGap ε s β η V J s₀ ω l t) (h_pivot : σ (i.stepBack t) = -1)
    (h_up : ∀ a : ℕ, a < l → a ≠ t → ∀ u ∈ S.jumpSet (i.stepBack a), -η ≤ u) (c : S.paramLattice) :
    (S.pointsOver c i (25 * κ) (stopOrders η l) (longGapDepth l t (2 * b))).Nonempty := by
  -- The long gap gives a point over `p ^ (κ + 4 δ)` of depth `2 b` at the pivot. Carry it to `i` by
  -- `φ ^ t`, and raise its depth from `0` to `1` at the levels between `t` and `l`.
  obtain ⟨hk, hp, hs_cut, rfl, h_long, -, h_low, h_thin⟩ := h_gap
  obtain ⟨he_one, h_free⟩ := hk.right
  have h_jump (j : k.Letter) (u : ℤ) (hu : u ∈ S.jumpSet j) : u ≤ β j + W :=
    (hU j).le_add (by omega) hu
  have h_back (a : ℕ) : (i.stepBack t).stepBack a = i.stepBack (t + a) := by simp [pow_add]
  have h_kill_cut : S.KillsCokernel ((i.stepBack t).stepBack (J + 1)) κ 0 := by
    simpa only [h_back, hs_cut] using killsCokernel_of_isKillingCut h_sizes h_jump h_cut
  have h_kill_pivot : S.KillsCokernel (i.stepBack t) 0 s₀ :=
    killsCokernel_of_isUnramified 0 s₀ (fun j u hu ↦ (h_jump j u hu).trans
      (by simpa using mod_cast h_sizes.far_le_of_five_le hp j)) hk hp
  have h_small (a : ℕ) (ha : a < J + 1) : ∀ u ∈ S.jumpSet ((i.stepBack t).stepBack a), u ≤ ω := by
    intro u hu
    obtain rfl | ha_pos := a.eq_zero_or_pos
    · exact (jump_le_of_fitsWindows (hU _) (.inl h_pivot) u hu).trans (mod_cast h_low)
    · rw [h_back] at hu
      have h_far_le : β (i.stepBack (t + a)) + V ≤ ω := h_thin (t + a) (by omega) (by omega)
      obtain h_low_jump | h_pos | h_neg := low_or_far_of_fitsWindows (hU _) hu <;> omega
  have h_far_pivot : β (i.stepBack t) + s (i.stepBack t) + W ≤ 2 * b := h_sizes.far_le _
  have h_three : 3 ≤ p ^ (J + 1) := (by omega : 3 ≤ p).trans (Nat.le_self_pow J.succ_ne_zero p)
  have h_depth : 2 * b ≤ p ^ (J + 1) * δ := by simpa [he_one] using h_sizes.ramification_mul_le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, s₀ + ω * ∑ a ∈ range (J + 1), p ^ a = N := ⟨_, rfl⟩
  rw [hN] at h_long
  obtain ⟨x, hx⟩ : Set.Nonempty (S.pointsOver c (i.stepBack t) (κ + 4 * δ)
      (JumpLattice.shiftedStdOrders (J + 1) fun u ↦ if u < -N then (2 * b : ℕ) else 0)
      (JumpLattice.shiftedStdOrders (J + 1) fun _ ↦ (2 * b : ℕ))) :=
    pointsOver_nonempty_of_long_gap hk h_three h_depth h_kill_cut h_kill_pivot h_small hN
      (by omega) c
  have h_cost : κ + 4 * δ + ∑ q ∈ i.windowSteps σ s β W J, cost q.1 q.2 ≤ 25 * κ :=
    h_sizes.sum_cost_windowSteps_le (by omega) h_shift (.inr h_free)
  -- The point `φ ^ t • x` at `i` has the exponents and depth of `x`, shifted up by `t` levels.
  refine pointsOver_nonempty_of_sum_cost_le (phi_pow_smul_mem_pointsOver (l := t) hx)
    (i.windowSteps σ s β W J) h_cost (fun a u _ m hm_ge hm_lt ↦ ?_) fun a u hu ↦ ?_
  · -- The only steps are `(a, 0)` with `t < a < l`.
    simp only [Letter.windowSteps, JumpLattice.shiftedOrders, JumpLattice.shiftedStdOrders,
      stdOrders,
      longGapDepth, mem_sigma, mem_range, mem_union, mem_Icc] at hm_ge hm_lt ⊢
    omega
  · -- At the pivot no jump lies in `[-N, -η)`; at the other levels below `l` the side is up.
    have h_window : a = t → -η ≤ u ∨ β (i.stepBack t) ≤ -u ∧ -u ≤ β (i.stepBack t) + V := by
      rintro rfl
      obtain h_low | h_pos | h_neg := low_or_far_of_fitsWindows (hU _) hu <;> omega
    have h_up_level : a < t + (J + 1) → a ≠ t → -η ≤ u := fun ha hat ↦ h_up a ha hat u hu
    simp only [stopOrders, JumpLattice.improvedOrders, JumpLattice.shiftedOrders,
      JumpLattice.shiftedStdOrders, stdOrders, longGapDepth]
    omega

/-- The inequality that makes a move safe at a cut with a long gap. The move has the minimum of the
exponents `cutOrders s η l` and of `cutOrders 0 η l₀` shifted up by `l` levels (`0` below `l`).
The side at rest has the depth `longGapDepth l t r`, where `t < l` and `0 < r`. At the level `a` let
`u ≤ η` if `t ≠ a < l` and `u < η + r` if `a = t`. Then for every `v` the exponent at `u` and the
depth at `v` add up to at least `ruleBound l 0 a (u + v)`, which is `1` for `a < l` and `-(u + v)`
for `a ≥ l`. -/
lemma ruleBound_le_inf_add_longGapDepth {η l l₀ t r s a : ℕ} {u : ℤ} (ht : t < l) (hr : 0 < r)
    (h_down : a < l → a ≠ t → u ≤ η) (h_pivot : a = t → u < η + r) (v : ℤ) :
    ruleBound l 0 a (u + v) ≤
      (cutOrders s η l ⊓ JumpLattice.shiftedOrders l 0 (cutOrders 0 η l₀)) a u +
        longGapDepth l t r a v := by
  simp only [Pi.inf_apply, ruleBound, cutOrders, JumpLattice.improvedOrders,
    JumpLattice.shiftedOrders, raisedOrdersAtZero, standardDepth, longGapDepth]
  omega

/-- Let the side `R`, which moves first to a stop and rests there, have jumps in `[-η, η]` and in
far windows `σ j • [β j, β j + V]`, and let the other side `R'` have those of signs `-σ`. Let
`η ≥ 1`, `V + 4 η ≤ W`, `s i + W ≤ p n`, let the size conditions hold, and let the letter
`l ≤ 2 J + 1` steps before `i` be a cut at which the cokernel is killed, followed by a long gap with
pivot `i.stepBack t` where `σ` is `-1`. Let the far windows at the levels `a ≠ t` below `l` be small
or of the sign opposite to that at the pivot. Then `R` has a point `q` over `p ^ (25 κ) c` with
orders `stopOrders η l` and depth `longGapDepth l t (2 b)` that has this property: `R'` moves from
`φ ^ l` of its standard point at that cut, whose own cut before is any `l₀` letters back, to its
standard point at `i`, so the move has the minimum of the two systems `cutOrders`; at each jump `u`
of `R'` this order and the depth at any `v` add up to at least `ruleBound l 0`. -/
lemma exists_mem_pointsOver_ruleBound_le_of_isLongGap {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {η V W X δ κ b n J s₀ G ω : ℕ} {R R' : PairingSide O} {σ : k.Letter → ℤˣ} (hη : 1 ≤ η)
    (hW : V + 4 * η ≤ W) (hR : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (R.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    {l l₀ t : ℕ} (hl : l ≤ 2 * J + 1) (h_cut : (i.stepBack l).IsKillingCut s β W J G s₀ κ)
    (h_gap : i.IsLongGap ε s β η V J s₀ ω l t) (h_pivot : σ (i.stepBack t) = -1)
    (hR' : ∀ i : k.Letter, FitsWindows η (-σ i) (β i) V (R'.jumpSet i))
    (h_sign : ∀ a < l, a ≠ t →
      σ (i.stepBack a) ≠ σ (i.stepBack t) ∨ β (i.stepBack a) + V ≤ η) (c : R.paramLattice) :
    ∃ q ∈ R.pointsOver c i (25 * κ) (stopOrders η l) (longGapDepth l t (2 * b)),
      ∀ a : ℕ, ∀ u ∈ R'.jumpSet (i.stepBack a), ∀ v : ℤ, ruleBound l 0 a (u + v) ≤
        (cutOrders (s i) η l ⊓ JumpLattice.shiftedOrders l 0 (cutOrders 0 η l₀)) a u +
          longGapDepth l t (2 * b) a v := by
  have ht : t < l := by grind [h_gap.pivot_add]
  have h_far : β (i.stepBack t) + s (i.stepBack t) + W ≤ 2 * b := h_sizes.far_le _
  have h_opposite (a : ℕ) (ha : a < l) (hat : a ≠ t) :
      σ (i.stepBack a) = 1 ∨ β (i.stepBack a) + V ≤ η := by
    simpa only [h_pivot, Int.units_ne_iff_eq_neg, neg_neg] using h_sign a ha hat
  obtain ⟨q, hq⟩ := pointsOver_longGapDepth_nonempty hη hW hR h_sizes h_shift hl h_cut h_gap h_pivot
    (fun a ha hat ↦ neg_le_jump_of_fitsWindows (hR _) (h_opposite a ha hat)) c
  refine ⟨q, hq, fun a u hu v ↦ ruleBound_le_inf_add_longGapDepth ht (by omega) (fun ha hat ↦ ?_) ?_
    v⟩
  · exact jump_le_of_fitsWindows (hR' _) ((h_opposite a ha hat).imp_left neg_inj.2) u hu
  · -- The jumps at the pivot are less than `η + 2 b`.
    rintro rfl
    grind [low_or_far_of_fitsWindows (hR' _) hu]

/-- Let the sides `S`, `S'`, paired by `h`, have jumps in `[-η, η]` and in opposite far windows
`∓ε j • [β j, β j + V]`. Let the cut `i.stepBack l` have shift `0` and be followed up to `i` by a
long gap: the far window at the pivot `i.stepBack t` starts far out and the others have the opposite
sign or are small. Let `x`, `x'` at `i` and `x₀`, `x₀'` at `i.stepBack l` be points of the two sides
over `p ^ (25 κ) c`, `p ^ (25 κ) c'` with the orders `cutOrders` of standard points at these cuts
and any depths `d`, `d₀`. Let `h_cut` say that the cut is of a kind at which the cokernels of `S`
and `S'` are killed, and `h_kill` that `p ^ κ` kills that of the Tate dual side, with lattice
`Hom(Y ⊗ Y', O(1))`, there. Let the size conditions `CutSizes` hold with `η ≥ 1`, `V + 4 η ≤ W`,
`s i + W ≤ p n` and `l ≤ 2 J + 1`. Then one side has a stop, at which it rests while the other side
moves from `φ ^ l` of its point at `i.stepBack l` to its point at `i`, and this move is safe:
`p ^ κ` times its pairing with all `g • q - q` (`q` the stop) lies in the image of `W(𝔪^♭)`. -/
lemma SidePairing.exists_stop_of_isLongGap {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ}
    {η V W X δ κ b n J s₀ G ω : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (β i) V (S'.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) {i : k.Letter} (h_shift : s i + W ≤ p * n)
    {l l₀ t : ℕ} (hl : l ≤ 2 * J + 1) (h_cut : (i.stepBack l).IsKillingCut s β W J G s₀ κ)
    (h_kill : h.tateDualSide.KillsCokernel (i.stepBack l) κ 0)
    (h_gap : i.IsLongGap ε s β η V J s₀ ω l t) {c : S.paramLattice} {c' : S'.paramLattice}
    {d d₀ : ℕ → ℤ → ℤ} {x₀ x : S.extensionLattice.Ambient} {x₀' x' : S'.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i (25 * κ) (cutOrders (s i) η l) d)
    (hx' : x' ∈ S'.pointsOver c' i (25 * κ) (cutOrders (s i) η l) d)
    (hx₀ : x₀ ∈ S.pointsOver c (i.stepBack l) (25 * κ) (cutOrders 0 η l₀) d₀)
    (hx₀' : x₀' ∈ S'.pointsOver c' (i.stepBack l) (25 * κ) (cutOrders 0 η l₀) d₀) :
    (∃ q ∈ S.stopPoints c i (25 * κ) η l, h.IsSafeMoveSnd κ q (FrobGroup.φ ^ l • x₀' - x')) ∨
      ∃ q' ∈ S'.stopPoints c' i (25 * κ) η l,
        h.IsSafeMoveFst κ (FrobGroup.φ ^ l • x₀ - x) q' := by
  -- The side with the negative far window at the pivot leads; by symmetry one lemma serves both.
  obtain hε | hε := Int.units_eq_one_or (ε (i.stepBack t))
  · have h_sign : ∀ a < l, a ≠ t →
        -ε (i.stepBack a) ≠ -ε (i.stepBack t) ∨ β (i.stepBack a) + V ≤ η := by
      simpa only [ne_eq, neg_inj] using h_gap.sign_ne_or_far_le
    obtain ⟨q, hq, h_rule⟩ := exists_mem_pointsOver_ruleBound_le_of_isLongGap (R' := S') (l₀ := l₀)
      hη hW hU
      h_sizes h_shift hl h_cut h_gap (neg_inj.2 hε) (by simpa only [neg_neg] using hU') h_sign c
    exact .inl ⟨q, mem_stopPoints_of_mem_pointsOver hq, h.isSafeMoveSnd_of_killsCokernel h_kill
      (sub_mem_kerWithOrders_of_pointsOver hx' (phi_pow_smul_mem_pointsOver hx₀')) hq
      fun a u hu v _ ↦ h_rule a u hu v⟩
  · obtain ⟨q', hq', h_rule⟩ := exists_mem_pointsOver_ruleBound_le_of_isLongGap (R' := S) (l₀ := l₀)
      hη hW hU'
      h_sizes h_shift hl h_cut h_gap hε hU h_gap.sign_ne_or_far_le c'
    exact .inr ⟨q', mem_stopPoints_of_mem_pointsOver hq', h.isSafeMoveFst_of_killsCokernel h_kill
      (sub_mem_kerWithOrders_of_pointsOver hx (phi_pow_smul_mem_pointsOver hx₀)) hq'
      fun a u hu v _ ↦ h_rule a u hu v⟩

/-- Let the paired sides have their jumps at each letter `j` in `[-η, η]` and in opposite far
windows `∓ε j • [β j, β j + V]`. Let `i` be a plain cut: `0 < l`, and the `l` letters after
`i.stepBack l` share the sign `ρ`, up to far windows that end at or below `η`. Let `x`, `x'` at `i`
and `x₀`, `x₀'` at `i.stepBack l` be points of the two sides over `p ^ e c`, `p ^ e c'` with orders
`-u` on each jump `u`, lowered by `η` at the distinguished element `E` (level `0`). Let `x`, `x'`
have the depth `plainDepth s η l η`: `-u`, raised by `s` at the level `0` and by `η` at the levels
up to `l`. Let `p ^ κ * E ^ s` kill the cokernel at `i` of the Tate dual side, with lattice
`Hom(Y ⊗ Y', O(1))`. Then one side has a stop, at which it rests while the other side moves from
`φ ^ l` of its point at `i.stepBack l` to its point at `i`, safely: `p ^ κ` times the pairing of
this move with all `g • q - q` (`q` the stop) lies in the image of `W(𝔪^♭)`. -/
lemma SidePairing.exists_stop_of_hasSignBefore {ε : k.Letter → ℤˣ} {β : k.Letter → ℕ}
    {η V κ e : ℕ} (h : S.SidePairing S')
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (β i) V (S'.jumpSet i)) {i : k.Letter} {l s : ℕ}
    {ρ : ℤˣ} (hl : 0 < l) (h_kill : h.tateDualSide.KillsCokernel i κ s)
    (h_plain : i.HasSignBefore ε β η V l ρ) {c : S.paramLattice} {c' : S'.paramLattice}
    {d₀ : ℕ → ℤ → ℤ} {x₀ x : S.extensionLattice.Ambient} {x₀' x' : S'.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e (raisedOrdersAtZero (-η)) (plainDepth s η l η))
    (hx' : x' ∈ S'.pointsOver c' i e (raisedOrdersAtZero (-η)) (plainDepth s η l η))
    (hx₀ : x₀ ∈ S.pointsOver c (i.stepBack l) e (raisedOrdersAtZero (-η)) d₀)
    (hx₀' : x₀' ∈ S'.pointsOver c' (i.stepBack l) e (raisedOrdersAtZero (-η)) d₀) :
    (∃ q ∈ S.stopPoints c i e η l, h.IsSafeMoveSnd κ q (FrobGroup.φ ^ l • x₀' - x')) ∨
      ∃ q' ∈ S'.stopPoints c' i e η l, h.IsSafeMoveFst κ (FrobGroup.φ ^ l • x₀ - x) q' := by
  obtain rfl | rfl := Int.units_eq_one_or ρ
  · have h_down (a : ℕ) (ha : a < l) : ∀ u ∈ S.jumpSet (i.stepBack a), u ≤ η :=
      jump_le_of_fitsWindows (hU _) ((h_plain a ha).imp_left neg_inj.2)
    have h_up (a : ℕ) (ha : a < l) : ∀ u ∈ S'.jumpSet (i.stepBack a), -η ≤ u :=
      neg_le_jump_of_fitsWindows (hU' _) (h_plain a ha)
    exact .inl (h.exists_mem_stopPoints_isSafeMoveSnd hl h_kill h_down h_up hx hx' hx₀')
  · have h_down (a : ℕ) (ha : a < l) : ∀ u ∈ S'.jumpSet (i.stepBack a), u ≤ η :=
      jump_le_of_fitsWindows (hU' _) (h_plain a ha)
    have h_up (a : ℕ) (ha : a < l) : ∀ u ∈ S.jumpSet (i.stepBack a), -η ≤ u :=
      neg_le_jump_of_fitsWindows (hU _) ((h_plain a ha).imp_left neg_eq_iff_eq_neg.2)
    exact .inr (h.exists_mem_stopPoints_isSafeMoveFst hl h_kill h_down h_up hx' hx hx₀)

/-- Upper bounds on the jumps of three sides: two paired sides `S`, `S'` and the Tate dual side of
the pairing, with lattice `Hom(Y ⊗ Y', O(1))`, whose jumps are `0` and the `-(u + u') - 1` for jumps
`u` of `S` and `u'` of `S'`. If at the letter `i` the jumps of the paired sides lie in the low
window `[-η, η]` and in opposite far windows `∓ε i • [β i, β i + V]`, and `V + 4 η ≤ W`, then the
jumps of all three sides at `i` are at most `β i + W`. -/
lemma SidePairing.jumps_le_of_fitsWindows {ε : k.Letter → ℤˣ} {β : k.Letter → ℕ} {η V W : ℕ}
    (h : S.SidePairing S') (hW : V + 4 * η ≤ W)
    {i : k.Letter} (h_left : FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (h_right : FitsWindows η (ε i) (β i) V (S'.jumpSet i)) :
    (∀ w ∈ h.tateDualSide.jumpSet i, w ≤ β i + W) ∧
      (∀ u ∈ S.jumpSet i, u ≤ β i + W) ∧ ∀ u' ∈ S'.jumpSet i, u' ≤ β i + W := by
  refine ⟨fun w hw ↦ ?_, fun u ↦ h_left.le_add (by omega), fun u' ↦ h_right.le_add (by omega)⟩
  -- The jumps of the Tate dual side are `0` and the `-(u + u') - 1`.
  obtain rfl | ⟨u, hu, u', hu', rfl⟩ :
      w = 0 ∨ ∃ u ∈ S.jumpSet i, ∃ u' ∈ S'.jumpSet i, -(u + u') - 1 = w := by
    simpa only [mem_insert, mem_image, mem_image₂, exists_exists_and_exists_and_eq_and] using hw
  · positivity
  -- As the far windows have opposite signs, `u` and `u'` are not both below `-η`, and neither is
  -- below `-(β i + V + η)`.
  have h_sign : ((-ε i : ℤˣ) : ℤ) = -(ε i : ℤ) := Units.val_neg (ε i)
  rcases h_left u hu, h_right u' hu' with ⟨h_low | h_pos | h_neg, h_low' | h_pos' | h_neg'⟩
  all_goals omega

/-- The scheme of cuts, a chosen set of letters. Let paired sides have their jumps in the low window
`[-η, η]` and in opposite far windows `∓ε i • [β i, β i + V]`. Suppose that `η ≥ 1`, `V + 4 η ≤ W`,
that the shifts have `s i + W ≤ p n`, and that the size conditions `CutSizes` hold: `2 b` bounds all
`β i + s i + W`, `n` bounds `G / (p - 1)`, `s₀` bounds `(β i + W) / (p - 3)` for `p ≥ 5`, and `κ` is
large against the cost `X` of one of `J + 1` levels and the cost `δ` of the depth `2 b`. Let each
cut `i` be of a kind at which the cokernel is killed (`IsKillingCut`): `s i = 0` and `β + W ≤ G` at
the next `J` letters, or the chart is unramified, `p ≥ 5` and `s₀ - κ ≤ s i < β i`. Let every letter
have a cut at most `2 J + 1` steps back. Suppose also that the letters after the nearest cut share
the sign of some `i.stepBack t`, up to small far windows, or have a long gap with pivot
`i.stepBack t`. Then, for every `e ≥ 51 κ` and `c`, `c'` in the lattices `paramLattice` of the
sides, the cup product of the cocycles of `c` and `p ^ e c'` is a coboundary. -/
lemma SidePairing.isScaledCupCoboundary_of_cut_windows {cut : k.Letter → Prop} {ε : k.Letter → ℤˣ}
    {s β : k.Letter → ℕ} {η V W X δ κ b n J s₀ G ω e : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η)
    (hW : V + 4 * η ≤ W) (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (β i) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (β i) V (S'.jumpSet i))
    (h_sizes : k.CutSizes s β W X δ κ b n J s₀ G) (h_shift : ∀ i : k.Letter, s i + W ≤ p * n)
    (h_killing : ∀ i : k.Letter, cut i → i.IsKillingCut s β W J G s₀ κ)
    (h_cut_before : ∀ i : k.Letter, ∃ l ∈ Set.Ioc 0 (2 * J + 1), cut (i.stepBack l))
    (h_gap : ∀ (i : k.Letter) (l : ℕ), i.IsNearestCut cut l → ∃ t : ℕ,
      i.HasSignBefore ε β η V l (ε (i.stepBack t)) ∨ i.IsLongGap ε s β η V J s₀ ω l t)
    (he : 51 * κ ≤ e) (c : S.paramLattice) (c' : S'.paramLattice) :
    h.IsScaledCupCoboundary e c c' := by
  -- Apply the walk. At each cut both sides get a standard point over `p ^ (25 κ)`. The side whose
  -- far window at the pivot is negative leads; its stop is its own point at a plain cut, and comes
  -- from the long gap at the other cuts.
  -- The letter `i.stepBack (l i)` is the nearest cut before `i`.
  have h_nearest (i : k.Letter) : ∃ l : ℕ, l ≤ 2 * J + 1 ∧ i.IsNearestCut cut l := by
    classical
    obtain ⟨⟨h_pos, h_le⟩, h_cut⟩ := Nat.find_spec (h_cut_before i)
    exact ⟨Nat.find (h_cut_before i), h_le, h_pos, h_cut, fun a ⟨ha_pos, ha_lt⟩ ha_cut ↦
      Nat.find_min (h_cut_before i) ha_lt ⟨⟨ha_pos, ha_lt.le.trans h_le⟩, ha_cut⟩⟩
  choose l hl_le hl_nearest using h_nearest
  have hl_least (i : k.Letter) : IsLeast {a : ℕ | 0 < a ∧ cut (i.stepBack a)} (l i) :=
    ⟨⟨(hl_nearest i).pos, (hl_nearest i).cut_stepBack⟩, fun a ⟨ha_pos, ha_cut⟩ ↦
      le_of_not_gt fun ha_lt ↦ (hl_nearest i).not_cut a ⟨ha_pos, ha_lt⟩ ha_cut⟩
  have h_kill (i : k.Letter) (hi : cut i) : h.tateDualSide.KillsCokernel i κ (s i) :=
    killsCokernel_of_isKillingCut h_sizes
      (fun j ↦ (h.jumps_le_of_fitsWindows hW (hU j) (hU' j)).left) (h_killing i hi)
  -- The standard points of a side `R`; they also have the depth that a plain cut asks.
  have h_points {R : PairingSide O} {σ : k.Letter → ℤˣ}
      (hR : ∀ i : k.Letter, FitsWindows η (σ i) (β i) V (R.jumpSet i)) (d : R.paramLattice) :
      ∃ x : k.Letter → R.extensionLattice.Ambient,
        (∀ i, cut i → x i ∈ R.pointsOver d i (25 * κ) (cutOrders (s i) η (l i))
          (standardDepth (s i) η (l i + 1))) ∧
        ∀ i, cut i →
          x i ∈ R.pointsOver d i (25 * κ) (raisedOrdersAtZero (-η))
            (plainDepth (s i) η (l i) η) := by
    choose! x hx using fun i hi ↦
      pointsOver_cutOrders_nonempty hη hW hR h_sizes (h_shift i) (h_killing i hi) (hl_le i) d
    exact ⟨x, hx, fun i hi ↦
      mem_pointsOver_plainDepth_of_cutOrders (hR i) (h_killing i hi) (hx i hi)⟩
  obtain ⟨x, hx, hx_plain⟩ := h_points hU c
  obtain ⟨x', hx', hx'_plain⟩ := h_points hU' c'
  refine h.isScaledCupCoboundary_of_stops cut l s x x' hl_least h_kill
    (fun i hi ↦ mem_standardPoints_of_plainDepth (hx_plain i hi))
    (fun i hi ↦ mem_standardPoints_of_plainDepth (hx'_plain i hi)) (fun i hi ↦ ?_) (by omega)
  have h_before : cut (i.stepBack (l i)) := (hl_nearest i).cut_stepBack
  obtain ⟨t, h_plain | h_long⟩ := h_gap i (l i) (hl_nearest i)
  · exact h.exists_stop_of_hasSignBefore hU hU' (hl_nearest i).pos (h_kill i hi) h_plain
      (hx_plain i hi) (hx'_plain i hi) (hx_plain _ h_before) (hx'_plain _ h_before)
  · -- The cut before a long gap has shift `0`.
    have h_kill_before := h_kill _ h_before
    have hx_before := hx _ h_before
    have hx'_before := hx' _ h_before
    rw [h_long.shift_eq_zero] at h_kill_before hx_before hx'_before
    exact h.exists_stop_of_isLongGap hη hW hU hU' h_sizes (h_shift i) (hl_le i)
      (h_killing _ h_before) h_kill_before h_long (hx i hi) (hx' i hi) hx_before hx'_before

/-- On an unramified chart the ramification index `k.e` is `1`, so `8 e ≤ p ^ 2` if `p ≥ 3`. -/
lemma _root_.GRHReadable.New.Lift.KummerChart.IsUnramified.eight_mul_e_le_sq (hk : k.IsUnramified)
    (hp : 3 ≤ p) : 8 * k.e ≤ p ^ 2 := by
  calc 8 * k.e ≤ 3 ^ 2 := by simp [hk.right.1]
    _ ≤ p ^ 2 := pow_le_pow_left' hp 2

/-- The size conditions `CutSizes` of the scheme of cuts with `J = 1`, on an unramified chart with
`p ≥ 7`. Here `β i` is the start of the far window of the jumps at the letter `i` and `s i` its
shift, the pole order at `E` allowed if `i` is a cut; let `β i ≤ b` and `s i ≤ ⌊b / p⌋ - 7 K`. Let
`b < K p ^ 2`, `2 G < K p` and `W ≤ K`. Then they hold with the costs
`X = 3 K + ⌊log_p (2 (b + W))⌋` and `δ = 4 K`, with `κ = 12 (2 X + δ) + 1`, `n = K` and
`s₀ = ⌊b / p⌋ + 12 K`, and with `b + W` and `G + W` in place of `b` and `G`. -/
lemma _root_.GRHReadable.New.Lift.KummerChart.cutSizes_of_isUnramified {s β : k.Letter → ℕ} {W b G K : ℕ}
    (hk : k.IsUnramified) (hp : 7 ≤ p)
    (hβ_le : ∀ i : k.Letter, β i ≤ b) (hs_le : ∀ i : k.Letter, s i ≤ b / p - 7 * K)
    (hbK : b < K * p ^ 2) (hGK : 2 * G < K * p) (hWK : W ≤ K) :
    k.CutSizes s β W (3 * K + p.log (2 * (b + W))) (4 * K)
      (12 * (2 * (3 * K + p.log (2 * (b + W))) + 4 * K) + 1) (b + W) K 1 (b / p + 12 * K)
      (G + W) := by
  obtain ⟨he_one, h_different⟩ := hk.right
  have hK_pos : 0 < K := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hGK)
  have hK_seven : K * 7 ≤ K * p := mul_le_mul_right hp K
  exact
    { le_cost := by
        rw [h_different]
        omega
      cost_lt := by omega
      ramification_mul_le := by
        have hK_sq : K ≤ K * p ^ 2 := Nat.le_mul_of_pos_right K (by positivity)
        calc k.e * (2 * (b + W)) = 2 * (b + W) := by rw [he_one, one_mul]
          _ ≤ p ^ (1 + 1) * (4 * K) := by lia
      ramification_le := hk.eight_mul_e_le_sq (by omega)
      far_le i :=
        calc β i + s i + W ≤ b + (b / p - 7 * K) + W := by grw [hβ_le i, hs_le i]
          _ ≤ b + b + W := by grw [Nat.sub_le, Nat.div_le_self]
          _ ≤ 2 * (b + W) := by omega
      thin_le := by
        rw [Nat.sub_one_mul, mul_comm p K]
        omega
      far_le_of_five_le _ i := by
        -- `b - (p - 3) (b / p) < 3 (b / p) + p ≤ 4 p K`
        have h_lt_div : b < b / p * p + p := b.lt_div_mul_add (by omega)
        have h_div_lt : b / p < K * p := Nat.div_lt_of_lt_mul (by lia)
        have hpK : p ≤ K * p := Nat.le_mul_of_pos_left p hK_pos
        have h_expand : (p - 3) * (b / p + 12 * K) + 3 * (b / p + 12 * K) =
            b / p * p + 12 * (K * p) := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
          ring
        grw [hβ_le i]
        omega }

/-- A long gap of length `2`, on an unramified chart with `p ≥ 7`. Let the far window of the jumps,
of width `V` beside the low window `[-η, η]`, start at `b` at `i`, and at `G` with
`G + 7 K ≤ ⌊b / p⌋` at the letter before `i`, which has the opposite sign; let `s`, the shift, be
`0` at the letter two steps back. If `b < K p ^ 2` and `V + 4 η ≤ W ≤ K`, then the gap is long with
`J = 1`, `s₀ = ⌊b / p⌋ + 12 K` and `ω = G + W`: the windows before `i` end at or below `ω`, and `b`
exceeds `s₀ + ω (1 + p)`. -/
lemma _root_.GRHReadable.New.Lift.KummerChart.Letter.isLongGap_two_zero {ε : k.Letter → ℤˣ}
    {s β : k.Letter → ℕ} {η V W b G K : ℕ} (hk : k.IsUnramified) (hp : 7 ≤ p)
    {i : k.Letter} (hβ_pivot : β i = b) (hβ_prev : β (i.stepBack 1) = G)
    (h_shift : s (i.stepBack 2) = 0) (h_sign : ε (i.stepBack 1) ≠ ε (i.stepBack 0))
    (hG_le : G + 7 * K ≤ b / p) (hbK : b < K * p ^ 2) (hW : V + 4 * η ≤ W) (hWK : W ≤ K) :
    i.IsLongGap ε s β η V 1 (b / p + 12 * K) (G + W) 2 0 := by
  -- The left side is at most `(p + 2) (b / p) - (6 p - 6) K`, which is less than `b`.
  have h_lt_pivot : b / p + 12 * K + (G + W) * (1 + p) < b := by
    have hK_seven : K * 7 ≤ K * p := mul_le_mul_right hp K
    have h_div_le : b / p * p ≤ b := b.div_mul_le_self p
    have h_div_lt : b / p < K * p := Nat.div_lt_of_lt_mul (by lia)
    have h_mul : (G + W + 6 * K) * (1 + p) ≤ b / p * (1 + p) := Nat.mul_le_mul_right _ (by omega)
    lia
  have h_prev (a : ℕ) (ha : a < 2) (ha_ne : a ≠ 0) : a = 1 := by omega
  exact
    { isUnramified := hk
      five_le := by omega
      shift_eq_zero := h_shift
      pivot_add := rfl
      lt_far_pivot := by simpa [sum_range_succ, hβ_pivot] using h_lt_pivot
      sign_ne_or_far_le a ha ha_ne := .inl (by rwa [h_prev a ha ha_ne])
      low_le := by omega
      far_le a ha ha_pos := by grind [h_prev a ha ha_pos.ne'] }

/-- Frobenius sends the letter `a + 1` steps before `i` to the letter `a` steps before `i`. -/
lemma _root_.GRHReadable.New.Lift.KummerChart.Letter.letterFrob_stepBack_succ (i : k.Letter) (a : ℕ) :
    k.letterFrob (i.stepBack (a + 1)) = i.stepBack a := by
  simp [pow_succ]

/-- Suppose `cut` holds at every letter `i` with `T i` and at every letter `i` with
`¬T (k.letterFrob i)`, where `k.letterFrob` sends a letter `x` to `x ^ p`. Then `cut (i.stepBack 1)`
or `cut (i.stepBack 2)` holds, that is, `cut` holds at one of the two letters before `i`. -/
lemma _root_.GRHReadable.New.Lift.KummerChart.Letter.cut_stepBack_one_or_two {cut T : k.Letter → Prop}
    (h_cut_thick : ∀ i : k.Letter, T i → cut i)
    (h_cut_thin : ∀ i : k.Letter, ¬T (k.letterFrob i) → cut i) (i : k.Letter) :
    cut (i.stepBack 1) ∨ cut (i.stepBack 2) := by
  by_cases h_thick : T (i.stepBack 1)
  · exact .inl (h_cut_thick _ h_thick)
  · exact .inr (h_cut_thin _ (by rwa [i.letterFrob_stepBack_succ 1]))

/-- On an unramified chart with `p ≥ 7`, let the far windows start at `b` at the b-letters (those
with `T`) and at `G` at the others, the thin ones. Let the shifts be at most `⌊b / p⌋ - 7 K`, and
`0` at the letters with a thin successor, where `0 < G`, `b < K p ^ 2` and `V + 4 η ≤ W ≤ K`. The
cuts are the letters whose shift is less than the start of their far window; let the b-letters and
the letters with a thin successor be cuts. If `i.stepBack l` is the nearest cut before `i`, then
each of the `l` letters after it has the sign of `i` or a far window that ends at or below `η`
(`HasSignBefore`), or there is a long gap with pivot `i` (pivot index `0`): its window starts beyond
`s₀ + ω (1 + p)`, for `s₀ = ⌊b / p⌋ + 12 K` and `ω = G + W`, and the letter before has the opposite
sign. -/
lemma _root_.GRHReadable.New.Lift.KummerChart.Letter.IsNearestCut.hasSignBefore_or_isLongGap_of_two_sizes
    {T : k.Letter → Prop} {ε : k.Letter → ℤˣ} {s β : k.Letter → ℕ} {η V W b G K : ℕ}
    {i : k.Letter} {l : ℕ} (h_nearest : i.IsNearestCut (fun i' : k.Letter ↦ s i' < β i') l)
    (hk : k.IsUnramified) (hp : 7 ≤ p) (hβ_thick : ∀ i : k.Letter, T i → β i = b)
    (hβ_thin : ∀ i : k.Letter, ¬T i → β i = G) (hs_le : ∀ i : k.Letter, s i ≤ b / p - 7 * K)
    (hs_thin_succ : ∀ i : k.Letter, ¬T (k.letterFrob i) → s i = 0)
    (h_cut_thick : ∀ i : k.Letter, T i → s i < β i)
    (h_cut_thin_succ : ∀ i : k.Letter, ¬T (k.letterFrob i) → s i < β i)
    (hG_pos : 0 < G) (hbK : b < K * p ^ 2) (hW : V + 4 * η ≤ W) (hWK : W ≤ K) :
    i.HasSignBefore ε β η V l (ε (i.stepBack 0)) ∨
      i.IsLongGap ε s β η V 1 (b / p + 12 * K) (G + W) l 0 := by
  have hl_le : l ≤ 2 := by
    by_contra hl_gt
    obtain h_one | h_two := i.cut_stepBack_one_or_two h_cut_thick h_cut_thin_succ
    · exact h_nearest.not_cut 1 (by grind) h_one
    · exact h_nearest.not_cut 2 (by grind) h_two
  by_cases h_opposite : l = 2 ∧ ε (i.stepBack 1) ≠ ε (i.stepBack 0)
  · -- The letter before `i` is not a cut, so it is not a b-letter and `i` is a b-letter.
    obtain ⟨rfl, h_sign⟩ := h_opposite
    have h_not_cut : ¬s (i.stepBack 1) < β (i.stepBack 1) := h_nearest.not_cut 1 (by simp)
    have h_prev_thin : ¬T (i.stepBack 1) := mt (h_cut_thick _) h_not_cut
    have h_thick : T i := by
      by_contra h_thin
      exact h_not_cut (h_cut_thin_succ _ (by rwa [i.letterFrob_stepBack_succ 0]))
    -- As that letter is not a cut, `0 < G ≤ s (i.stepBack 1) ≤ b / p - 7 K`.
    have hβ_prev : β (i.stepBack 1) = G := hβ_thin _ h_prev_thin
    have hG_le : G + 7 * K ≤ b / p := by grind [hs_le (i.stepBack 1)]
    have h_shift : s (i.stepBack 2) = 0 := hs_thin_succ _ (by rwa [i.letterFrob_stepBack_succ 1])
    exact .inr (Letter.isLongGap_two_zero hk hp (hβ_thick i h_thick) hβ_prev h_shift h_sign
      hG_le hbK hW hWK)
  · refine .inl fun r hr ↦ .inl ?_
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · rfl
    · exact by_contra fun h_sign ↦ h_opposite ⟨by omega, h_sign⟩

/-- Let the Kummer chart `k` over `Γ` be unramified, and let the fixed prime `p` be at least `7`.
Let the sides `S`, `S'`, paired by `h`, have their jumps at each letter `i` in `[-η, η]` and in
opposite far windows of signs `∓ε i` and width `V`, which start at `b` at the b-letters (those with
`T i`) and at `G` at the others, where `0 < G ≤ b`, `η ≥ 1` and `V + 4 η ≤ W`. If `b < K p ^ 2`,
`2 G < K p` and `W ≤ K`, then the cup product of the cocycles `S.cocycleMap c` and `p ^ (10⁴
(K + ⌊log_p (2 (b + W))⌋)) • S'.cocycleMap c'` is a coboundary. -/
lemma SidePairing.isScaledCupCoboundary_any_pattern {T : k.Letter → Prop} [DecidablePred T]
    {ε : k.Letter → ℤˣ} {η V W b G K : ℕ} (h : S.SidePairing S') (hη : 1 ≤ η) (hW : V + 4 * η ≤ W)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (if T i then b else G) V (S.jumpSet i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (if T i then b else G) V (S'.jumpSet i))
    (hk : k.IsUnramified) (hp : 7 ≤ p) (hG_pos : 0 < G) (hGb : G ≤ b) (hbK : b < K * p ^ 2)
    (hGK : 2 * G < K * p) (hWK : W ≤ K) (c : S.paramLattice) (c' : S'.paramLattice) :
    h.IsScaledCupCoboundary (10 ^ 4 * (K + p.log (2 * (b + W)))) c c' := by
  -- Apply `isScaledCupCoboundary_of_cut_windows` with `J = 1`. A letter whose successor is a
  -- b-letter has shift `b / p - 7 K`, the others have shift `0`; the cuts are the letters with
  -- `s i < β i`.
  let β (i : k.Letter) : ℕ := if T i then b else G
  let s (i : k.Letter) : ℕ := if T (k.letterFrob i) then b / p - 7 * K else 0
  let X : ℕ := 3 * K + p.log (2 * (b + W))
  let κ : ℕ := 12 * (2 * X + 4 * K) + 1
  let s₀ : ℕ := b / p + 12 * K
  have hβ_thick (i : k.Letter) (hi : T i) : β i = b := ite_eq_left hi
  have hβ_thin (i : k.Letter) (hi : ¬T i) : β i = G := ite_eq_right hi
  have hβ_le (i : k.Letter) : β i ≤ b := by grind
  have hs_thin_succ (i : k.Letter) (hi : ¬T (k.letterFrob i)) : s i = 0 := ite_eq_right hi
  have hs_le (i : k.Letter) : s i ≤ b / p - 7 * K := by grind
  have h_sizes : k.CutSizes s β W X (4 * K) κ (b + W) K 1 s₀ (G + W) :=
    cutSizes_of_isUnramified hk hp hβ_le hs_le hbK hGK hWK
  have h_shift (i : k.Letter) : s i + W ≤ p * K := by
    have hK_seven : 7 * K ≤ p * K := Nat.mul_le_mul_right K hp
    have h_div_lt : b / p < p * K := Nat.div_lt_of_lt_mul (by lia)
    calc s i + W ≤ b / p - 7 * K + K := Nat.add_le_add (hs_le i) hWK
      _ ≤ p * K := by omega
  -- A cut with a thin successor has shift `0`; one whose successor is a b-letter has
  -- `s₀ ≤ s i + 19 K`.
  have h_killing (i : k.Letter) (hi : s i < β i) : i.IsKillingCut s β W 1 (G + W) s₀ κ := by
    by_cases h_thick : T (k.letterFrob i)
    · refine .of_isUnramified hi hk (by omega) ?_
      simp only [s, ite_eq_left h_thick]
      omega
    · refine .of_thin (hs_thin_succ i h_thick) fun t ht ↦ ?_
      obtain rfl : t = 1 := by simpa using ht
      rw [pow_one, hβ_thin _ h_thick]
  -- Thick letters are cuts, and so are the letters with a thin successor.
  have h_cut_thick (i : k.Letter) (hi : T i) : s i < β i :=
    calc s i ≤ b / p := (hs_le i).trans (Nat.sub_le _ _)
      _ < b := Nat.div_lt_self (hG_pos.trans_le hGb) (by omega)
      _ = β i := (hβ_thick i hi).symm
  have h_cut_thin_succ (i : k.Letter) (hi : ¬T (k.letterFrob i)) : s i < β i :=
    calc s i < G := by rwa [hs_thin_succ i hi]
      _ ≤ β i := by grind
  have h_cut_before (i : k.Letter) :
      ∃ l ∈ Set.Ioc 0 (2 * 1 + 1), s (i.stepBack l) < β (i.stepBack l) :=
    (i.cut_stepBack_one_or_two h_cut_thick h_cut_thin_succ).elim (⟨1, by simp, ·⟩) (⟨2, by simp, ·⟩)
  have h_gap (i : k.Letter) (l : ℕ) (h_nearest : i.IsNearestCut (fun i' ↦ s i' < β i') l) :
      ∃ t : ℕ, i.HasSignBefore ε β η V l (ε (i.stepBack t)) ∨
        i.IsLongGap ε s β η V 1 s₀ (G + W) l t :=
    ⟨0, h_nearest.hasSignBefore_or_isLongGap_of_two_sizes hk hp hβ_thick hβ_thin hs_le hs_thin_succ
      h_cut_thick h_cut_thin_succ hG_pos hbK hW hWK⟩
  have h_exponent : 51 * κ ≤ 10 ^ 4 * (K + p.log (2 * (b + W))) := by lia
  exact h.isScaledCupCoboundary_of_cut_windows hη hW hU hU' h_sizes h_shift h_killing h_cut_before
    h_gap h_exponent c c'

end PairingSide

end SparseThickLetters

end New.Lift.KummerChart
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CupOrthogonalityBounds
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- Let `Γ → Gp p` be an open embedding, and let the root `ζ` assign the embeddings of `O` to the
letters of the chart `k`. Let `k` be unramified, `p ≥ 7`, `η ≥ 1` and `V + 4 η ≤ M`. Let `L` be
crystalline with jumps in `U'`, where `U` and `U'` lie at each letter in `[-η, η]` and in opposite
far windows of width `V`, which start at `b` at the b-letters (those with `IsBLetter i`) and at `G`
at the others, with `0 < G ≤ b`. If `b < K p ^ 2`, `2 G < K p` and `M ≤ K`, then
`p ^ (10⁴ (K + ⌊log_p (2 (b + M))⌋))` times any crystalline cocycle of `L` is orthogonal under cup
products to the crystalline cocycles of the crystalline lattices with jumps in `U`. -/
lemma KummerChart.hasCupExponent_any_pattern [TopologicalSpace Γ] (k : KummerChart Γ)
    (ζ : k.LetterRoot O) (ho : IsOpenEmbedding Γ.overGp.toGp) (hk : k.IsUnramified) (hp : 7 ≤ p)
    {η V M G b K : ℕ} {IsBLetter : k.Letter → Prop} [DecidablePred IsBLetter] {ε : k.Letter → ℤˣ}
    (hη : 1 ≤ η) (hM : V + 4 * η ≤ M) (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ i : k.Letter,
      FitsWindows η (-ε i) (if IsBLetter i then b else G) V (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (ε i) (if IsBLetter i then b else G) V (k.letterJumps ζ U' i))
    (hG_pos : 0 < G) (hGb : G ≤ b) (hbK : b < K * p ^ 2) (hGK : 2 * G < K * p) (hMK : M ≤ K) :
    HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 4 * (K + p.log (2 * (b + M)))) :=
  fun x hx ↦ k.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary ζ ho le_top le_rfl hL _ ⟨x, hx⟩
    fun _ _ P c ↦
    P.isScaledCupCoboundary_any_pattern hη hM hU hU' hk hp hG_pos hGb hbK hGK hMK c ⟨x, hx⟩

end New.Lift
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.CrystallineCocycles
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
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

end New.Selmer

/-!
## The defect of a crystalline lattice with jumps in a window

`New.Lift.FitsWindows η ε b W U` says that the jump set `U` lies in the union of the low window
`[-η, η]` and the far window `ε [b, b + W]`.
-/

section CrystallineBound

open _root_.GRHReadable.New _root_.GRHReadable.New.Lift _root_.GRHReadable.Nat _root_.Nat _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Period _root_.Real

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

/-- The exponent for large primes `ℓ > Q` and large loss `v ≥ h³`. Let `Γ → G_ℓ` be an open
embedding and `ℓ ≥ 7`. The hypothesis `h_sizes` is the list of inequalities `Q² ≪ h`, `m ≪ h`,
`W Q ≪ h`, `h³ ≪ G`, `h³ G ≪ b`, `Q η ≪ h³`, `2 log (4 b) < m` and `δ < η`. `InClass ⊤ ⊥ U` is the
class of crystalline lattices whose Hodge–Tate jumps at each embedding `g` of `O` lie in `U g`; let
`L` lie in the class for `U'`. Let `k` be a Kummer chart of `Γ`, unramified. The letters `i` of `k`
are the units of `𝔽_{ℓ^f}`; `ζ` in `O` has `ζ ^ (ℓ ^ f - 1) = 1`, and `k.letterJumps ζ U i` is the
union of `{0}` and the sets `U g` for the embeddings `g : O → ℂ_ℓ` such that `g ζ` is the
Teichmüller root of unity of `i`. At each letter let the jumps from `U` and `U'` lie in the union of
`[-η, η]` and the far windows `-s i · [a, a + W]` and `s i · [a, a + W]`, where `a = b + δ` if `T i`
holds and `a = G + δ` otherwise. If `2 b < ℓ (v + 1)` and `2 v < (K + 1) Q`, then `ℓ ^ (10⁴ K m)`
times any crystalline cocycle of `L` is orthogonal under cup products to the class for `U`. -/
lemma New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le_oai {ℓ : ℕ} [ThePrime ℓ]
    [Γ : GroupOverGp ℓ] [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h G b δ η W v K : ℕ} {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : CrystallineSizes Q m h G b δ η W) {k : KummerChart Γ} (h_un : k.IsUnramified)
    (h_seven : 7 ≤ ℓ) (hℓ : Q < ℓ) (ζ : k.LetterRoot O)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    {T : k.Letter → Prop} [DecidablePred T] {s : k.Letter → ℤˣ}
    (hU : ∀ i : k.Letter,
      FitsWindows η (-s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U' i))
    (h_loss : 2 * b < ℓ * (v + 1)) (hv : h ^ 3 ≤ v) (hK : 2 * v < K * Q + Q) :
    HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 4 * (K * m)) := by
  have ⟨_, hQ, hG, (hb : 99 * (G * h ^ 3 + G) ≤ b), _, (hδ : δ < η),
    (hη : 99 * ((η + W) * Q + η + h) ≤ h ^ 3)⟩ := h_sizes
  have hQ_le : Q ≤ h ^ 3 := by omega
  -- `K` is large enough for `hasCupExponent_any_pattern`.
  have hbK : b + δ < K * ℓ ^ 2 := by nlinarith only [h_loss, hℓ, hb, hη, hδ, hv, hK, hQ_le]
  have hGK : 2 * (G + δ) < K * ℓ := by nlinarith only [h_loss, hℓ, hb, hη, hδ, hv, hK, hQ_le]
  have hWK : W + 4 * η ≤ K := by nlinarith only [hη, hv, hK, hQ_le]
  have h_exp :
      HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 4 * (K + ℓ.log (2 * (b + δ + (W + 4 * η))))) :=
    k.hasCupExponent_any_pattern ζ h_open h_un h_seven (by omega) le_rfl hL hU hU' (by omega)
      (Nat.add_le_add_right (by omega) δ) hbK hGK hWK
  have h_log : ℓ.log (2 * (b + δ + (W + 4 * η))) < m :=
    natLog_lt_of_two_mul_log_lt h_sizes.log_lt (by omega)
  have hK_pos : 1 ≤ K := by omega
  have h_add : K + ℓ.log (2 * (b + δ + (W + 4 * η))) ≤ K * m := by nlinarith only [h_log, hK_pos]
  exact h_exp.mono (Nat.mul_le_mul_left _ h_add)

end CrystallineBound
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le_oai := @GRHReadable.New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le_oai
