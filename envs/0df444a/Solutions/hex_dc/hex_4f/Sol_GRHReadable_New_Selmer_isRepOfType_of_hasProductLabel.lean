-- Prove2me | solution 1 for GRHReadable.New.Selmer.isRepOfType_of_hasProductLabel
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:12:21.318358+00:00
-- url     : https://prove2.me/submissions/08c30a22-c60d-419a-bcc8-0493dadfaa3b

import Mathlib
import Definitions.hex_9c.hex_ba.Def_GRHReadableT188
import Theorems.hex_17.hex_85.Thm_GRHReadable_New_GaloisRep_Attached_isLabelledAt

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.SelmerHypotheses
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar.HasWeight end GRHReadable.New.AutChar.HasWeight
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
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

variable {D ℓ}

/-- A chosen place (`New.Data.IsChosen`) lies above `p₀` or `p₁`. -/
lemma _root_.GRHReadable.New.Data.IsChosen.mem_placesAboveM {v : FinPlace D.E} (hv : D.IsChosen v) :
    v ∈ placesAboveM D :=
  let ⟨i, _, h_above⟩ := D.isChosen_iff.1 hv
  ⟨i, h_above⟩

/-- For a Frobenius datum `x` whose place `x.place` does not divide `ℓ`, the inverse cyclotomic
character `cyclotomicInv ℓ D.E (PadicAlgCl ℓ)` takes the value `x.place.q`, the norm of `x.place`,
at `x.frob`, a geometric Frobenius at `x.place`. -/
lemma cyclotomicInv_frob (x : FrobeniusDatum D.E) (hℓ : ↑ℓ ∉ x.place.asIdeal) :
    cyclotomicInv ℓ D.E (PadicAlgCl ℓ) x.frob = x.place.q := by
  have h_unit : x.valuationSubring.valuation (ℓ : Ω) = 1 :=
    x.isPlaceOver.valuation_natCast_eq_one_iff.2 hℓ
  simp [cyclotomicInv, ← map_inv, x.isFrob_inv.cyclotomicChar_eq ℓ h_unit]

/-! ### Avatars and the cyclotomic character -/

end New.Selmer

/-!
## The chosen places of the level places

For the level places L = `D.levelPlaces ϑ`, the chosen places of L are chosen in the sense of
`New.Data.IsChosen`, lie above p₀ or p₁ and are outside the modulus of ϑ.
-/

/-- Each chosen place of the level places `D.levelPlaces ϑ` is chosen in the sense of
`New.Data.IsChosen`. -/
lemma New.Data.isChosen_levelPlaces_chosenPlace {P : Parameters} (D : Data P) (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) : D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) := by
  obtain ⟨k, w, hw, -⟩ := i
  exact hw

namespace New.Selmer

/-!
## Hypotheses on conjugate self-dual representations for Selmer bounds

* `New.Selmer.twistError`: the number `e'_ℓ` of the twisting theorem.

`New.CoeffRing ℓ` are the rings of integers of finite Galois extensions of `ℚ_ℓ`, and
`∀ᶠ O in .atTop` means for all large ones; `New.ellVal` and `New.CoeffRing.normLength` are
normalised so that `ℓ` counts one.
-/

/-!
## The normalising character, lift settings, main summands and representations of a type

Conventions: a label is a polynomial over the residue field at a place of `O.chosenPlace`.

* `New.Selmer.normalizingAvatar`, `New.Selmer.normalizingAvatar_eq_of_isFrob_inv`,
  `New.Selmer.normalisedRep`: the normalising character, its Frobenius values, and the twist of a
  representation by it.
-/

/-!
## Lift settings, label idempotents, and split places off the level

Small facts used with a descent pair `O` (`New.DescentPair`) and a tuple `c` of polynomials over the
residue fields at the places `O.chosenPlace i`. Only `New.Selmer.IsLiftSetting.card_le` and
`New.Selmer.IsLiftSetting.isChosen_chosenPlace` assume that the tuple is a lift setting for a twist
(`New.Selmer.IsLiftSetting`). The other facts hold for any tuple `c`.

* `New.Selmer.IsLiftSetting.isSymmetric_typeProjection`,
  `New.Selmer.IsLiftSetting.typeProjection_eq_self_of_mem_range`,
  `New.Selmer.IsLiftSetting.range_typeProjection_mem_invtSubmodule`: the idempotent
  `typeProjection O c` is self-adjoint and fixes its range. Its range is stable under the Hecke
  polynomials `O.heckePolyOnForms` off the level.
-/

section AptTuples

open _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.Gf _root_.Module.End _root_.LinearMap

variable {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section Labels

variable {O : DescentPair D.E r n}
  {c : (i : O.ChosenIndex) → Polynomial (ResField (O.chosenPlace i))} {ϑ : D.Twist}

/-- If the labels `c` form a lift setting for the twist `ϑ` (`New.Selmer.IsLiftSetting`), every
place `O.chosenPlace i` of the descent pair is chosen in the sense of `New.Data.IsChosen`. -/
lemma IsLiftSetting.isChosen_chosenPlace (hc : IsLiftSetting O c ϑ) (i : O.ChosenIndex) :
    D.IsChosen (O.chosenPlace i) := by
  obtain ⟨j, hj⟩ : O.chosenPlace i ∈ Set.range (D.levelPlaces ϑ).chosenPlace := by
    rw [← hc.toLevelPlaces_eq]
    exact Set.mem_range_self i
  exact hj.subst (D.isChosen_levelPlaces_chosenPlace ϑ j)

end Labels

end AptTuples

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.AttachedRepresentations
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lift settings and conjugate self-duality of attached Galois representations

This file shows that good tuples of labels form lift settings with the descent pairs of the data.
It also shows that, for a main pair, the constant label `X - 1` forms a lift setting for the lift
from `U(1)`. It bounds the `ℓ`-adic valuation of `p_i ^ d - 1` and gives basic facts on lattices
in a representation. It proves that representations attached to Hecke eigenforms are conjugate
self-dual. It also shows that representations of a type arise from labelled eigenforms and are
preserved by twisting with avatars.

## Main definitions and results

* `New.Selmer.isConjSelfDual_of_attached`: a Galois representation `r` of rank `n` attached to a
  Hecke eigenform (`New.GaloisRep.Attached`) satisfies `New.Selmer.IsConjSelfDual`. In particular,
  tr r(g^c) = χ(g)^(n-1) tr r(g⁻¹) with χ = `New.Selmer.cyclotomicInv`. The Hecke operators at w and
  w̄ are dual (`New.heckeSplit_dual`), which gives the relation for most Frobenii. It passes to
  every g along the filter `New.mostFrobeniiAt`.
* `New.Selmer.isRepOfType_of_hasProductLabel`: the representation attached to a labelled eigenform
  is a representation of a type.

Notions from other files:
* `New.Data.descentPair`: The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r,
  V = I_{r+t}, the character μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`.
* `New.Data.CriticalPair.IsMainPair`: A pair `p = (p.character, z)` with `p.character` of weight
  `-c` is a main pair for `j` if the index type `RankOneIndex z` has `2 z` elements and `2 ≤ z`
  (`HasLiftRank`), `m < z ≤ r`, `1 ≤ j ≤ m`, the tame part of `p.character` is `D.chiMLocal ^ j`
  (`D.chiMLocal` the tame character of the data), and `w_j + r - t ≤ c ≤ w_j` at every infinite
  place, with `w_j = D.liftWeight j`.
* `New.Selmer.IsConjSelfDual`: `R` is continuous, has non-degenerate trace form, and is conjugate
  self-dual up to twist on traces, tr R(g^c) = χ(g)^(t-1) tr R(g⁻¹), with `g^c = c g c`
  (`New.conjGal`) and χ = `New.Selmer.cyclotomicInv`.
* `New.Selmer.IsLiftSetting`: the descent pair `O` with the labels `c` is a lift setting for the
  twist `ϑ`.
* `New.Selmer.IsRepOfType`: `R` is a conjugate self-dual representation of level `S`, and inertia
  at the chosen places acts through the roots of the labels `c`.

## Relation to the literature

For sources see `Lib.GaloisRep.Main.OddRank`, `Lib.PadicHodge.Crystalline.Regularity` and
`New.Congruences.GaloisRepresentations.RowsFromEigensystems`.
-/

noncomputable section

/-! ## Conjugate self-duality of attached representations -/

section ConjugateSelfDual

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Filter _root_.Fintype _root_.GRHReadable.New.GaloisRep

/-- Let a nonzero `f` in rank `k + 1` be spherical at the split place `w` with Hecke polynomial
`Q w` and at `star w` with Hecke polynomial `Q (star w)` (`New.HasHeckePolyAt`). Then the constant
coefficient of `Q w` times the `k`-th coefficient of `Q (star w)` is `q ^ k` times the linear
coefficient of `Q w`, where `q` is the order of the residue field at `w`. -/
lemma New.Selmer.coeff_zero_mul_coeff_star {P : Parameters} {D : Data P} {n M : Type} [Fintype n]
    [DecidableEq n] {f : Gf D.E n → M → ℂ} (hf : f ≠ 0) {Q : FinPlace D.E → ℂ[X]} {k : ℕ}
    (h_card : card n = k + 1) {w : FinPlace D.E}
    (hQw : ∃ hw : star w ≠ w, HasHeckePolyAt f w hw (Q w))
    (hQw_star : ∃ hw' : star (star w) ≠ star w, HasHeckePolyAt f (star w) hw' (Q (star w))) :
    (Q w).coeff 0 * (Q (star w)).coeff k = w.q ^ k * (Q w).coeff 1 := by
  -- `s j` and `u j` are the eigenvalues of the `j`-th Hecke operators at `w` and at `star w`.
  obtain ⟨hw, h_sph, s, hQs, hs⟩ := hQw
  obtain ⟨hw', h_sph', u, hQu, hu⟩ := hQw_star
  let σ := rightRegular ℂ (Gf D.E n) (M → ℂ)
  -- By `heckeSplit_dual`, for `card n = i + j` the `i`-th operator at `star w` followed by the
  -- scalar matrix `uniformizer w` is the `j`-th operator at `w`. For `i = 0` that scalar acts on
  -- `f` by `s (k + 1)`; then `i = 1` relates the eigenvalues.
  have h_rel (i j : ℕ) : card n = i + j →
      σ (ofSplitPlace hw (.scalar n (uniformizer w))) (heckeSplit σ hw' i f) =
        heckeSplit σ hw j f :=
    heckeSplit_dual hw i j h_sph (v_uniformizer _)
  have h_top := h_rel 0 (k + 1) (by omega)
  rw [heckeSplit, heckeGL_zero ((mem_sphericalAt_iff _).1 h_sph')] at h_top
  have h_one : u 1 * s (k + 1) = s k := by
    simpa [σ, smul_left_inj, smul_smul, hf, h_top, hs, hu] using h_rel 1 k (by omega)
  have h_zero : (Q w).coeff 0 = (-1) ^ (k + 1) * (w.q : ℂ) ^ (k + k.choose 2) * s (k + 1) := by
    simp [hQs, h_card, Nat.choose]
  have h_first : (Q w).coeff 1 = (-1) ^ k * (w.q : ℂ) ^ k.choose 2 * s k := by
    simp [hQs, h_card]
  have h_star : (Q (star w)).coeff k = -u 1 := by simp [hQu, h_card]
  rw [h_zero, h_first, h_star, ← h_one]
  ring

/-- Let f be an eigenform in rank n for the system Q of Hecke polynomials (`New.IsEigenform`), and
let r be an ℓ-adic Galois representation attached to Q. Then r satisfies
`New.Selmer.IsConjSelfDual`: it is continuous, has non-degenerate trace form, and is conjugate
self-dual on traces, tr r(cgc) = cyc(g)^{1−n} tr r(g⁻¹) for all g, with c complex conjugation and
cyc the cyclotomic character. -/
lemma New.Selmer.isConjSelfDual_of_attached {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters}
    {D : Data P} {n M : Type} [Fintype n] [DecidableEq n] {f : Gf D.E n → M → ℂ}
    {Q : FinPlace D.E → ℂ[X]} {r : GalRep ℓ D.E n} (h_eigen : IsEigenform f Q)
    (hr : Attached Q r) : IsConjSelfDual (card n) r := by
  -- With `card n = k + 1`, compare the coefficients of degree `0`, `1` and `k`, first for the
  -- Hecke polynomials at `w` and `star w`, then, in the limit, for characteristic polynomials.
  refine ⟨hr.continuous, hr.isTraceNondeg, fun g ↦ ?_⟩
  rcases h_card : card n with _ | k
  · -- In rank `0` both traces vanish.
    simp_all [card_eq_zero_iff]
  -- `conjGal` is a homeomorphism that carries Frobenius elements at `w` to Frobenius elements at
  -- `star w`, so `r`, read through `conjGal`, is attached to the system `w ↦ Q (star w)`.
  have h_open : Topology.IsOpenEmbedding (conjGal (E := D.E)) :=
    (Homeomorph.mk ⟨_, _, conjGal_conjGal, conjGal_conjGal⟩).isOpenEmbedding
  have h_conj : Attached (fun w : FinPlace D.E ↦ Q (star w)) r conjGal := by
    refine ⟨hr.continuous, hr.isTraceNondeg, h_open.isOpenMap, fun η hη ↦ ?_⟩
    refine (eventually_mostFrobenii_of_isOpenEmbedding h_open star
      (hr.eventually_norm_coeff_le hη)).mono fun y hy x hx ↦ ?_
    -- If `conjGal x` is Frobenius at `y.place`, then `x` is Frobenius at `star y.place`.
    let y' : FrobeniusDatum D.E :=
      ⟨star y.place, conjPlace y.valuationSubring, x, by simp [y.prime_q],
        y.isPlaceOver.conjPlace_star, by simpa [← hx] using y.isFrob_inv.conjPlace_conjGal⟩
    exact hy y' (by simp [y']) hx x rfl
  -- For most Frobenius elements `w` is prime to `ℓ`, so `cyclotomicInv` takes the value `w.q`, and
  -- `coeff_zero_mul_coeff_star` applies.
  have h_ev : ∀ᶠ y in mostFrobenii D.E, ιℓ ((Q y.place).coeff 0) * ιℓ ((Q (star y.place)).coeff k) =
      cyclotomicInv ℓ _ (PadicAlgCl ℓ) y.frob ^ k * ιℓ ((Q y.place).coeff 1) := by
    refine eventually_mostFrobenii
      (h_eigen.2.and <| (eventually_notMem_star_notMem ℓ ∅).and
        (star_injective.tendsto_cofinite h_eigen.2))
      fun y ⟨h_eig, ⟨_, _, hℓ⟩, h_eig'⟩ ↦ ?_
    have h_coeff := congrArg ιℓ
      (coeff_zero_mul_coeff_star h_eigen.1 h_card (h_eig y.prime_q) (h_eig' (by simp [y.prime_q])))
    simpa [cyclotomicInv_frob y hℓ] using h_coeff
  -- Along Frobenius elements tending to `g`, the coefficients tend to those of the characteristic
  -- polynomials.
  have h_lim : (r g).val.charpoly.coeff 0 * (r (conjGal g)).val.charpoly.coeff k =
      cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ k * (r g).val.charpoly.coeff 1 := by
    have h_left := h_conj.tendsto_charpoly_coeff (conjGal g) k
    rw [conjGal_conjGal] at h_left
    exact tendsto_nhds_unique_of_eventuallyEq ((hr.tendsto_charpoly_coeff g 0).mul h_left)
      ((tendsto_mostFrobeniiAt fun x : Gal(Ω/D.E) ↦ cyclotomicInv ℓ D.E (PadicAlgCl ℓ) x ^ k).mul
        (hr.tendsto_charpoly_coeff g 1))
      (h_ev.filter_mono inf_le_left)
  -- Up to sign these coefficients are `det (r g)`, the trace of `r (conjGal g)`, and `det (r g)`
  -- times the trace of `r g⁻¹`; the determinant cancels.
  have h_inv : (r g).val.charpoly =
      (-1) ^ card n * C (r g).val.det * (r g).val⁻¹.charpolyRev := by
    simpa using (r g⁻¹).val.charpoly_inv
  have h_zero : (r g).val.charpoly.coeff 0 = (-1) ^ (k + 1) * (r g).val.det := by
    simp [h_inv, h_card, coeff_zero_eq_eval_zero]
  have h_star : (r (conjGal g)).val.charpoly.coeff k = -(r (conjGal g)).val.trace := by
    simp [trace_eq_neg_charpoly_nextCoeff, nextCoeff, h_card]
  have h_first : (r g).val.charpoly.coeff 1 =
      (-1) ^ (k + 1) * (r g).val.det * -(r g⁻¹).val.trace := by
    rw [h_inv, h_card, ← C_1, ← C_neg, ← C_pow, ← C_mul, coeff_C_mul]
    simp
  rw [h_zero, h_star, h_first] at h_lim
  refine mul_left_cancel₀ (a := (-1) ^ (k + 1) * (r g).val.det)
    (by simp [GeneralLinearGroup.det_ne_zero]) ?_
  rw [add_tsub_cancel_right]
  linear_combination -h_lim

end ConjugateSelfDual

/-!
## Representations of a type under conjugate places, twists, and labelled eigenforms

How the property `New.Selmer.IsRepOfType` of an `ℓ`-adic Galois representation `R` arises and how it
is preserved.

* `New.Selmer.IsRepOfType.twist_avatar`: `IsRepOfType` is preserved, with shifted twist, jumps and
  labels, by twisting with the avatar of an algebraic Hecke character whose tame part is `1` off the
  chosen places.
-/

namespace New.Selmer

open _root_.NumberField _root_.NumberField.IsCMField _root_.NumberField.InfinitePlace _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.Period

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters} {D : Data P}
  {r n m : Type} [Fintype r] [DecidableEq r] [Fintype n] [Fintype m] [DecidableEq m]

omit [PadicIso ℓ] in
/-- If the trace form on the image of `R` is non-degenerate, so is that on the image of its dual
`R'`, `g ↦ (R g⁻¹)ᵀ`. -/
lemma isTraceNondeg_transpose_inv {R R' : GalRep ℓ D.E m} (h_nondeg : IsTraceNondeg R)
    (h_eq : ∀ g : AbsGal D, R' g = transposeGL (R g⁻¹)) : IsTraceNondeg R' := by
  intro x hx h_trace
  -- Transposition carries the span of the image of `R'` into that of `R`.
  have hx' : xᵀ ∈ span (PadicAlgCl ℓ) (Set.range fun g : AbsGal D ↦ (R g).val) :=
    span_mono (by simp [h_eq, -map_inv, Set.range_subset_iff])
      (apply_mem_span_image_of_mem_span (transposeLinearEquiv m m _ (PadicAlgCl ℓ)).toLinearMap hx)
  refine transpose_eq_zero.1 (h_nondeg _ hx' fun g ↦ ?_)
  simpa [h_eq, ← trace_transpose_mul x] using h_trace g⁻¹

/-- Composing a complex embedding `σ` with complex conjugation replaces each jump `u` of a weight
`κ` in rank `k` (`New.jumps`) by `k - 1 - u`. -/
lemma count_jumps_comp_star (κ : Weight D.E) (k : ℕ) (σ : D.E →+* ℂ) (u : ℤ) :
    (jumps κ k (σ.comp starRingAut.toRingHom)).count u =
      (jumps κ k σ).count (-u - -(k.pred : ℤ)) := by
  have h_conj : σ.comp starRingAut.toRingHom = ComplexEmbedding.conjugate σ :=
    Eq.symm (isConj_complexConj D.E σ)
  simp only [h_conj, jumps, Multiset.count_map, Nat.pred_eq_sub_one]
  congr! 2
  grind [Φ_mk_eq_or_star_eq, mk_conjugate_eq, Multiset.mem_range]

/-- Let `R` be conjugate dual with twist `1 - k` and of finite type at the conjugate `conjPlace A`
of the place `A`. Then (a) `R` is of finite type at `A`; (b) if `R` has the jumps of a weight `κ` in
rank `k` at the conjugate place, it has them at `A`; (c) a polynomial that kills an inertial `s` at
the conjugate place kills `conjGal s⁻¹` at `A`.

A case of the compatibility of Weil–Deligne representations and Hodge–Tate weights with duals and
conjugation (Fontaine). -/
theorem isFiniteTypeAt_and_hasJumpsAt_of_conjPlace {R : GalRep ℓ D.E m} {k : ℕ} {A : ClosurePlace}
    (h_dual : IsConjSelfDual k R) (h_fin : IsFiniteTypeAt R (conjPlace A)) :
    -- (a)
    IsFiniteTypeAt R A ∧
    -- (b)
    (∀ κ : Weight D.E, HasJumpsAt R (conjPlace A) (jumps κ k) → HasJumpsAt R A (jumps κ k)) ∧
    -- (c)
    ∀ s ∈ inertiaGroup Gal(Ω/D.E) (conjPlace A), ∀ Q : (PadicAlgCl ℓ)[X],
      PolyKillsAt R (conjPlace A) s Q → PolyKillsAt R A (conjGal s⁻¹) Q := by
  -- `R ∘ conjGal` is conjugate to the twisted dual `r'` of `R`, as both have a nondegenerate trace
  -- form and their traces agree. So it suffices to pass each local clause at the conjugate place
  -- from `R` to `r'`; above `ℓ` this uses the dot product, which pairs `r'` and `R` into a power
  -- of the cyclotomic character.
  let Rdual : GalRep ℓ D.E m := .mk' (fun g ↦ transposeGL (R g⁻¹)) (by simp [Units.ext_iff])
  let r' := twistByChar (cyclotomicCharIn _ Ω ℓ ^ k.pred)⁻¹ Rdual
  have h_nondeg : IsTraceNondeg r' :=
    (isTraceNondeg_transpose_inv (R' := Rdual) h_dual.nondeg fun g : AbsGal D ↦ rfl).twist _
  have h_normal : IsTraceNondeg (R.comp conjGal) :=
    h_dual.nondeg.comp conjGal ⟨fun _ _ _ ↦ ⟨_, conjGal_conjGal _⟩⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : GL m (PadicAlgCl ℓ), ∀ g, (r' g).1 * Pm = Pm * (R (conjGal g)).1 :=
    h_nondeg.exists_conj_of_trace_eq _ (AlgHom.id (PadicAlgCl ℓ) (Matrix m m (PadicAlgCl ℓ)))
      h_normal.hasSemiprimeSpan
      (by simp [r', Rdual, h_dual.trace_conj, Units.smul_def, cyclotomicInv])
  -- The local clauses pass from `r'` at the conjugate place to `R` at `A`.
  obtain ⟨fin_of, jump_of, poly_of⟩ :
      (IsFiniteTypeAt r' (conjPlace A) → IsFiniteTypeAt R A) ∧
      (Pm.val * Pm.inv = 1 → ∀ {rel : ℕ → ℕ → Prop} {J : (D.E →+* ℂ) → Multiset ℤ},
        JumpsRelAt r' (conjPlace A) rel (fun σ : D.E →+* ℂ ↦ J (σ.comp starRingAut.toRingHom)) →
          JumpsRelAt R A rel J) ∧
      ∀ s ∈ Set.univ, ∀ {Q : (PadicAlgCl ℓ)[X]},
        PolyKillsAt r' (conjPlace A) s Q → PolyKillsAt R A (conjGal s) Q :=
    local_clauses_of_retract (A := A) cmConj starRingAut.toRingHom (by simp) (by simp [conjGal])
      (Homeomorph.mk ⟨_, _, conjGal_conjGal, conjGal_conjGal⟩).isOpenEmbedding Filter.univ_mem
      (fun g _ ↦ hPm g) Pm.inv_val
  -- Above `ℓ`, compare `r'` and `R` on the decomposition group through the pairing.
  let dot := dotProductEquiv (PadicAlgCl ℓ) m
  have h_pair [H : PadicPlaceEmbedding D.E (conjPlace A) ℓ]
      (g : decompGroup Gal(Ω/D.E) (conjPlace A)) (x y : m → PadicAlgCl ℓ) :
      dot (decompRep r' (conjPlace A) g x) (decompRep R (conjPlace A) g y) =
        (χ g ^ (-k.pred : ℤ)).1 • dot x y := by
    simp [dot, r', Rdual, H.cyclotomicGp_eq_cyclotomicChar, mulVec_transpose, ← dotProduct_mulVec,
      @Algebra.smul_def ℤ_[ℓ], Units.smul_def]
  have h_jump (H : PadicPlaceEmbedding D.E (conjPlace A) ℓ) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ])
      (u : ℤ) :
      jump (decompRep r' (conjPlace A)) γ u = jump (decompRep R (conjPlace A)) γ (-u - -k.pred) :=
    jump_eq_of_pairing h_fin.2 dot _ h_pair
  have h_adm (H : PadicPlaceEmbedding D.E (conjPlace A) ℓ) :
      IsPotentiallyCrystalline (decompRep r' (conjPlace A)) ∧ ∀ {s Q}, IsWeilPair (H.toGp s) 0 →
        IsKilledBy (decompRep R (conjPlace A)) s 0 Q →
        IsKilledBy (decompRep r' (conjPlace A)) s⁻¹ 0 Q :=
    h_fin.2.of_pairing le_rfl _ dot h_pair
  refine ⟨fin_of ⟨fun hℓ ↦ ?_, @fun H ↦ (h_adm H).1⟩, fun κ h ↦ ?_, fun s hs Q h ↦ ?_⟩
  · -- Away from `ℓ` the cyclotomic character is trivial on inertia.
    filter_upwards [h_fin.1 hℓ] with s h_triv hs
    simp [r', Rdual, h_triv hs, cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hs hℓ, Units.ext_iff]
  · refine jump_of Pm.val_inv fun H γ τ hτ u ↦ ?_
    rw [h_jump H, ← h hτ]
    -- Conjugating the embedding replaces each jump `u` of the weight by `k - 1 - u`.
    exact count_jumps_comp_star κ k _ u
  · refine poly_of _ trivial ⟨fun hℓ ↦ ?_, @fun H _ n hn ↦ ?_⟩
    · -- Away from `ℓ`, `r' s⁻¹` is the transpose of `R s` for `s` in inertia.
      have h_transpose := congrArg transpose (h.1 hℓ)
      simpa [r', Rdual, cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hs hℓ, aeval_eq_sum_range,
        transpose_sum]
        using h_transpose
    · -- An inertial element has Weil degree `0`, so `n = 0`.
      cases (ℓ.pow_right_inj Fact.out).1
        (hn.eq_pow_of_isFrob (H.isWeilPair_zero_iff.2 (inv_mem hs)))
      apply (h_adm H).2 hn.inv (@h.2 H _ _ hn.inv)

/-- Let the descent pair `O` with some polynomials `d` form a lift setting for `ϑ`, so that the
places `O.chosenPlace i` are chosen. Let `f` be an eigenform of weight `κ` on the definite unitary
group of rank `card m`, and `R` attached to its Hecke polynomials `H`. Suppose that `f` is spherical
at every place that is off `S`, above `ℓ` or above `p₀ p₁`, except the chosen places of `O` and
their conjugates. Suppose also that the type of `f` at `O.chosenPlace i` is induced from the one
with label `c i`, a polynomial of degree `card r`, and trivial characters on blocks of sizes `t l`.
Then `R` is a representation of a type: conjugate self-dual of twist `1 - card m` and level `S`,
with the jumps of `κ`, inertia at `O.chosenPlace i` acting through the roots of
`c i * (X - 1) ^ (card m - card r)`. -/
theorem isRepOfType_of_hasProductLabel_oai {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {R : GalRep ℓ D.E m}
    {S : Set (FinPlace D.E)} {d : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}
    (h_setting : IsLiftSetting O d ϑ) {κ : Weight D.E}
    {f : Gf D.E m → WeylIndex m κ.1 → ℂ} {s : ℕ} {H : FinPlace D.E → ℂ[X]}
    (hf : f ∈ (stdSpace D.E m).forms κ) (h_eigen : IsEigenform f H) (hR : Attached H R)
    (h_spherical : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D),
      v ∉ (Set.range O.chosenPlace).conjClosure →
        f ∈ sphericalAt (rightRegular ℂ (Gf D.E m) (WeylIndex m κ.1 → ℂ)) v)
    {t : Fin s → ℕ}
    (h_prod : ∀ i : O.ChosenIndex,
      HasProductLabel f (O.isConjApart_chosenPlace.star_ne i i)
        (faithfulChar (ResField (O.chosenPlace i))) (card r) (c i) 1 t)
    [Nonempty m] :
    IsRepOfType O (card m) (jumps κ (card m))
      (fun i : O.ChosenIndex ↦ c i * (X - 1) ^ (card m - card r)) S R := by
  -- At the places over `O.chosenPlace i`: finite type, jumps, and the action of inertia through the
  -- label.
  have h_lab (i : O.ChosenIndex) {A : ClosurePlace} (hA : IsPlaceOver A (O.chosenPlace i)) :
      IsFiniteTypeAt R A ∧ HasJumpsAt R A (jumps κ (card m)) ∧
        IsLabelledAt A (faithfulChar (ResField (O.chosenPlace i))) (card r).factorial
          (PolyKillsAt R A)
          (c i * ∏ l : Fin s, (X - C (charName (faithfulChar (ResField (O.chosenPlace i)))
            (1 : MulChar (ResField (O.chosenPlace i)) ℂ)).val) ^ t l) :=
    hR.isLabelledAt hf h_eigen (h_prod i) hA
  refine ⟨⟨isConjSelfDual_of_attached h_eigen hR, fun v hv A hA ↦ ?_⟩, fun i A s a hs ↦ ?_⟩
  · obtain ⟨i, rfl⟩ | ⟨i, hi⟩ | hv' :
        v ∈ Set.range O.chosenPlace ∨
        star v ∈ Set.range O.chosenPlace ∨
        v ∉ (Set.range O.chosenPlace).conjClosure := by grind
    · -- At a chosen place, which lies above `p₀` or `p₁`, the label gives the local clauses.
      obtain ⟨h_fin, h_jump, -⟩ := h_lab i hA
      have h_above : O.chosenPlace i ∈ placesAboveM D :=
        (h_setting.isChosen_chosenPlace i).mem_placesAboveM
      exact ⟨h_fin, h_jump, fun hg ↦ (hg h_above).elim⟩
    · -- At the conjugate of a chosen place, `isFiniteTypeAt_and_hasJumpsAt_of_conjPlace` carries
      -- them over.
      have hA' : IsPlaceOver (conjPlace A) (O.chosenPlace i) := by
        simpa [hi] using hA.conjPlace_star
      obtain ⟨h_fin, h_jump, -⟩ := h_lab i hA'
      obtain ⟨h_fin', h_jump', -⟩ :=
        isFiniteTypeAt_and_hasJumpsAt_of_conjPlace (isConjSelfDual_of_attached h_eigen hR) h_fin
      have h_above : v ∈ placesAboveM D := by
        simpa [hi] using (h_setting.isChosen_chosenPlace i).mem_placesAboveM
      exact ⟨h_fin', h_jump' κ h_jump, fun hg ↦ (hg h_above).elim⟩
    · -- Elsewhere the form is spherical, and local-global compatibility `sphericalCompat_std`
      -- applies.
      obtain ⟨h_unr, h_jump, -⟩ :=
        (sphericalCompat_std v hf h_eigen).2 hR (h_spherical v hv hv') A hA
      exact ⟨(isGoodAt_iff.1 h_unr).1, h_jump, fun _ ↦ h_unr⟩
  · -- The completing characters are trivial, and their exponents add up to `card m - card r`.
    obtain ⟨-, -, h_kill⟩ := h_lab i hs.1
    obtain ⟨-, -, h_sum, -⟩ := h_prod i
    have h_label :
        c i * (X - 1) ^ (card m - card r) =
          c i * ∏ l, (X - C (charName (faithfulChar (ResField (O.chosenPlace i)))
            (1 : MulChar (ResField (O.chosenPlace i)) ℂ)).val) ^ t l := by
      simp [Finset.prod_pow_eq_pow_sum, ← h_sum]
    rw [h_label]
    exact h_kill hs

end New.Selmer

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.isRepOfType_of_hasProductLabel_oai := @GRHReadable.New.Selmer.isRepOfType_of_hasProductLabel_oai
