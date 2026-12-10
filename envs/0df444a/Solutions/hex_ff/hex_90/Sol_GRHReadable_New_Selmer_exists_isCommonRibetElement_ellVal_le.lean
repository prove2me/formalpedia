-- Prove2me | solution 1 for GRHReadable.New.Selmer.exists_isCommonRibetElement_ellVal_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:15:40.09264+00:00
-- url     : https://prove2.me/submissions/68680517-df29-47fc-9c84-8b9664b6d9a2

import Mathlib
import Definitions.hex_0c.hex_d1.Def_GRHReadableT185
import Theorems.hex_d0.hex_77.Thm_GRHReadable_New_Selmer_eventually_exists_inClass_sum_dualDefect_le
import Theorems.hex_3e.hex_b9.Thm_GRHReadable_New_Selmer_exists_isCommonRibetElement_addVal_le
import Theorems.hex_7e.hex_1e.Thm_GRHReadable_New_Selmer_exists_length_le_loss_add_crystallineSelmerLength
import Theorems.hex_af.hex_57.Thm_GRHReadable_New_Selmer_exists_tame_relations
import Theorems.hex_a6.hex_36.Thm_GRHReadable_New_Selmer_hasTriangleCost_of_isCharacterCocycle

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.CMSplittingCharacters
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# CM fields: complex conjugation, invariant ideles and splitting characters

This file treats a CM field `L` over its maximal real subfield `L⁺`. The chosen complex conjugation
`c = New.cmConj` of `Ω` acts on the Galois group `Gal(Ω/E)` of a CM field `E` by `g ↦ c g c`, and on
the places of `Ω`.

## Main definitions and results

* `New.Cohomology.upsilon_eq_quadraticIdeleChar`: on the ideles fixed by conjugation (the ideles of
  `L⁺`), a splitting character is the quadratic character `η` of `L/L⁺`
  (`New.Cohomology.quadraticIdeleChar`), which is `1` on the ideles `a z z̄` with `a = ā`
  (`New.Cohomology.IsRealTimesNorm`) and `-1` on the others.
* `New.nonempty_splittingChar`: a splitting character exists when `E` contains a primitive 5040-th
  root of unity and every root of unity of `E` is `δ / δ̄` for a unit `δ` of `𝓞 E` with
  `∏ w, Φ w δ = 1`.
* `New.artinMap_star`, `New.IsPlaceOver.conjPlace_star`, `New.IsFrob.conjPlace_conjGal`,
  `New.conjGal_mem_inertiaGroup_iff`: conjugation is compatible with the Artin map, places,
  Frobenius elements and inertia.
* `New.IsFromU1.apply_idOrConjInv`, `New.IsFromU1.eq_one_of_mem_decompGroup`,
  `New.IsFromU1.eq_one_of_mem_inertiaAbove`: a character `χ` with `χ (Art x) = η (x / x̄)`
  (`New.IsFromU1 S I χ`) is invariant under `g ↦ (c g c)⁻¹`, trivial on decomposition groups above
  `S` and unramified outside `I` and its conjugates.

Notions from other files:
* `New.SplittingChar L`: a unitary Hecke character `υ` of `L` with `υ x̄ = (υ x)⁻¹` that is
  `∏ τ, x_τ / |x_τ|` on the ideles whose finite part is a unit; `υ.atUniformizer w` is its value at
  the chosen uniformiser at the finite place `w`.
* `New.Ω`: an algebraic closure of `ℚ`; the fields `E` with a Galois group `Gal(Ω/E)` carry an
  embedding in it (`New.EmbeddedNumberField`).
* `New.IsFromU1 S I χ`: `χ` is locally constant and `χ (Art x) = η (x / x̄)` for a character `η` of
  the finite ideles that is trivial on `Eˣ` and on the ideles that are units off `S ∪ S̄` and `≡ 1`
  at the places of `I` off `S ∪ S̄`.

## Relation to the literature

Known result: Type A₀ Hecke characters and extension of a CM field's quadratic character. The
results on `New.IsFromU1` concern characters of the norm-one torus of a CM field that are tamely
ramified off `S ∪ S̄`. A splitting character extends the quadratic character and is everywhere
unramified of weight one; such an extension exists under the hypotheses of
`New.nonempty_splittingChar`, but not for every CM field. Source: A. Weil, On a certain type of
characters of the idèle-class group of an algebraic number-field, Tokyo–Nikko symposium 1955 (1956);
exposition A. Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §4.

See also `Lib.ClassField.Global.AlbertBrauerHasseNoether` and `Lib.ClassField.Places.LocalFields`.
-/

/-!
## Invariant ideles and splitting characters at inert places

Here `L⁺ = maximalRealSubfield L`, `star` (written `z ↦ z̄`) is complex conjugation on `L`, its
finite adeles `𝔸f L` and its places, `New.CMType` chooses an embedding `Φ w` for each infinite
place `w`, `New.principalIdele` is the diagonal map to the finite ideles, `adeleNorm K L` is the
norm of finite adeles from `L` to `K`, and `finAdeleIncl K L` is base change of finite adeles from
`K` to `L`. For a character `χ` of `Gal(Ω/L⁺)`, `abelianLift χ (artinMap _ b)` is its value at
the Artin symbol of the finite idele `b`, and `IsProGalois (ker χ) L Ω` says that `χ` cuts out
`L`: its kernel is `Gal(Ω/L)`. Finally `0 < c` for `c : ℂ` means that `c` is a positive real
number.
-/

/-!
## Existence of a splitting character

`New.nonempty_splittingChar` constructs a splitting character `New.SplittingChar E` of a CM field
`E` that contains a primitive 5040-th root of unity (`New.HasPrimitiveRoot5040`) and in which every
root of unity is `δ / δ̄` for a unit `δ` of `𝓞 E` with `∏ w, Φ w δ = 1`.

The adeles `New.𝔸 E` have one factor `ℂ` for each infinite place, in which `E` is embedded by the
chosen embedding `Φ w` of `New.CMType`.
-/

/-! ## Complex conjugation on the Galois group, places and Artin map; characters from U(1) -/

namespace New

variable {ℓ : ℕ} [ThePrime ℓ]
  {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {A : ClosurePlace} {v : FinPlace E} (b : Bool) (g : Gal(Ω/E))

/-! ### Conjugation on the Galois group and on places -/

variable {g}

/-! ### Characters that come from U(1) -/

variable {C : Type*} [CommMonoid C] {S I : Set (FinPlace E)} {χ : Gal(Ω/E) →* C}

/-- Let `S` and `I` be sets of finite places of the CM field `E`, and let `χ` be a character of
`Gal(Ω/E)` with `IsFromU1 S I χ`. This means `χ(Art x) = η(x / x̄)` for an idele class character `η`
of modulus `I` that is trivial on the local components at `S ∪ S̄`. Then `χ` kills the decomposition
groups above `S`: if the place `A` of `Ω` lies over a place `v ∈ S` of `E` and `g` is in the
decomposition group of `A`, then `χ g = 1`. -/
lemma IsFromU1.eq_one_of_mem_decompGroup (h : IsFromU1 S I χ) (hv : v ∈ S)
    (hA : IsPlaceOver A v) (hg : g ∈ decompGroup Gal(Ω/E) A) :
    χ g = 1 := by
  obtain ⟨η, -, hη_one, hχ⟩ := h.exists_ideleChar
  -- The local Artin map has dense range and `χ` is locally constant, so `χ g = χ s` for some `s`
  -- in the decomposition group whose class is the local symbol of some `x`.
  obtain ⟨x, s, hs, hx⟩ : ∃ (x : (LocField v)ˣ) (s : decompGroup Gal(Ω/E) A),
      χ g = χ s ∧ ↑s = localArtin Gal(Ω/E) A v x :=
    hA.denseRange_localArtin.exists_mem_open
      (QuotientGroup.isOpenMap_coe _ (h.isLocallyConstant _).preimage_val) ⟨_, ⟨g, hg⟩, rfl, rfl⟩
  have h_art : artinMap Gal(Ω/E) (locIdele v x) = (s : Gal(Ω/E)) := by
    simp [hA.artinAt_eq_of_localArtin_eq hx.symm]
  rw [hs, hχ _ _ h_art, star_locIdele]
  -- `η` kills the idele `x / x̄`: its components off `v` and `star v`, which both lie in
  -- `S.conjClosure`, are `1`
  have hv_mem : v ∈ S.conjClosure := Or.inl hv
  have h_star_v_mem : star v ∈ S.conjClosure := Or.inr (by simpa using hv)
  have h_at_one (a : (LocField v)ˣ) (a' : (LocField (star v))ˣ) (w : FinPlace E)
      (hw : w ∉ S.conjClosure) : ideleAt w (locIdele v a / locIdele (star v) a') = 1 := by
    rw [map_div, ideleAt_locIdele_of_ne (ne_of_mem_of_not_mem hv_mem hw).symm,
      ideleAt_locIdele_of_ne (ne_of_mem_of_not_mem h_star_v_mem hw).symm, div_one]
  apply hη_one
  · simp +contextual [idelesUnitOff, h_at_one]
  · intro w hw
    simp [h_at_one _ _ w (Set.notMem_of_mem_sdiff hw)]

/-- Let `S` and `I` be sets of finite places of the CM field `E`, and let `χ` be a character of
`Gal(Ω/E)` with `IsFromU1 S I χ`. This means `χ(Art x) = η(x / x̄)` for an idele class character `η`
of modulus `I` that is trivial on the local components at `S ∪ S̄`. Then `χ` kills inertia outside
`I` and its conjugates: `χ g = 1` for `g` in the inertia group of a place of `Ω` above a place of
`E` not in `I ∪ Ī`. -/
lemma IsFromU1.eq_one_of_mem_inertiaAbove (h : IsFromU1 S I χ) (g : Gal(Ω/E))
    (hg_inertia : g ∈ inertiaAbove I.conjClosureᶜ) : χ g = 1 := by
  obtain ⟨v, hv_not_mem, A, hA, hg⟩ := hg_inertia
  obtain ⟨η, -, hη_one, hχ⟩ := h.exists_ideleChar
  -- the class of an inertia element is the local Artin symbol of a unit `x`
  obtain ⟨x, hx_unit, hx⟩ := hA.exists_localArtin_eq_of_mem_inertiaGroup hg
  have h_art : artinMap Gal(Ω/E) (locIdele v x) = g := by simp [hA.artinAt_eq_of_localArtin_eq hx]
  rw [hχ _ _ h_art, star_locIdele]
  -- `η` kills `x / x̄`: it is a unit everywhere, and `1` at the places of `I`, because
  -- `v ∉ I.conjClosure`
  apply hη_one
  · have hx_val : Valued.v (x : LocField v) = 1 := by simpa using hx_unit
    exact div_mem (locIdele_mem_idelesUnitOff hx_val)
      (locIdele_mem_idelesUnitOff (by simpa using hx_val))
  · rintro w ⟨hw_I, -⟩
    have hw_ne_v : w ≠ v := ne_of_mem_of_not_mem hw_I fun hv_I ↦ hv_not_mem (Or.inl hv_I)
    have hw_ne_star_v : w ≠ star v := ne_of_mem_of_not_mem hw_I fun hv_I ↦ hv_not_mem (Or.inr hv_I)
    simp [ideleAt_locIdele_of_ne hw_ne_v, ideleAt_locIdele_of_ne hw_ne_star_v]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Semisimple representations: conjugacy, continuity, cancellation and stable lattices

This file studies representations `r : G →* GL n k` over an algebraically closed field `k` of
characteristic zero, with semisimplicity expressed by `New.IsTraceNondeg r`. It proves the
Wedderburn–Artin decomposition for maps with semiprime span and Clifford's theorem for
restriction to a normal subgroup. It then shows that equal traces give conjugate
representations, and that continuity follows from the trace. It treats twists by characters
and the cancellation of characters. For continuous ℓ-adic representations of compact groups it
constructs stable lattices over rings of integers `O`.

## Main definitions and results

* `New.IsTraceNondeg.exists_conj_of_trace_eq`: equal traces give conjugate representations.
* `New.IsTraceNondeg.continuous_of_trace`: continuity from the trace.
* `New.IsTraceNondeg.exists_cancel_chars`: if two representations have the same trace after
  subtracting two families of characters with no common member, this common function is the trace
  of a representation.
* `New.eventually_exists_isLatticeIn`: a continuous representation r of a compact group has a
  lattice over every large enough O.

Notions from other files:
* `New.IsTraceNondeg`: Non-degeneracy of the trace form on the span of r(G): any x in that span with
  tr(x r(g)) = 0 for all g is zero.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, where the
  class `ThePrime ℓ` records that ℓ is the fixed prime.

## Relation to the literature

Known; see `Lib.GaloisRep.Pseudocharacter.Pseudorepresentations` for sources.
-/

noncomputable section

/-!
## Wedderburn–Artin, Clifford's theorem and conjugacy from traces

For a map `ρ : G →* B` into a finite-dimensional algebra, semisimplicity is used in the form
`New.HasSemiprimeSpan k ρ`. The Wedderburn–Artin theorem writes the restriction of `ρ` to a normal
subgroup as an algebra map out of a product `New.PiMatrix` of matrix algebras. Maps out of such a
product are compared through the matrix units `New.piMatrixUnit`.

* `New.exists_rep_of_trace`: a tracial form with natural values at the matrix units is a character.
* `New.IsTraceNondeg.comp`: restriction to a normal subgroup stays semisimple (Clifford).
-/

/-!
## Twists by characters and cancellation of characters

* `New.twistByChar`, `New.IsTraceNondeg.twist`: the twist by a character, which keeps nondegeneracy.

The proof of `New.IsTraceNondeg.exists_cancel_chars` decomposes both sides at once through a product
of matrix algebras (`New.exists_wedderburn`). It then shows that the common virtual character has
multiplicities in `ℕ`.
-/

/-!
## Stable lattices for ℓ-adic representations of compact groups

* `New.Selmer.IsLatticeIn`: a representation u with values in matrices over O is conjugate to a
  given ℓ-adic representation r.

Auerbach's lemma (`New.exists_auerbach`) gives a basis in which all entries have norm at most 1.
Baire's theorem and compactness put them in one finite extension.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Filter _root_.GRHReadable.Set _root_.Set _root_.Prod _root_.IntermediateField _root_.InfiniteGalois _root_.Units _root_.GRHReadable.New.CoeffRing

variable {ℓ : ℕ} [ThePrime ℓ]
  {n : Type} [Fintype n] [DecidableEq n] {G : Type} [Group G] {O : CoeffRing ℓ}

variable {r : G →* GL n (PadicAlgCl ℓ)} {u : G →* Matrix n n O}

/-- If `u` is a lattice in `r`, then for every `g` the characteristic polynomial of `r g` is the
image of that of `u g` under the inclusion `O.val.val` of `O` into `ℚ̄_ℓ`. -/
lemma Selmer.IsLatticeIn.charpoly_eq_map (h_lattice : IsLatticeIn r u) (g : G) :
    (r g).val.charpoly = (u g).charpoly.map O.val.val := by
  obtain ⟨P, hP⟩ : ∃ P : GL n (PadicAlgCl ℓ), ∀ g : G, ↑(P⁻¹ * r g * P) = (u g).map O.val.val :=
    h_lattice
  -- Conjugation by `P` does not change the characteristic polynomial.
  have h_conj : (↑(P⁻¹ * r g * P) : Matrix n n (PadicAlgCl ℓ)).charpoly = (r g).val.charpoly := by
    rw [Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj']
  rw [← h_conj, hP g]
  simpa using charpoly_map (u g) (O.val.val : O.val →+* PadicAlgCl ℓ)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.PadicLimitsValuation
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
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

/-- The normalised valuation v = `ellVal` on ℚ̄_ℓ (v(x) is the positive part of −log_ℓ ‖x‖, and v(0)
= ∞) is subadditive on products: v(xy) ≤ v(x) + v(y). -/
lemma ellVal_mul_le : ellVal (x * y) ≤ ellVal x + ellVal y := by
  -- if a factor is `0`, the right side is `∞`
  obtain hx | hx := eq_or_ne ‖x‖ 0
  · simp [ellVal, hx]
  obtain hy | hy := eq_or_ne ‖y‖ 0
  · simp [ellVal, hy]
  -- for nonzero arguments this is subadditivity of the positive part, applied to logarithms
  rw [ellVal, ellVal, ellVal, norm_mul, ite_eq_right hx, ite_eq_right hy,
    ite_eq_right (mul_ne_zero hx hy), logb_mul hx hy, neg_add]
  exact ofReal_add_le

/-- The normalised valuation of a nonzero natural number `n` in ℚ̄_ℓ is its ℓ-adic valuation. -/
lemma ellVal_natCast {n : ℕ} (hn : n ≠ 0) : ellVal (ℓ := ℓ) n = padicValNat ℓ n := by
  have h_norm : ‖(n : PadicAlgCl ℓ)‖ = ‖(n : ℚ_[ℓ])‖ := mod_cast PadicAlgCl.norm_extends ℓ n
  simp [hn, h_norm, Padic.norm_eq_zpow_neg_valuation, ellVal, logb_pow, Fact.out, NeZero.ne]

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
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.SelmerHypotheses
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.Set end GRHReadable.Set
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

/-!
## The chosen places of the level places

For the level places L = `D.levelPlaces ϑ`, the chosen places of L are chosen in the sense of
`New.Data.IsChosen`, lie above p₀ or p₁ and are outside the modulus of ϑ.
-/

namespace New.Selmer

/-!
## Hypotheses on conjugate self-dual representations for Selmer bounds

* `New.Selmer.twistError`: the number `e'_ℓ` of the twisting theorem.

`New.CoeffRing ℓ` are the rings of integers of finite Galois extensions of `ℚ_ℓ`, and
`∀ᶠ O in .atTop` means for all large ones; `New.ellVal` and `New.CoeffRing.normLength` are
normalised so that `ℓ` counts one.
-/

section RowColumnDefs

open _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Set _root_.Set

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ]
  {n : Type} [Fintype n] [DecidableEq n]
  (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E n)

section SelmerLength

variable (γ : AbsGal D) (ζ : intQpBar ℓ)

variable {ψ R γ ζ} in
omit [PadicIso ℓ] in
/-- The cyclotomic character is `1` at `γ`, which lies in inertia at a place not above `ℓ`. -/
lemma IsTwistedLattice.cyclotomicChar_eq_one {O : CoeffRing ℓ} {u : AbsGal D →* Matrix n n O}
    {ψ' : AbsGal D →* O} {ζ' : ↑O} (h : IsTwistedLattice ψ R γ ζ u ψ' ζ') :
    cyclotomicChar Ω ℓ γ = 1 :=
  cyclotomicChar_eq_one_of_mem_inertiaAbove h.mem_inertiaAbove

end SelmerLength

variable (D)

variable {D t J R}

/-- Let `R` be a main summand (`IsMainSummandLike`) of rank `card n`. For all large coefficient
rings `O`, the image of every lattice `u` in `R` spans all matrices over `O`, and some `g` with
cyclotomic character `p₀ ^ card n` or `p₁ ^ card n` acts on `u` by a scalar. -/
theorem IsMainSummandLike.eventually_span_eq_top_and_exists_eq_smul_one
    (hR : IsMainSummandLike D t J R) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
      Submodule.span O (Set.range u) = ⊤ ∧
      ∃ (g : Gal(Ω/D.E)) (i : Fin 2) (α : ↑O),
        (cyclotomicChar Ω ℓ g).val = D.levelPrime i ^ card n ∧ u g = α • 1 := by
  filter_upwards [hR.span_eq_top, hR.exists_scalar_cyclotomicChar] with O h_span h_scalar u hu
  exact ⟨h_span u hu, h_scalar u hu⟩

end RowColumnDefs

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

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.EvenClasses
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Even classes and auxiliary places for Selmer cocycles

The file concerns cocycles of `Gal(Ω/E)` in the twists `O/ℓ^ν(-e)`. Here `Ω` is the algebraic
closure of `ℚ`, `E ⊆ Ω` is a CM field containing the `5040`-th roots of unity
(`New.CMFieldWithRoot5040`), and `O` is the ring of integers of a finite Galois extension of `ℚ_ℓ`
(`New.CoeffRing`). Further, `cyc` is the `ℓ`-adic cyclotomic character (`New.cyclotomicChar`),
`cyc mod N` is the one modulo `N` (`New.cyclotomicCharMod`), and `g^c = conjGal g` is the conjugate
of `g` by the chosen complex conjugation. The reciprocity law for even classes is in
`New.Congruences.FirstOrder.KummerMaps`.

## Main definitions and results

* `New.Selmer.evenClasses`: the even classes, that is the cocycles unramified off `ℓ` and a set of
  places and its conjugate that are invariant under `g ↦ g^c` and zero on the kernel of
  `cyclotomicChar` in the decomposition groups above `ℓ`.
* `New.Selmer.IsTameGeneratorFamily`: places `w j` off `ℓ`, tame generators `τ j`, and `φ j` fixing
  `μ_{ℓ^ν}`; `New.Selmer.withConjInv f` doubles a family by the `(f j ^ c)⁻¹`, which serve the
  conjugate places.
* `New.Selmer.IsPrimeTriangle`: an even class that kills the earlier elements `τ i`, and `φ i` of
  the same exponent, is killed at `τ j` up to a bounded power of `ℓ`.
* `New.Selmer.IsAuxTwist`: an auxiliary set of places with an anticyclotomic character whose values
  at tame generators are not too close to `1`.
* `New.Selmer.IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero`: killing the doubled tame
  generators removes the ramification at the places `w j` and their conjugates.
* `New.Selmer.eq_zero_of_forall_mem_Z1_of_mem_evenClasses`: to show that an element `b` of
  `O / ℓ ^ ν` vanishes, given an even class `c`, it is enough to test `b` with the additive maps `u`
  to `ℤ/ℓ ^ ν` for which `u ∘ c` is a cocycle of the twist `-e`; in fact every `u` has this
  property.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles of `ρ` with values in `B` that
  are unramified outside `S` and satisfy the relations `L`.
* `New.Selmer.tateTwist ℓ E O e`: the character `cyclotomicInv ℓ E O ^ e` as `1 × 1` matrices, where
  `cyclotomicInv` is `cyc⁻¹` with values in `O`.
* `New.Selmer.shaLocalSet ℓ E 1`: the elements of decomposition groups above `ℓ` with `cyc = 1`.
* `New.Z1` and `New.charRep`: the continuous cocycles of a representation, and the representation
  given by scalars through a character.
-/

namespace New.Selmer

open _root_.PadicInt

variable {ℓ : ℕ} [ThePrime ℓ] {E J : Type} [Field E] [CMFieldWithRoot5040 E]

/-- Let the places `w j` of `E` be off `ℓ`, each `τ j` a generator of tame inertia at `w j`, and
each `φ j` an element fixing the `ℓ ^ ν`-th roots of unity (`hw`). Then the inverse `ℓ`-adic
cyclotomic character with values in `O` is trivial on `withConjInv τ`, and all its powers are
congruent to `1` modulo `ℓ ^ ν` on `withConjInv φ`. -/
lemma IsTameGeneratorFamily.cyclotomicInv_withConjInv_eq_one_and_dvd {ℓ : ℕ} [ThePrime ℓ]
    {E J : Type} [Field E] [CMFieldWithRoot5040 E] {ν : ℕ} {w : J → FinPlace E} {τ φ : J → Gal(Ω/E)}
    (hw : IsTameGeneratorFamily ν w τ φ) (O : CoeffRing ℓ) (k : J × Bool) :
    cyclotomicInv ℓ E O (withConjInv τ k) = 1 ∧
    ∀ e : ℕ, (ℓ ^ ν : ↑O) ∣ cyclotomicInv ℓ E O (withConjInv φ k) ^ e - 1 := by
  -- The cyclotomic character is invariant under `conjGal`, so only `τ j` and `φ j` matter.
  obtain ⟨h_off, h_fix, A, hA, hτ⟩ := hw k.1
  refine ⟨?_, fun e ↦ ?_⟩
  · -- `τ j` lies in an inertia group at `w j`, which is not above `ℓ`.
    have h_cyc_τ : cyclotomicChar Ω ℓ (τ k.1) = 1 := by
      rw [← hτ]
      exact cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨w k.1, h_off, A, hA, hA.tameGenerator.2⟩
    cases hk : k.2 <;> simp [idOrConjInv, cyclotomicInv, hk, h_cyc_τ]
  · -- `φ j` fixes the roots of unity of order `ℓ ^ ν`.
    have h_mod : (cyclotomicCharMod Ω (ℓ ^ ν) ((withConjInv φ k)⁻¹ ^ e)).1 = (1 : ℕ) := by
      cases hk : k.2 <;> simp_all [idOrConjInv, cyclotomicCharMod_prime_pow_eq]
    have h_dvd : (ℓ : ℤ_[ℓ]) ^ ν ∣ (cyclotomicChar Ω ℓ ((withConjInv φ k)⁻¹ ^ e)).val - (1 : ℕ) :=
      (pow_dvd_cyclotomicChar_sub_iff ν).2 h_mod
    simpa [cyclotomicInv] using map_dvd (algebraMap ℤ_[ℓ] O) h_dvd

end New.Selmer

/-! ## Detecting even classes modulo ℓ^ν -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.AttachedRepresentations
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.FinPlace end GRHReadable.New.FinPlace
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

namespace New.Selmer

/-!
## Lift settings for the descent pairs and for the lift from U(1)

* `New.Selmer.isLiftSetting_descentPair`: the good tuples of labels form a lift setting with the
  descent pair of index `j`.
* `New.Selmer.isLiftSetting_mainPair`, `New.Selmer.trivialLift_mem_range_typeProjection`: for a main
  pair, the constant label `X - 1` forms a lift setting for the lift from `U(1)`. The form
  `trivialLift`, a multiple of the theta lift of the constant function `1`, lies in the range of the
  corresponding idempotent.
-/

/-!
## Divisors of the chosen group order, places above p₀ and p₁, and lattices

* `New.Selmer.levelPrime_pow_sub_one_dvd_chosenGroupOrder`,
  `New.Selmer.ellVal_levelPrime_pow_sub_one_le`: with `p_i = D.levelPrime i`, the number
  `p_i ^ d - 1` divides `New.Data.chosenGroupOrder` for `1 ≤ d ≤ r t`, which bounds its `ℓ`-adic
  valuation.
* `New.Selmer.IsLatticeIn.exists_algHom` and its companions: a lattice `u` in `R` has the same
  determinants and traces as `R`, is trivial where `R` is, and is continuous if `R` is.
-/

section CrudeBounds

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Topology _root_.NeZero _root_.GRHReadable.New.Data _root_.GRHReadable.New.FinPlace

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]
  {n : Type} [Fintype n] [DecidableEq n] {O : CoeffRing ℓ}

/-! ### The primes `p₀`, `p₁` and the places above them -/

variable {D ℓ} {R : AbsGal D →* GL n (PadicAlgCl ℓ)} {u : AbsGal D →* Matrix n n O}

/-! ### Lattices in a representation -/

/-- If u is a lattice in R over O (`New.Selmer.IsLatticeIn`: R is conjugate to the image of u over
ℚ̄_ℓ), some injective O-algebra map F from matrices over O to matrices over ℚ̄_ℓ sends u(g) to R(g)
and preserves determinants and traces. -/
lemma IsLatticeIn.exists_algHom (h : IsLatticeIn R u) :
    ∃ F : Matrix n n O →ₐ[O] Matrix n n (PadicAlgCl ℓ),
      -- (a) `F` is injective and carries `u` to `R`
      Function.Injective F ∧
      (∀ g : AbsGal D, F (u g) = R g) ∧
      -- (b) `F` keeps determinants and traces
      ∀ A : Matrix n n O, (F A).det = A.det.val ∧ (F A).trace = A.trace.val := by
  obtain ⟨Q : ConjAct (GL n (PadicAlgCl ℓ)), hQ⟩ := h
  -- `F` maps the entries into the algebraic closure and then conjugates by `Q`.
  refine ⟨(MulSemiringAction.toAlgHom O _ Q).comp (Algebra.ofId O (PadicAlgCl ℓ)).mapMatrix,
    (MulAction.injective Q).comp (map_injective Subtype.coe_injective),
    fun g ↦ (eq_inv_smul_iff (g := Q)).1 (hQ g).symm, fun A ↦ ?_⟩
  let q : GL n (PadicAlgCl ℓ) := ConjAct.ofConjAct Q
  change (q.val * A.map O.val.val * q⁻¹.val).det = _ ∧ (q.val * A.map O.val.val * q⁻¹.val).trace = _
  rw [det_units_conj, trace_units_conj]
  simp [trace, det_apply]

/-- A lattice in a continuous representation is continuous. -/
lemma IsLatticeIn.continuous (h : IsLatticeIn R u) (hR : Continuous R) : Continuous u := by
  -- After the embedding of the entries, `u` is a fixed conjugate of `R`.
  obtain ⟨Q, hQ⟩ := h
  exact IsInducing.subtypeVal.matrix_map.continuous_iff.2 (.congr (by fun_prop) hQ)

/-- A lattice in `R` is trivial wherever `R` is trivial. -/
lemma IsLatticeIn.eq_one (h : IsLatticeIn R u) {g : AbsGal D} (hg : R g = 1) : u g = 1 := by
  obtain ⟨F, hF_inj, hF_u, -⟩ := h.exists_algHom
  exact hF_inj (by simp [hF_u, hg])

/-- If `u` is a lattice in `R` (`IsLatticeIn R u`), then for every `g` in `AbsGal D` the trace of
`u g`, read in `ℚ̄_ℓ`, equals the trace of `R g`. -/
lemma IsLatticeIn.trace_eq (h : IsLatticeIn R u) (g : AbsGal D) :
    (u g).trace.val = (R g).val.trace := by
  obtain ⟨F, -, hF_u, hF_inv⟩ := h.exists_algHom
  rw [← hF_u, (hF_inv _).2]

end CrudeBounds

end New.Selmer

/-! ## Conjugate self-duality of attached representations -/

/-!
## Representations of a type under conjugate places, twists, and labelled eigenforms

How the property `New.Selmer.IsRepOfType` of an `ℓ`-adic Galois representation `R` arises and how it
is preserved.

* `New.Selmer.IsRepOfType.twist_avatar`: `IsRepOfType` is preserved, with shifted twist, jumps and
  labels, by twisting with the avatar of an algebraic Hecke character whose tame part is `1` off the
  chosen places.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.LocalLattices
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame classes from roots of unity and lattices read at a place above ℓ

This file passes local properties of an ℓ-adic representation R of the Galois group of E to lattices
over a coefficient ring O. Classes of polynomials defined by roots of unity are shown to be tame.
Conjugate self-dual representations of given level are shown to be trivial on inertia away from ℓ, M
and their level, where M = p₀p₁ is the product of the primes p₀, p₁ of the data.

## Main definitions and results

* `New.Selmer.isTameType_of_roots`: a class of polynomials containing those that vanish on a given
  multiset of at most N roots of unity of orders dividing ℓ^a - 1, 1 ≤ a ≤ r, is
  `New.Lift.IsTameType`.
* `New.Selmer.localLattice`: a lattice restricted to the decomposition group at a place above ℓ.
* `New.Selmer.IsConjSelfDualOfLevel.hasJumps_localLattice`: a lattice in a conjugate self-dual
  representation of given level has the jumps of the representation at a place above ℓ.
* `New.Selmer.IsConjSelfDualOfLevel.inClass_localLattice`: a lattice in a conjugate self-dual
  representation of given level inherits admissibility at a place above ℓ and, if the place divides
  M, the polynomials that kill inertia.

Notions from other files:
* `New.Data.E`: The field E = K(ζ), ζ a primitive root of unity of order q₁ = 3^c 2^s q₀, for the
  exponent s of the data.
* `New.Selmer.AbsGal`: The absolute Galois group of the field E of the data D: automorphisms of an
  algebraic closure of E fixing E.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.
* `New.Selmer.IsConjSelfDualOfLevel`: R is conjugate self-dual, and at every place outside the level
  S or above ℓ M it is of finite type, has the prescribed jumps, and is good away from M.
* `New.Lift.InClass`: a lattice over O at a place above ℓ is admissible along the supremum of a
  given filter and the filter near 1, has its jumps in given sets, and inertia elements are killed
  on its periods by given polynomials.

## Relation to the literature

See `New.Congruences.FirstOrder.RibetElement` for related work.
-/

namespace New.Selmer

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.GaloisRep _root_.Multiset _root_.minpoly _root_.Pi _root_.Multiset.Pi _root_.Filter _root_.GRHReadable.Function _root_.Function _root_.Pi.Function

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}
  {n : Type} [Fintype n] [DecidableEq n]

variable [PadicIso ℓ]

/-- Fix an isomorphism ℂ ≅ ℚ̄_ℓ (`PadicIso ℓ`), let p₀, p₁ be the primes of the data D and M = p₀p₁,
so that `placesAboveM D` is the set of places of E above p₀ or p₁. Let R be a conjugate self-dual
representation of level S: R is conjugate self-dual up to a twist given by t, and local conditions
hold at the places outside S or dividing ℓM, among them the jumps τ, read through this isomorphism.
Then R is trivial on every inertia group above a place of E that is outside S and does not divide
ℓM. -/
lemma IsConjSelfDualOfLevel.eq_one_of_mem_inertiaAbove {τ : (D.E →+* ℂ) → Multiset ℤ} {t : ℕ}
    {S : Set (FinPlace D.E)} {R : GalRep ℓ D.E n} (h_selfDual : IsConjSelfDualOfLevel D t τ S R) :
    ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪ S)ᶜ, R g = 1 := by
  -- at such a place `GaloisRep.IsGoodAt R A` holds and `ℓ` is a unit, so `R` is trivial on inertia
  rintro g ⟨v, hv, A, hA, hg⟩
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hv
  obtain ⟨⟨hvℓ, hvM⟩, hvS⟩ := hv
  obtain ⟨-, -, h_good⟩ := h_selfDual.local_conditions v (by simp [hvS]) hA
  have h_unit : A.valuation (ℓ : Ω) = 1 := by
    simpa [hA.valuation_natCast_eq_one_iff, placesDividing] using hvℓ
  obtain ⟨h_unramified, -⟩ := h_good hvM
  exact h_unramified h_unit g hg

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TraceRelations
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Constants, trace relations, lattices and local defects for Ribet's method

This file fixes the constants of Ribet's method: the bound `New.Selmer.oddClassBound` for the odd
classes, the local defect bound, the error term `New.Selmer.denominatorError` and the clearing
bound `New.Selmer.clearingBound`. It checks the trace relations and chooses block diagonal lattices
for representations with the trace of a twisted main summand plus `t` powers of the cyclotomic
character. It adds up the crystalline colengths of the summands and bounds the local defects.
Here `New.ellVal` is the valuation on `ℚ̄_ℓ` with `ellVal ℓ = 1`, with negative values replaced
by 0, and `New.inertiaAbove S` is the union of the inertia groups above `S`. The primes
`p₀ = D.levelPrime 0` and `p₁ = D.levelPrime 1` give the principal level.

## Main definitions and results

* `New.Selmer.exists_blockDiagonal_lattice`: let the trace form be non-degenerate on the span of the
  image of `R'`, let `R'` have the trace of the twisted main summand `ψ R` plus the characters
  `O(-e)`, `e < t`, and let the twisted lattice `ψ' R₀` span all matrices over `O`. Then `R'` has a
  lattice that is block diagonal with summands `ψ' R₀` and the characters.
* `New.Selmer.crystallineColength_le_sum_dualDefect`: at each place `v` above `ℓ` let the lattices
  of all `u x` and of `ρ` lie in the class `InClass (F v) (C v) (U v)`. Then the crystalline members
  have colength, among Ribet's cocycles modulo `ℓ ^ M`, at most the sum over `v` of the defects
  `dualDefect`.

Notions from other files:
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`; their
  `normLength` is length over `O`, scaled so that `O/ℓ` has length 1.
* `New.Selmer.tateTwist`: the rank-one representation `O(-e)`, given by the power `e` of the inverse
  `New.Selmer.cyclotomicInv` of the cyclotomic character.
* `New.Selmer.crystallineColength`: the length of the cocycles of a summand that obey the linear
  relations among the `u x g - 1`, modulo those that obey the crystalline relations above `ℓ`.
* `New.Selmer.IsLiftSetting`: a descent pair `V` (`New.DescentPair`) has the places of the data and
  of the twist `ϑ`, an odd rank `card r ≤ D.r` and an odd difference of ranks `V.rankDiff ≤ D.t`.
  Its type polynomials `c i` are monic squarefree polynomials of degree `card r` over the residue
  fields at the chosen places above `p₀` and `p₁`, with conditions on their roots.
* `New.Lift.InClass F C U`: the local lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods
  fixed both near `1` and along the filter `F`, the Hodge–Tate jumps lie in the sets `U`, and every
  polynomial `Q` with `C s Q` kills the inertial element `s` on the periods.

## Relation to the literature

The torsion cocycles that Ribet's method produces in the summands of a lift's Galois representation
need not reduce from crystalline ones. Local duality and a case analysis on ℓ bound their total
distance from the crystalline condition, over all summands and places above ℓ, by an explicit bound.
It is known that torsion crystalline classes can miss reductions of crystalline ones by a bounded
defect that vanishes for small weights. Related work: Sweeting, Bloch–Kato conjecture for
four-dimensional symplectic representations, 2025; Chang–Diamond, Extensions of rank one
(φ,Γ)-modules, 2011; T. Liu, Torsion p-adic Galois representations and a conjecture of Fontaine,
2007.
-/

namespace New.Selmer

section RibetElement

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing

open _root_.IsDiscreteValuationRing (addVal)

section Constants

variable {P : Parameters} (D : Data P) (ℓ : ℕ)

lemma oddClassBound_ne_zero : oddClassBound D ≠ 0 :=
  (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField).choose_spec.1

/-- For every sufficiently large coefficient ring `O`, the valuation of `oddClassBound D` bounds
the length of the odd classes `shaOdd` in `(O/ℓ^ν)(-e)`, for all `e < t` and all `ν`. -/
lemma eventually_length_shaOdd_le [ThePrime ℓ] : ∀ᶠ O : CoeffRing ℓ in atTop, ∀ e < D.t, ∀ ν : ℕ,
    length O (shaOdd ℓ D.E O e ν) ≤ addVal O (oddClassBound D) := by
  obtain ⟨-, -, h_odd⟩ :=
    (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField).choose_spec
  exact (eventually_exists_isPrimitiveRoot _).mono fun O hO ↦ h_odd ℓ O ⟨hO, inferInstance⟩

variable {D ℓ}

/-- The cost of `t' ≤ D.t` characters, an inequality between numbers. Let `v` be the `ℓ`-adic
valuation of `D.chosenGroupOrder`, let `h ≤ v` and put `sep = D.halfGap * h`. Let
`(k + nTest) sep ≤ halfGap ^ 22 h` and `nDetect ≤ 2 (k + nTest)`. Let `tame ≤ 2 ram + 8 D.f v` (the
cost of the tame places, and the ramification of the twist). Each character costs the valuation of
`oddClassBound D`, `tame`, and `2 nDetect sep`; a further `(k + 1) sep` is paid once. With `2 v`
this is at most `2 t' ram` plus the error term `denominatorError D ℓ`. -/
lemma mul_padicValNat_add_le_add_denominatorError {t' h k nTest nDetect : ℕ} (ht' : t' ≤ D.t)
    (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_points : (k + nTest) * (D.halfGap * h) ≤ D.halfGap ^ 22 * h)
    (h_detect : nDetect ≤ 2 * (k + nTest))
    {tame ram : ℝ≥0∞} (h_tame : tame ≤ 2 * ram + 8 * D.f * padicValNat ℓ D.chosenGroupOrder) :
    t' * padicValNat ℓ (oddClassBound D) + t' * (tame + 2 * nDetect * (D.halfGap * h : ℕ)) +
      (k + 1) * (D.halfGap * h : ℕ) + 2 * padicValNat ℓ D.chosenGroupOrder ≤
      2 * t' * ram + denominatorError D ℓ := by
  unfold denominatorError
  set v : ℕ := padicValNat ℓ D.chosenGroupOrder
  set odd : ℕ := padicValNat ℓ (oddClassBound D)
  -- the multiples of `sep`, counted in `ℕ`
  have h_sep : t' * (2 * nDetect * (D.halfGap * h)) + (k + 1) * (D.halfGap * h) ≤
      ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * v := calc
    _ ≤ D.t * (2 * (2 * (k + nTest)) * (D.halfGap * h)) +
        (k + nTest + 1) * (D.halfGap * h) := by
      gcongr
      exact k.le_add_right nTest
    _ = (4 * D.t + 1) * ((k + nTest) * (D.halfGap * h)) + D.halfGap * h := by ring
    _ ≤ (4 * D.t + 1) * (D.halfGap ^ 22 * v) + D.halfGap * v := by grw [h_points, h_le]
    _ = _ := by ring
  calc
    _ = t' * odd + t' * tame + 2 * v +
        (t' * (2 * nDetect * (D.halfGap * h)) + (k + 1) * (D.halfGap * h) : ℕ) := by
      push_cast
      ring
    _ ≤ t' * odd + t' * (2 * ram + 8 * D.f * v) + 2 * v +
        (((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * v : ℕ) := by gcongr
    _ = 2 * t' * ram + (t' * odd + 8 * D.f * t' * v + 2 * v +
        ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * v) := by
      push_cast
      ring
    _ ≤ _ := by gcongr

end Constants

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {w : K → FinPlace D.E} {τ φ : K → AbsGal D} {O : CoeffRing ℓ}

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let every `u x` be conjugate self-dual with twist `t`. Let `w j` be new places with tame
generators `τ j` and elements `φ j` that fix the `ℓ ^ ν`-th roots of unity. Let `𝒥` be a trace
ideal. Then `𝒥` is also a trace ideal for the doubled families `withConjInv τ`, `withConjInv φ`,
which add the inverses of the conjugates; both copies of `j` use the variable `X j`. -/
lemma isTraceIdeal_withConjInv (hw : IsTameGeneratorFamily ν w τ φ)
    {S : Subalgebra O (Y → MvPolynomial K (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl ℓ))} {H : K → O[X]}
    {u : Y → GalRep ℓ D.E n} (hu : ∀ x : Y, IsConjSelfDual t (u x))
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (u x g).val) (ℓ ^ ν : ↑O) τ φ id H) :
    IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (u x g).val) (ℓ ^ ν : ↑O) (withConjInv τ)
      (withConjInv φ) Prod.fst H := by
  -- On the copy `(j, true)` the relation is the old one. On `(j, false)`, duality turns each trace
  -- into a power of `χ = cyclotomicInv` times a trace at `g' = (g ^ c)⁻¹`. As `χ` is `1` at
  -- `τ_j ^ (-c)` and `1` modulo `ℓ ^ ν` at `φ_j ^ (-c)`, the new relation is `χ g ^ (t - 1)` times
  -- the old one at `g'`, up to a combination of the `ℓ ^ ν • trace`.
  refine ⟨h𝒥.X_mem, h𝒥.charpoly_coeff_mem, h𝒥.smul_trace_mem, fun g ⟨j, copy⟩ ↦ ?_⟩
  cases copy
  case true => exact h𝒥.trace_relation_mem g j
  let k : K × Bool := (j, false)
  let g' : AbsGal D := (conjGal g)⁻¹
  let χ : AbsGal D →* O := cyclotomicInv ℓ D.E O
  have h_dual (f : K → AbsGal D) (i : ℕ) (x : Y) :
      (u x (withConjInv f k ^ i * g)).1.trace =
        χ (withConjInv f k ^ i * g) ^ (t - 1) • (u x (f j ^ i * g')).1.trace := by
    simpa [k, g', χ, idOrConjInv, cyclotomicInv, trace_mul_comm _⁻¹, O.1.smul_def] using
      (hu x).trace_conj ((f j)⁻¹ ^ i * conjGal g)
  obtain ⟨hχτ : χ (withConjInv τ k) = 1, hχφ⟩ := hw.cyclotomicInv_withConjInv_eq_one_and_dvd O k
  have h_cong : ∀ i : ℕ, ∃ a : ↑O, χ (withConjInv φ k) ^ i - 1 = ℓ ^ ν * a := hχφ
  choose d hd using h_cong
  have h_one (x : Y) : (u x g).1.trace = χ g ^ (t - 1) • (u x g').1.trace := by
    simpa using h_dual τ 0 x
  have h_τ (x : Y) : ((u x (withConjInv τ k)).1 * u x g).trace =
      χ g ^ (t - 1) • ((u x (τ j)).1 * u x g').trace := by
    simpa [hχτ] using h_dual τ 1 x
  have h_φ (i : ℕ) (x : Y) : ((u x (withConjInv φ k)).1 ^ i * u x g).trace =
      ((1 + ℓ ^ ν * d ((t - 1) * i)) * χ g ^ (t - 1)) • ((u x (φ j)).1 ^ i * u x g').trace := by
    simpa [mul_pow, ← pow_mul', ← hd] using h_dual φ i x
  have h_smul (c : ↑O) {f : Y → MvPolynomial K (PadicAlgCl ℓ)} (hf : f ∈ 𝒥) :
      c • f ∈ 𝒥 := by
    rw [Algebra.smul_def]
    exact 𝒥.smul_mem ⟨_, S.algebraMap_mem c⟩ hf
  -- expand `G` in powers and apply `h_φ` to each of them; `err` collects the multiples of `ℓ ^ ν`
  let G : O[X] := (X - 1) * H j
  let err (x : Y) : PadicAlgCl ℓ := ∑ i ∈ range (G.natDegree + 1),
    (d ((t - 1) * i) * G.coeff i) • (ℓ ^ ν : ↑O) • (u x (φ j ^ i * g')).1.trace
  have h_G (x : Y) : (aeval (u x (withConjInv φ k)).1 G * u x g).trace =
      χ g ^ (t - 1) • ((aeval (u x (φ j)).1 G * u x g').trace + err x) := by
    simp only [err, aeval_eq_sum_range, sum_mul, trace_sum, smul_mul_assoc, trace_smul, h_φ,
      smul_add, smul_sum, smul_smul, ← sum_add_distrib, map_mul, map_pow, Units.val_mul,
      Units.val_pow_eq_pow_val]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    congr 1
    ring
  have h_err : (fun x : Y ↦ MvPolynomial.C (err x)) ∈ 𝒥 := by
    have h_expand : (fun x : Y ↦ (.C (err x) : MvPolynomial K (PadicAlgCl ℓ))) =
        ∑ i ∈ range (G.natDegree + 1), (d ((t - 1) * i) * G.coeff i) •
          fun x : Y ↦ .C ((ℓ ^ ν : ↑O) • (u x (φ j ^ i * g')).1.trace) := by
      funext x
      simp [err, Subalgebra.smul_def, MvPolynomial.smul_eq_C_mul]
    rw [h_expand]
    exact sum_mem fun i _ ↦ h_smul _ (h𝒥.smul_trace_mem (φ j ^ i * g'))
  have h_X_err : (fun x : Y ↦ MvPolynomial.X j * MvPolynomial.C (err x)) ∈ 𝒥 :=
    𝒥.smul_mem ⟨_, h𝒥.X_mem j⟩ h_err
  -- `rel a b γ`: the trace of the relation that ties `a` to `b`, multiplied by `γ`
  let rel (a b γ : AbsGal D) (x : Y) : MvPolynomial K (PadicAlgCl ℓ) :=
    .C (((u x a).1 - 1) * u x γ).trace - .X j * .C (aeval (u x b).1 G * u x γ).trace
  have h_old : rel (τ j) (φ j) g' ∈ 𝒥 := h𝒥.trace_relation_mem g' j
  have h_new : rel (withConjInv τ k) (withConjInv φ k) g =
      χ g ^ (t - 1) • (rel (τ j) (φ j) g' - fun x : Y ↦ .X j * .C (err x)) := by
    funext x
    simp only [rel, sub_mul, one_mul, trace_sub, h_one x, h_τ, h_G, Pi.smul_apply, Pi.sub_apply,
      Subalgebra.smul_def, smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_sub, map_add, map_mul]
    ring
  change rel (withConjInv τ k) (withConjInv φ k) g ∈ 𝒥
  rw [h_new]
  exact h_smul _ (sub_mem h_old h_X_err)

/-- Let `w j` be new places: `w j` is not above `ℓ`, `τ j` is a tame generator at `w j`, and `φ j`
fixes the `ℓ ^ ν`-th roots of unity. Let `u' x` be lattices over `O` in the conjugate self-dual
`u x`. Let the `S`-module `𝒥` be a trace ideal (`IsTraceIdeal`) for the `u x` over the integers of
`ℚ̄_ℓ`: it contains `ℓ ^ ν` times the traces and the traces of the relations that tie `τ j` to `φ j`
through `X j` and `H j`, and `S` contains the `X j` and the coefficients of the characteristic
polynomials. Let the polynomials `H' j` over `O` be equal to the `H j`. Then `𝒥` is a trace ideal
for the `u' x` over `O` and the doubled families `withConjInv τ`, `withConjInv φ`, which add the
inverses of the conjugates; both copies of `j` use `X j` and `H' j`. -/
lemma IsTraceIdeal.of_isLatticeIn (hw : IsTameGeneratorFamily ν w τ φ)
    {u : Y → GalRep ℓ D.E n} (hu : ∀ x : Y, IsConjSelfDual t (u x))
    {u' : Y → AbsGal D →* Matrix n n O} (hu' : ∀ x : Y, IsLatticeIn (u x) (u' x))
    {S : Subalgebra (intQpBar ℓ) (Y → MvPolynomial K (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl ℓ))} {H : K → (intQpBar ℓ)[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (u x g).val) (ℓ ^ ν) τ φ id H)
    {H' : K → O[X]}
    (hH' : ∀ j : K, (H' j).map (algebraMap O (PadicAlgCl ℓ)) = (H j).map (intQpBar ℓ).subtype) :
    IsTraceIdeal (S := restrictToCoeffRing S O) 𝒥 (fun x : Y ↦ u' x) (ℓ ^ ν) (withConjInv τ)
      (withConjInv φ) Prod.fst H' := by
  -- first change the ring of coefficients and add the conjugates, then pass to the lattices
  have h_conj : IsTraceIdeal (S := restrictToCoeffRing S O) 𝒥
      (fun (x : Y) (g : AbsGal D) ↦ (u x g).1) (ℓ ^ ν) (withConjInv τ) (withConjInv φ)
      Prod.fst H' := by
    refine isTraceIdeal_withConjInv hw hu
      ⟨h𝒥.X_mem, h𝒥.charpoly_coeff_mem, fun g ↦ ?_, fun g j ↦ ?_⟩
    · simpa [Algebra.smul_def] using! h𝒥.smul_trace_mem g
    · simpa [hH', ← aeval_map_algebraMap (PadicAlgCl ℓ)] using! h𝒥.trace_relation_mem g j
  -- `F x` carries `u' x` to `u x` and keeps traces
  have h_algHom (x : Y) : ∃ F : Matrix n n O →ₐ[O] Matrix n n (PadicAlgCl ℓ),
      (∀ g : AbsGal D, F (u' x g) = u x g) ∧ ∀ A : Matrix n n O, (F A).trace = A.trace.val := by
    obtain ⟨F, -, hF, hF_det_trace⟩ := (hu' x).exists_algHom
    exact ⟨F, hF, fun A ↦ (hF_det_trace A).2⟩
  choose F hF hF_trace using h_algHom
  refine ⟨h_conj.X_mem, fun g k ↦ ?_, fun g ↦ ?_, fun g k ↦ ?_⟩
  · simpa [↓(hu' _).charpoly_eq_map] using h_conj.charpoly_coeff_mem g k
  · simpa [← (hu' _).trace_eq, O.1.smul_def] using h_conj.smul_trace_mem g
  · simpa [← hF, aeval_algHom_apply (F _), ← map_mul, sub_mul, hF_trace] using
      h_conj.trace_relation_mem g k

/-- The summand `e` of `summandRep T`, the family of a main summand `T` and `t` characters, is the
`1 × 1` matrix of the power `e` of the inverse cyclotomic character `cyclotomicInv`. -/
lemma summandRep_some_apply (T : AbsGal D →* Matrix r r O) (e : Fin t) (g : AbsGal D) :
    summandRep T (some e) g =
      of fun _ _ : SummandCoordIndex r (some e) ↦ cyclotomicInv ℓ D.E O g ^ (e : ℕ) :=
  rfl

/-- The block diagonal sum of a main summand `T` and the `t` characters `cyclotomicInv ^ e` is the
matrix with `T g` and a diagonal matrix on the diagonal, reindexed by `summandCoordIndexEquiv`. -/
lemma blockDiagonal'_summandRep (T : AbsGal D →* Matrix r r O) (g : AbsGal D) :
    blockDiagonal' (fun i : Option (Fin t) ↦ summandRep T i g) =
      reindex (summandCoordIndexEquiv r t) (summandCoordIndexEquiv r t)
        (fromBlocks (T g) 0 0 (diagonal fun e : Fin t ↦ cyclotomicInv ℓ D.E O g ^ e.val)) := by
  refine (reindex _ _).symm_apply_eq.1 ?_
  ext1 (_ | _) (_ | _)
  · simp [blockDiagonal', summandCoordIndexEquiv]
    rfl
  · simp [blockDiagonal', summandCoordIndexEquiv]
  · simp [blockDiagonal', summandCoordIndexEquiv]
  · simp [blockDiagonal', summandCoordIndexEquiv, summandRep_some_apply, diagonal]
    rfl

/-- Let the trace form be non-degenerate on the span of the image of `R'` (`IsTraceNondeg`). Let
`R'` have the trace of the twisted main summand `ψ R` plus the characters `O(-e)`, `e < t`, and let
the twisted lattice `ψ' R₀` span all matrices over `O`. Then `R'` has a lattice that is block
diagonal with summands `ψ' R₀` and the characters (`summandRep`), the summands being placed by
`ϵ`. -/
lemma exists_blockDiagonal_lattice {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E r}
    {R' : GalRep ℓ D.E n} (hR' : IsTraceNondeg R')
    (h_trace : ∀ g : AbsGal D, (R' g).val.trace =
      ψ g * (R g).val.trace + ∑ e ∈ range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e)
    {R₀ : AbsGal D →* Matrix r r O} (hR₀ : IsLatticeIn R R₀) {ψ' : AbsGal D →* O}
    (hψ' : ∀ g : AbsGal D, ψ' g = ψ g)
    (h_span : Submodule.span O (.range (twistRep (.id O) ψ' R₀)) = ⊤)
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) :
    ∃ v : AbsGal D →* Matrix n n O, IsLatticeIn R' v ∧ ∀ g : AbsGal D, v g = reindex ϵ ϵ
      (blockDiagonal' fun i : Option (Fin t) ↦ summandRep (twistRep (.id O) ψ' R₀) i g) := by
  set T : AbsGal D →* Matrix r r O := twistRep (.id O) ψ' R₀
  -- `Φ` puts a family of blocks along the diagonal; `ρ` is the family of summands over `ℚ̄_ℓ`
  let Φ (A : Type) [CommRing A] := (reindexAlgEquiv A A ϵ).toAlgHom.comp blockDiagonalAlgHom
  let ρ : AbsGal D →* ∀ i : Option (Fin t),
      Matrix (SummandCoordIndex r i) (SummandCoordIndex r i) (PadicAlgCl ℓ) :=
    .pi fun i ↦ O.1.val.mapMatrix.toMonoidHom.comp (summandRep T i)
  have h_semi : HasSemiprimeSpan (PadicAlgCl ℓ) ρ := by
    intro y _ hy
    ext (_ | e) a b
    · -- on `T`, `y M y = 0` extends from `M = T g` to all matrices `M`; take an elementary one
      have h_all : LinearMap.mulLeftRight O (y none, y none) ∘ₗ
          (Algebra.linearMap O (PadicAlgCl ℓ)).mapMatrix = 0 :=
        LinearMap.ext_on_range h_span fun g ↦ congrFun (hy g) none
      simpa [mul_apply, single_apply, ite_and] using
        congrFun₂ (LinearMap.congr_fun h_all (.single b a 1)) a b
    · -- on a character, `y * y = 0` is an equation between numbers
      let y_e : Matrix Unit Unit (PadicAlgCl ℓ) := y (some e)
      have h_sq_all : y * y = 0 := by simpa using hy 1
      have h_sq : y_e * y_e = 0 := congrFun h_sq_all (some e)
      have h_entry : y_e () () * y_e () () = 0 := by simpa [mul_apply] using congrFun₂ h_sq () ()
      exact mul_self_eq_zero.1 h_entry
  -- both traces are the sum of the traces of the summands
  have h_trace_main (g : AbsGal D) : (ρ g none).trace = ψ g * (R g).val.trace := by
    change ((T g).map O.1.val).trace = _
    rw [← hR₀.trace_eq, ← hψ']
    simp [T, twistRep, trace, mul_sum]
  have h_trace_char (g : AbsGal D) (e : Fin t) :
      (ρ g (some e)).trace = cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e.val := by
    change ((summandRep T (some e) g).map O.1.val).trace = _
    rw [summandRep_some_apply]
    simp [trace, cyclotomicInv]
    simp! [map_pow, inv_pow]
  have h_trace_eq (g : AbsGal D) : (R' g).val.trace = (Φ (PadicAlgCl ℓ) (ρ g)).trace := calc
    _ = ∑ i : Option (Fin t), (ρ g i).trace := by
      simp only [h_trace, sum_range, Fintype.sum_option, h_trace_main, h_trace_char]
    _ = _ := by simp [Φ, trace, ← ϵ.sum_comp, Fintype.sum_sigma]
  -- equal traces make `R'` conjugate to `Φ ρ`, which has entries in `O`
  obtain ⟨Z, hZ⟩ := hR'.exists_conj_of_trace_eq ρ (Φ _) h_semi h_trace_eq
  refine ⟨(Φ O).toMonoidHom.comp (.pi (summandRep T)), ⟨Z, fun g ↦ ?_⟩, fun _ ↦ rfl⟩
  have h_map : (Φ O fun i ↦ summandRep T i g).map O.1.val = Φ (PadicAlgCl ℓ) (ρ g) := by
    change _ = Φ (PadicAlgCl ℓ) fun i ↦ (summandRep T i g).map O.1.val
    simp [Φ, ← submatrix_map, blockDiagonal'_map]
  change _ = (Φ O fun i ↦ summandRep T i g).map O.1.val
  rw [h_map]
  simp [hZ, mul_assoc]

/-- Let the representations `u x`, indexed by the type `Y`, have non-degenerate trace form
(`IsTraceNondeg`) and have lattices over `O`, and for `x ∈ 𝓧` let the trace of `u x` be that of the
twisted main summand `ψ (R x)` plus the characters `O(-e)`, `e < t`, where the twisted lattice
`ψ' x R₀ x` spans all matrices. Then there are lattices in all these representations that, for
`x ∈ 𝓧`, are block diagonal with the twisted lattice of the main summand and the characters. -/
lemma exists_blockDiagonal_lattices {u : Y → GalRep ℓ D.E n}
    (hu : ∀ x : Y, IsTraceNondeg (u x))
    (h_lat : ∀ x : Y, ∃ v : AbsGal D →* Matrix n n O, IsLatticeIn (u x) v)
    {ψ : AbsGal D →* PadicAlgCl ℓ} {𝓧 : Set Y} {R : 𝓧 → GalRep ℓ D.E r}
    (h_trace : ∀ (x : 𝓧) (g : AbsGal D), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e)
    {R₀ : 𝓧 → AbsGal D →* Matrix r r O} (hR₀ : ∀ x : 𝓧, IsLatticeIn (R x) (R₀ x))
    {ψ' : 𝓧 → AbsGal D →* O} (hψ' : ∀ (x : 𝓧) (g : AbsGal D), ψ' x g = ψ g)
    (h_span : ∀ x : 𝓧, Submodule.span O (.range (twistRep (.id O) (ψ' x) (R₀ x))) = ⊤)
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) :
    ∃ u' : Y → AbsGal D →* Matrix n n O, (∀ x : Y, IsLatticeIn (u x) (u' x)) ∧
      ∀ (x : 𝓧) (g : AbsGal D), u' x g = reindex ϵ ϵ (blockDiagonal'
        fun i : Option (Fin t) ↦ summandRep (twistRep (.id O) (ψ' x) (R₀ x)) i g) := by
  classical
  have h_block (x : 𝓧) : ∃ v : AbsGal D →* Matrix n n O, IsLatticeIn (u x) v ∧
      ∀ g : AbsGal D, v g = reindex ϵ ϵ (blockDiagonal'
        fun i : Option (Fin t) ↦ summandRep (twistRep (.id O) (ψ' x) (R₀ x)) i g) :=
    exists_blockDiagonal_lattice (hu x) (h_trace x) (hR₀ x) (hψ' x) (h_span x) ϵ
  choose v hv hv_block using h_block
  choose v' hv' using h_lat
  refine ⟨fun x ↦ if hx : x ∈ 𝓧 then v ⟨x, hx⟩ else v' x, fun x ↦ ?_, by simpa using hv_block⟩
  by_cases hx : x ∈ 𝓧
  · simpa [hx] using hv ⟨x, hx⟩
  · simpa [hx] using hv' x

section Model

variable {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E r} {Q : Finset (FinPlace D.E)}
  {γ : AbsGal D} {ζ : intQpBar ℓ} {R₀ : AbsGal D →* Matrix r r O} {ψ' : AbsGal D →* O} {ζ' : ↑O}

/-- Let `R₀`, `ψ'`, `ζ'` be a model over `O` (`IsTwistedLattice`): `R₀` is a lattice in `R`, `ψ'`
and `ζ'` are `ψ` and `ζ` with values in `O`, and `γ` acts on the twisted lattice `ψ' R₀` by the
scalar `ζ'`. Then `ψ' R₀` agrees with `R₀` at every `g` with `ψ g = 1`. -/
lemma IsTwistedLattice.twistRep_apply_eq_of_eq_one (h_model : IsTwistedLattice ψ R γ ζ R₀ ψ' ζ')
    {g : AbsGal D} (hg : ψ g = 1) : twistRep (.id O) ψ' R₀ g = R₀ g := by
  ext
  simp [twistRep, h_model.twist_eq, hg]

/-- Let `R₀`, `ψ'`, `ζ'` be a model over `O` (`IsTwistedLattice`): `R₀` is a lattice in `R`, `ψ'`
and `ζ'` are `ψ` and `ζ` with values in `O`, and the inertial element `γ` acts on the twisted
lattice `ψ' R₀` by the scalar `ζ'`. Let `ψ` come from the norm-one torus with modulus `Q`
(`IsFromU1`). Let `R` be a main summand (`IsMainSummandLike`): a conjugate self-dual representation
of twist `t` and empty level, with Hodge–Tate jumps `J` read through the isomorphism `ℂ ≃ ℚ̄_ℓ`
fixed by `PadicIso ℓ`; only that `R` is unramified outside `ℓ p₀ p₁` (`p₀ p₁ = D.M`) is used. Then
`ψ' R₀` is unramified outside `ℓ p₀ p₁`, `Q` and `Q̄`. -/
lemma IsTwistedLattice.twistRep_eq_one_of_mem_inertiaAbove [PadicIso ℓ]
    (h_model : IsTwistedLattice ψ R γ ζ R₀ ψ' ζ')
    (hψ : IsFromU1 (placesDividing D.E ℓ) Q ψ) {J : (D.E →+* ℂ) → Multiset ℤ}
    (h_summand : IsMainSummandLike D t J R) (g : AbsGal D)
    (hg : g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)ᶜ) :
    twistRep (.id O) ψ' R₀ g = 1 := by
  obtain ⟨v, hv, hg⟩ := hg
  rw [h_model.twistRep_apply_eq_of_eq_one (hψ.eq_one_of_mem_inertiaAbove g ⟨v, mt .inr hv, hg⟩)]
  exact h_model.isLatticeIn.eq_one
    (h_summand.eq_one_of_mem_inertiaAbove g ⟨v, by simpa using mt .inl hv, hg⟩)

end Model

end RibetElement

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.RibetElement
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Ribet's element for conjugate self-dual representations

This file chooses the coefficient ring: polynomials over the integers of `ℚ̄_ℓ`, and models of the
representations, are defined over every large coefficient ring. It bounds the valuation at the lift
and counts the cocycles of the main summand at the lift by its loss and its Selmer group. It then
constructs Ribet's element for a finite family of conjugate self-dual `ℓ`-adic representations of
the Galois group of `E`, some of which have the trace of a twisted main summand plus `t` powers of
the cyclotomic character.

## Main definitions and results

* `New.Selmer.exists_length_le_loss_add_crystallineSelmerLength`: with divisible coefficients, the
  cocycles of the main summand at the lift are counted by its loss, free of the level, and its
  Selmer group.
* `New.Selmer.ribet_columns`: Ribet's element and the bound on its coefficient of `∏ X j`.

Letters: the new places are `w j`, with tame generators `τ j`, Frobenius elements `φ j` and tied
relations `τ j - 1 - X j * (φ j - 1) * H j (φ j)`. The primes `p₀ = D.levelPrime 0`
and `p₁ = D.levelPrime 1` give the principal level; `g₀` is the element of the Galois group that
separates the characters.

Notions from other files:
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`; their
  `normLength` is length over `O`, scaled so that `O/ℓ` has length 1.
* `New.Selmer.IsLiftSetting`: a descent pair `V` (`New.DescentPair`) has the places of the data and
  of the twist `ϑ`, an odd rank `card r ≤ D.r` and an odd difference of ranks `V.rankDiff ≤ D.t`.
  Its type polynomials `c i` are monic squarefree polynomials of degree `card r` over the residue
  fields at the chosen places above `p₀` and `p₁`, with conditions on their roots.
* `New.Lift.InClass F C U`: the local lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods
  fixed both near `1` and along the filter `F`, the Hodge–Tate jumps lie in the sets `U`, and every
  polynomial `Q` with `C s Q` kills the inertial element `s` on the periods.
* `New.Selmer.IsPrimeTriangle`: a linearly ordered tame generator family `w j` with monotone
  exponents `ty j`. An even class of exponent `ty j` that kills the earlier `τ i`, and the earlier
  `φ i` of the same exponent, has its value at `τ j` killed by `ℓ ^ h`. Finitely many test points
  and `g₀` detect the cocycles unramified off `ℓ`, and `g₀` separates the characters up to `ℓ ^ h`.
* `New.Selmer.IsTameGeneratorFamily`: `w j` is not above `ℓ`, `τ j` is the chosen tame generator at
  a place over `w j`, and `φ j` fixes the `ℓ ^ ν`-th roots of unity.
* `New.Selmer.clearingBound` (in `New.Congruences.FirstOrder.TraceRelations`): the clearing bound
  `β_ℓ` per unit of rank of a main summand at `ℓ`.
* `New.Selmer.denominatorError` (in `New.Congruences.FirstOrder.TraceRelations`): the error term
  `e_ℓ`, with crude constants.

## Relation to the literature

Ribet's method in any rank, with congruent summands and tied primes, gives a Hecke element,
polynomial in the tie parameters, that kills all determinants det (1 - u g) modulo the ties. On
lifts it has no term properly dividing the product of all parameters, and the coefficient of that
product has bounded valuation; the orders of the even classes do not enter. Fitting-ideal forms of
Ribet's method are known for distinct summands in any rank and for congruent characters in rank 2.
Related work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's method
for GL2, 2023; Bellaïche–Chenevier, Families of Galois representations and Selmer groups, 2009;
Urban, Selmer groups and the Eisenstein–Klingen ideal, 2001.
-/

namespace New.Selmer

section RibetColumns

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing

open _root_.IsDiscreteValuationRing (addVal)

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype Y] [Fintype r] [DecidableEq r]

/-- A polynomial over the integers of `ℚ̄_ℓ` is defined over every large coefficient ring. -/
lemma eventually_exists_map_eq (H : (intQpBar ℓ)[X]) : ∀ᶠ O : CoeffRing ℓ in atTop,
    ∃ H' : O[X], H'.map (algebraMap O (PadicAlgCl ℓ)) = H.map (intQpBar ℓ).subtype := by
  filter_upwards [H.finite_range_coeff.eventually_all.2 fun a _ ↦ eventually_mem a.2] with O hO
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact fun k ↦ ⟨⟨H.coeff k, hO _ ⟨k, rfl⟩⟩, by simp⟩

/-- Finitely many polynomials over the integers of `ℚ̄_ℓ` with value `1` at `1` come from such
polynomials over every large coefficient ring. -/
lemma eventually_exists_map_eq_and_eval_one [Finite K] {H : K → (intQpBar ℓ)[X]}
    (hH : ∀ j : K, (H j).eval 1 = 1) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∃ H' : K → O[X],
      (∀ j : K, (H' j).map (algebraMap O (PadicAlgCl ℓ)) = (H j).map (intQpBar ℓ).subtype) ∧
      ∀ j : K, (H' j).eval 1 = 1 := by
  filter_upwards [eventually_all.2 fun j ↦ eventually_exists_map_eq (H j)] with O hO
  choose H' hH' using hO
  exact ⟨H', hH', fun j ↦ by simpa [eval_map, hH] using congrArg (eval 1) (hH' j)⟩

/-- Let `τ j` be tame generators at the places `w j` with auxiliary elements `φ j` fixing the
`ℓ ^ ν`-th roots of unity (`IsTameGeneratorFamily ν w τ φ`), and let `H(1) = 1`. The elements `φ j`
and the inverses of their conjugates (`withConjInv φ k`) act on the character `O(-e)` by scalars
that are `1` modulo `ℓ ^ ν`. Hence the values of `H` at these scalars are also `1` modulo
`ℓ ^ ν`. -/
lemma IsTameGeneratorFamily.dvd_eval_cyclotomicInv_sub_one {ν : ℕ} {w : K → FinPlace D.E}
    {τ φ : K → AbsGal D} {O : CoeffRing ℓ} (hw : IsTameGeneratorFamily ν w τ φ)
    {H : O[X]} (hH : H.eval 1 = 1) (e : ℕ) (k : K × Bool) :
    (ℓ ^ ν : ↑O) ∣ H.eval (cyclotomicInv ℓ D.E O (withConjInv φ k) ^ e) - 1 := by
  have h_dvd : (ℓ ^ ν : ↑O) ∣ cyclotomicInv ℓ D.E O (withConjInv φ k) ^ e - 1 :=
    (hw.cyclotomicInv_withConjInv_eq_one_and_dvd O k).2 e
  simpa [hH] using h_dvd.trans (sub_dvd_eval_sub _ 1 H)

lemma normLength_addVal_pow {O : CoeffRing ℓ} (m : ℕ) :
    O.normLength (addVal O (ℓ ^ m)) = m := by
  simp [normLength_addVal]

/-- The valuation at the lift. Let `v` be the `ℓ`-adic valuation of `chosenGroupOrder` and put
`sep = halfGap h`. Let `t' ≤ D.t`, `h ≤ v`, `(k + nTest) sep ≤ halfGap ^ 22 h` and
`nDetect ≤ 2 (k + nTest)`; in the application `k` counts the new places, `nTest` the test points
together with `g₀`, and `nDetect` these elements together with two tame generators for each new
place. Let the valuation of `d` in `O` be at most the sum of the losses `lossT` of the main summand
and `lossχ e` of the `t'` characters, the Selmer length `selT`, the lengths `odd e` of the odd
classes, `t'` times the cost `tame` of the tame places, and `2 t' nDetect + k + 1` times the
valuation of `ℓ ^ sep`. Let each `odd e` be at most the valuation in `O` of the positive integer
`oddClassBound D`. After scaling by `normLength`, which gives `O/ℓ` length 1, let the losses add up
to at most `loc`, `selT ≤ sel` and `tame ≤ 2 ram + 8 D.f v`. Then `ellVal d + 2 v ≤ sel + 2 t'
ram + loc + denominatorError D ℓ`. -/
lemma ellVal_add_le_of_addVal_le {O : CoeffRing ℓ} {t' h k nTest nDetect : ℕ} (ht' : t' ≤ D.t)
    (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_points : (k + nTest) * (D.halfGap * h) ≤ D.halfGap ^ 22 * h)
    (h_detect : nDetect ≤ 2 * (k + nTest))
    {lossT selT tame : ℕ∞} {lossχ odd : Fin t' → ℕ∞} {loc sel ram : ℝ≥0∞}
    (h_loc : O.normLength lossT + ∑ e : Fin t', O.normLength (lossχ e) ≤ loc)
    (h_sel : O.normLength selT ≤ sel) (h_odd : ∀ e : Fin t', odd e ≤ addVal O (oddClassBound D))
    (h_tame : O.normLength tame ≤ 2 * ram + 8 * D.f * padicValNat ℓ D.chosenGroupOrder) {d : ↑O}
    (hd : addVal O d ≤ lossT + selT + (∑ e : Fin t', (lossχ e + odd e) +
      t' * (tame + 2 * nDetect * addVal O (ℓ ^ (D.halfGap * h))) +
      (k + 1) * addVal O (ℓ ^ (D.halfGap * h)))) :
    ellVal d.1 + 2 * padicValNat ℓ D.chosenGroupOrder ≤
      sel + 2 * t' * ram + loc + denominatorError D ℓ := by
  have h_odd_val (e : Fin t') : O.normLength (odd e) ≤ padicValNat ℓ (oddClassBound D) :=
    (normLength_mono (h_odd e)).trans_eq (by simp [ellVal_natCast (oddClassBound_ne_zero D)])
  have h_val : ellVal d.1 ≤ sel + loc + (t' * padicValNat ℓ (oddClassBound D) +
      t' * (O.normLength tame + 2 * nDetect * (D.halfGap * h : ℕ)) +
      (k + 1) * (D.halfGap * h : ℕ)) := by
    grw [← normLength_addVal d, hd, ← h_sel, ← h_loc]
    simp only [map_add, two_mul, add_mul, one_mul, normLength_natCast_mul, normLength_addVal_pow,
      sum_add_distrib]
    grw [map_sum O.normLength lossχ, map_sum O.normLength odd, h_odd_val]
    rw [sum_const, Finset.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  calc
    _ ≤ sel + loc + (2 * t' * ram + denominatorError D ℓ) := by
      grw [h_val, add_assoc,
        mul_padicValNat_add_le_add_denominatorError ht' h_le h_points h_detect h_tame]
    _ = sel + 2 * t' * ram + loc + denominatorError D ℓ := by ring

/-- Models over a large coefficient ring. Fix an isomorphism `ℂ ≃ ℚ̄_ℓ` (`PadicIso ℓ`); `intQpBar ℓ`
is the ring of integers of `ℚ̄_ℓ`. Let the `u x` be conjugate self-dual, and for `x ∈ 𝓧` let `u x`
have the trace of the twisted main summand `ψ (R x)` plus the characters `O(-e)`, `e < t`. Let each
`x ∈ 𝓧` have, over all large `O`, a model `R₀`, `ψ'`, `ζ'` with a property `Good x O R₀ ψ'`; here
`IsTwistedLattice` says that `R₀` is a lattice in `R x`, that `ψ'` and `ζ'` are `ψ` and `ζ x` with
values in `O`, and that the inertial element `γ x` acts on `ψ' R₀` by the scalar `ζ'`, with `ζ' - 1`
a unit. Then over every large `O` there are such models `R₀ x`, `ψ' x`, `ζ' x`, whose twisted
lattices span all matrices, and lattices `u' x` in all `u x` that are block diagonal for `x ∈ 𝓧`:
the twisted lattice, then the characters. -/
lemma eventually_exists_twistedLattice_and_block_lattices [PadicIso ℓ] {t : ℕ}
    {u : Y → GalRep ℓ D.E n} (hu : ∀ x : Y, IsConjSelfDual t (u x))
    {ψ : AbsGal D →* PadicAlgCl ℓ} {𝓧 : Set Y}
    {J : 𝓧 → (D.E →+* ℂ) → Multiset ℤ} {R : 𝓧 → GalRep ℓ D.E r}
    (h_summand : ∀ x : 𝓧, IsMainSummandLike D t (J x) (R x))
    (h_trace : ∀ (x : 𝓧) (g : AbsGal D), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e)
    {γ : 𝓧 → AbsGal D} {ζ : 𝓧 → intQpBar ℓ}
    {Good : 𝓧 → ∀ O : CoeffRing ℓ, (AbsGal D →* Matrix r r O) → (AbsGal D →* O) → Prop}
    (h_model : ∀ x : 𝓧, ∀ᶠ O : CoeffRing ℓ in atTop,
      ∃ (R₀ : AbsGal D →* Matrix r r O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
        IsTwistedLattice ψ (R x) (γ x) (ζ x) R₀ ψ' ζ' ∧ Good x O R₀ ψ')
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) :
    ∀ᶠ O : CoeffRing ℓ in atTop,
      ∃ (R₀ : 𝓧 → AbsGal D →* Matrix r r O) (ψ' : 𝓧 → AbsGal D →* O) (ζ' : 𝓧 → ↑O)
        (u' : Y → AbsGal D →* Matrix n n O),
        (∀ x : 𝓧,
          IsTwistedLattice ψ (R x) (γ x) (ζ x) (R₀ x) (ψ' x) (ζ' x) ∧ Good x O (R₀ x) (ψ' x)) ∧
        (∀ x : 𝓧, Submodule.span O (.range (twistRep (.id O) (ψ' x) (R₀ x))) = ⊤) ∧
        (∀ x : Y, IsLatticeIn (u x) (u' x)) ∧
        ∀ (x : 𝓧) (g : AbsGal D), u' x g = reindex ϵ ϵ (blockDiagonal' fun i : Option (Fin t) ↦
          summandRep (twistRep (.id O) (ψ' x) (R₀ x)) i g) := by
  filter_upwards [eventually_all.2 fun x ↦ eventually_exists_isLatticeIn (hu x).continuous,
    eventually_all.2 fun x ↦ (h_summand x).eventually_span_eq_top_and_exists_eq_smul_one,
      eventually_all.2 h_model]
    with O h_lat h_span h_model
  choose R₀ ψ' ζ' h_tw h_good using h_model
  -- twisting multiplies the matrices by units, which does not change their span
  have h_span_twist (x : 𝓧) : Submodule.span O (.range (twistRep (.id O) (ψ' x) (R₀ x))) = ⊤ :=
    Basis.units_smul_span_eq_top (w := (ψ' x).toHomUnits) (h_span x _ (h_tw x).isLatticeIn).1
  obtain ⟨u', hu', hu'_block⟩ := exists_blockDiagonal_lattices (fun x ↦ (hu x).nondeg) h_lat h_trace
    (fun x ↦ (h_tw x).isLatticeIn) (fun x ↦ (h_tw x).twist_eq) h_span_twist ϵ
  exact ⟨R₀, ψ', ζ', u', fun x ↦ ⟨h_tw x, h_good x⟩, h_span_twist, hu', hu'_block⟩

/-- The determinant `det (1 - R g)` can be computed on a lattice `R₀` in `R`, where `1 - R₀ g` is
the combination of the `R₀ g' - 1` with the single coefficient `-1` at `g`. -/
lemma IsLatticeIn.det_one_sub {O : CoeffRing ℓ} {R : GalRep ℓ D.E n}
    {R₀ : AbsGal D →* Matrix n n O} (hR₀ : IsLatticeIn R R₀) (g : AbsGal D) :
    (1 - (R g).val).det = algebraMap O (PadicAlgCl ℓ)
      ((Finsupp.single g (-1 : ↑O)).linearCombination O fun g' : AbsGal D ↦ R₀ g' - 1).det := by
  obtain ⟨F, -, hF : ∀ g : AbsGal D, F (R₀ g) = R g, hF_det⟩ := hR₀.exists_algHom
  rw [Finsupp.linearCombination_single, neg_one_smul, neg_sub, ← hF, ← map_one F, ← map_sub]
  exact (hF_det _).1

/-- Ribet's element for conjugate self-dual representations, with `t' = V.rankDiff`, the difference
`card n - card r` of the ranks of the descent pair `V`, and `r' = card r`. Let `V` with type
polynomials `c i` over the residue fields at its chosen places above `p₀`, `p₁` form a lift setting
for `ϑ` (`IsLiftSetting`), and let `ψ` be an auxiliary twist of modulus `Q` with ramification at
most `ram` (`IsAuxTwist`). Write `v = ellVal`, `N = D.chosenGroupOrder` and `halfGap = D.r ^ 8`. Let
the places `w j`, with tame generators `τ j`, elements `φ j` and exponents `0 < ty j < t'`, form a
triangle of primes for `g₀` (`IsPrimeTriangle`) up to `ℓ ^ (halfGap h)` with bound `halfGap ^ 22 h`,
where `h ≤ v(N)`. Let `u x`, `x : Y`, be finitely many conjugate self-dual representations with
Hodge–Tate jumps `J'` and level `Q`, the `w j` and their conjugates, on which inertia at the chosen
places acts through the roots of the rescaled polynomials `scaledTypePoly V c i` and `1`
(`IsRepOfType`), and inertia above `Q` and `Q̄` satisfies `(g - ψ g) (g - 1) = 0`. For `x ∈ 𝓧` let
`u x` have the trace of `ψ (R x)` plus the characters `O(-e)`, `e < t'`. Here `R x` is a main
summand, and `ψ (R x)` has a lattice on which `γ x` acts by the scalar `ζ x`. Let `S` be an algebra
of families, indexed by `Y`, of polynomials in variables `X j`, and let the `S`-module `𝒥` contain
`ℓ ^ ν` times the traces and the traces of the relations `τ j - 1 - X j (φ j - 1) H j (φ j)`
(`IsTraceIdeal`), with `H j (1) = 1`. At one `π ∈ 𝓧` let the Selmer group of `ψ (R π)` with
divisible coefficients have length at most `sel < ∞`. Then the determinants `det (1 - u x g)` lie in
`S` and vanish on `𝓧`, and there is one `f ∈ S`, the Ribet element, that multiplies each of them
into `𝒥`, has on `𝓧` no monomial properly dividing `∏ X j`, and whose coefficient `d` of `∏ X j` at
`π` satisfies `v(d) + 2 v(N) ≤ sel + 2 t' ram + r' loc + e_ℓ`, with the explicit bounds
`loc = localDefectBound D ℓ` and `e_ℓ = denominatorError D ℓ`. -/
lemma ribet_columns {ν : ℕ} {w : K → FinPlace D.E} {τ φ : K → AbsGal D}
    [PadicIso ℓ] {V : DescentPair D.E r n}
    {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]} {ϑ : D.Twist}
    (hc : IsLiftSetting V c ϑ)
    {ψ : AbsGal D →* PadicAlgCl ℓ} {Q : Finset (FinPlace D.E)} {ram : ℝ≥0∞}
    (h_twist : IsAuxTwist (badPlaces D ℓ) Q ψ ram)
    -- the triangle of new places
    [Fintype K] [LinearOrder K] {ty : K →o {e : Fin V.rankDiff // 0 < e.val}} {g₀ : AbsGal D}
    {h : ℕ} (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_tri : IsPrimeTriangle ν w τ φ g₀ V.rankDiff ty (D.halfGap * h) (D.halfGap ^ 22 * h))
    -- the representations of a type
    {u : Y → GalRep ℓ D.E n} {J' : (D.E →+* ℂ) → Multiset ℤ}
    (h_type : ∀ x : Y, IsRepOfType V V.rankDiff J'
      (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ V.rankDiff)
      (.conjClosure Q ∪ (Set.range w).conjClosure) (u x))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure Q),
      ((u x g).val - ψ g • 1) * ((u x g).val - 1) = 0)
    -- the lifts and their main summands
    {𝓧 : Set Y} {J : 𝓧 → (D.E →+* ℂ) → Multiset ℤ} {R : 𝓧 → GalRep ℓ D.E r}
    (h_summand : ∀ x : 𝓧, IsMainSummandLike D V.rankDiff (J x) (R x))
    (h_trace : ∀ (x : 𝓧) (g : AbsGal D), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range V.rankDiff, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e)
    {γ : 𝓧 → AbsGal D} {ζ : 𝓧 → intQpBar ℓ}
    (h_lat : ∀ x : 𝓧, HasTwistedLattice ψ (R x) (γ x) (ζ x))
    -- the tied relations
    {S : Subalgebra (intQpBar ℓ) (Y → MvPolynomial K (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl ℓ))} {H : K → (intQpBar ℓ)[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (u x g).val) (ℓ ^ ν) τ φ id H)
    (hH : ∀ j : K, (H j).eval 1 = 1)
    -- the lift, and the Selmer group of its twisted main summand with divisible coefficients
    (π : 𝓧) {sel : ℝ≥0∞} (h_sel : HasDivisibleSelmerLengthLe ψ (R π) Q (γ π) (ζ π) sel)
    (h_fin : sel ≠ ⊤) :
    ∃ d : PadicAlgCl ℓ,
      IsCommonRibetElement 𝒥 (fun (g : AbsGal D) (x : Y) ↦ (1 - (u x g).val).det) π d ∧
      ellVal d + 2 * padicValNat ℓ D.chosenGroupOrder ≤
        sel + 2 * V.rankDiff * ram + card r * localDefectBound D ℓ + denominatorError D ℓ := by
  classical
  -- Choose a ring `O` that carries all data, check the hypotheses of Ribet's lemma
  -- `exists_isCommonRibetElement_addVal_le` over `O`, and add up the losses in its bound for `d`.
  obtain ⟨-, hψ : IsFromU1 (placesDividing D.E ℓ) Q ψ, -⟩ := id h_twist
  have : NeZero V.rankDiff := .of_pos hc.odd.2.pos
  have ϵ : Sigma (SummandCoordIndex r (t := V.rankDiff)) ≃ n :=
    equivOfCardEq (by simp! [V.rank_lt.le])
  have h_dual (x : Y) : IsConjSelfDual V.rankDiff (u x) := (h_type x).toIsConjSelfDual
  -- the models: at `π` the one of `h_sel`, with its Selmer bound; elsewhere those of `h_lat`
  have h_lat' (x : 𝓧) : ∀ᶠ O : CoeffRing ℓ in atTop,
      ∃ (u : AbsGal D →* Matrix r r O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
        IsTwistedLattice ψ (R x) (γ x) (ζ x) u ψ' ζ' ∧
        (x = π → O.normLength (crystallineSelmerLength (twistRep (.id O) ψ' u) Q (γ x)) ≤ sel) := by
    obtain rfl | hx := eq_or_ne x π
    · exact Eventually.mono h_sel fun _ ⟨u, ψ', ζ', h_tw, h_le⟩ ↦ ⟨u, ψ', ζ', h_tw, fun _ ↦ h_le⟩
    · exact Eventually.mono (h_lat x) fun _ ⟨u, ψ', ζ', h_tw⟩ ↦ ⟨u, ψ', ζ', h_tw, hx.elim⟩
  obtain ⟨O, h_def, h_odd, ⟨H', hH', hH'_one⟩, R₀, ψ', ζ', u', h_model, hT_span, hu', hu'_block⟩ :=
    (eventually_exists_inClass_sum_dualDefect_le hc (h_summand π) h_type ϵ π |>.and <|
      eventually_length_shaOdd_le D ℓ |>.and <|
      eventually_exists_map_eq_and_eval_one hH |>.and <|
      eventually_exists_twistedLattice_and_block_lattices h_dual h_summand h_trace h_lat' ϵ).exists
  choose h_tw h_selT using h_model
  -- the main summands `T x` of the lattices `u' x`, `x ∈ 𝓧`
  let T (x : 𝓧) : AbsGal D →* Matrix r r O := twistRep (.id O) (ψ' x) (R₀ x)
  have hu'_cont (x : Y) : Continuous (u' x) := (hu' x).continuous (h_type x).continuous
  have hu'_unr (g : AbsGal D) (hg : g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ) (x : Y) : u' x g = 1 :=
    (hu' x).eq_one ((h_type x).eq_one_of_mem_inertiaAbove g hg)
  -- the classes of local lattices above `ℓ`, and the losses and the Selmer group at the lift
  have hT_loc : ∀ v ∈ placesDividing D.E ℓ, ∀ g ∈ decompGroup (AbsGal D) (placeOver v),
      T π g = R₀ π g := fun v hv g hg ↦ (h_tw π).twistRep_apply_eq_of_eq_one
    (hψ.eq_one_of_mem_decompGroup hv v.isPlaceOver_placeOver hg)
  obtain ⟨F, C, U, hu_cl, hT_cl, h_sum⟩ :=
    h_def (T π) (R₀ π) u' (hu'_block π) hu' (h_tw π).isLatticeIn hT_loc
  replace h_selT : O.normLength (crystallineSelmerLength (T π) Q (γ π)) ≤ sel := h_selT π rfl
  have hw : IsTameGeneratorFamily ν w τ φ := h_tri.isTameGeneratorFamily
  obtain ⟨b₀, lossT, hb₀, hb₀_eq, h_loc⟩ :=
    exists_length_le_loss_add_crystallineSelmerLength hw hu_cl hT_cl h_sum hu'_cont hu'_unr
      ((h_tw π).twistRep_eq_one_of_mem_inertiaAbove hψ (h_summand π)) (γ π) h_selT h_fin
  -- the tame places, and the test points `s`, which detect cocycles together with `g₀`
  obtain ⟨W, _, q, δ, o, hq, hq_cover, hδ, ho⟩ :=
    exists_tame_relations hc h_twist h_type h_quad hu' (h_tw π).twist_eq
  obtain ⟨s, -, hs_card : (card K + (#s + 1)) * (D.halfGap * h) ≤ D.halfGap ^ 22 * h, hs, -⟩ :=
    h_tri.exists_test_points
  have h_detect (e : ℕ) : IsDetectedBy (selmerModule (tateTwist ℓ D.E O e) (placesDividing D.E ℓ) ∅
      (QuotSpan (ℓ ^ ν : ↑O))) (insert g₀ s) :=
    fun z hz h_zero ↦ hs O e z hz (h_zero g₀ (by simp)) fun g hg ↦ h_zero g (by simp [hg])
  let s' : Finset (AbsGal D) := insert g₀ s ∪ image (withConjInv τ) univ
  have hs'_card : #s' ≤ 2 * (card K + (#s + 1)) := by
    grw [card_union_le, card_insert_le, card_image_le, card_univ, card_prod, card_bool]
    omega
  -- the characters `χ e`, which `g₀` separates up to `ℓ ^ (halfGap h)`
  let χ (e : Fin V.rankDiff) : AbsGal D →* O := cyclotomicInv ℓ D.E O ^ e.1
  have h_sep (e : Fin V.rankDiff) : ∏ e' ∈ {e}ᶜ, (χ e g₀ - χ e' g₀) ∣ ℓ ^ (D.halfGap * h) := by
    simpa [χ, cyclotomicInv] using map_dvd (algebraMap ℤ_[ℓ] O) (h_tri.prod_dvd e)
  let ϵ' : r ⊕ Fin V.rankDiff ≃ n := (summandCoordIndexEquiv r V.rankDiff).trans ϵ
  have h_block (x : 𝓧) (g : AbsGal D) :
      u' x g = reindex ϵ' ϵ' (fromBlocks (T x g) 0 0 (diagonal fun e ↦ χ e g)) := by
    simp [ϵ', χ, T, hu'_block x, blockDiagonal'_summandRep]
  have hχγ (x : 𝓧) (e : Fin V.rankDiff) : χ e (γ x) = 1 := by
    simp [χ, cyclotomicInv, (h_tw x).cyclotomicChar_eq_one]
  have hχδ (k : W × Bool) (e : Fin V.rankDiff) : χ e (withConjInv δ k) = 1 := by
    simp [χ, (hq.cyclotomicInv_withConjInv_eq_one_and_dvd O k).1]
  -- the trace ideal over `O` for the doubled families, whose factors are `1` modulo `ℓ ^ ν`
  have h𝒥' : IsTraceIdeal (S := restrictToCoeffRing S O) 𝒥 (fun x : Y ↦ u' x) (ℓ ^ ν)
      (withConjInv τ) (withConjInv φ) Prod.fst H' := h𝒥.of_isLatticeIn hw h_dual hu' hH'
  have hH'_dvd (e : Fin V.rankDiff) (k : K × Bool) :
      (ℓ ^ ν : ↑O) ∣ (H' k.1).eval (χ e (withConjInv φ k)) - 1 :=
    hw.dvd_eval_cyclotomicInv_sub_one (hH'_one k.1) e k
  -- the cost of the character `χ e`
  let cost (e : Fin V.rankDiff) : ℕ∞ :=
    crystallineColength (tateTwist ℓ D.E O e) u' ν + length O (shaOdd ℓ D.E O e ν)
  have h_cost (e : Fin V.rankDiff) (Z : Submodule O (AbsGal D → Unit → QuotSpan (ℓ ^ ν : ↑O)))
      (hZ : ∀ z ∈ Z, IsCharacterCocycle u' (χ e) (withConjInv δ) (γ π) g₀ z) :
      HasTriangleCost Z τ (fun j ↦ (conjGal (τ j))⁻¹) φ (fun j ↦ (conjGal (φ j))⁻¹)
        {j : K | (ty j).val = e} (ℓ ^ (D.halfGap * h)) (cost e) ∧ IsDetectedBy Z s' :=
    hasTriangleCost_of_isCharacterCocycle h_tri hu'_cont hq hq_cover hu'_unr e
      (h_tw π).mem_inertiaAbove (h_detect e) hZ
  obtain ⟨d, ⟨h_mem, h_zero, f, hf_mem, hf_low, hf_top⟩, hd_le⟩ :=
    exists_isCommonRibetElement_addVal_le u' 𝒥 (S := restrictToCoeffRing S O) ϵ' π T
      (hξ₀ := by simp [χ]) (hu_block := h_block) (hρ_span := hT_span π)
      (hργ := fun x ↦ (h_tw x).apply_eq_smul) (hy_unit := fun x ↦ (h_tw x).isUnit_sub_one)
      (hξγ := hχγ) (hp := NeZero.ne _) (h𝒥 := h𝒥') (hε := hH'_dvd) (a := g₀) (hC_dvd := h_sep)
      (ty := ⟨fun j ↦ ty j, ty.mono⟩) (hb₀ := hb₀) (hξδ := hχδ) (hδ_poly := hδ) (hb := h_cost)
  rw [hb₀_eq] at hd_le
  have ht' : V.rankDiff ≤ D.t := (h_summand π).t_le
  refine ⟨d, ?_, ellVal_add_le_of_addVal_le ht' h_le hs_card hs'_card h_loc h_selT
    (fun e ↦ h_odd e (e.2.trans_le ht') ν) ho hd_le⟩
  -- `det (1 - u x g)` is the determinant of the combination `∑ ω g' (u' x g' - 1)`, where the
  -- coefficient function `ω` is `-1` at `g` and `0` elsewhere
  simp only [(hu' _).det_one_sub]
  exact ⟨fun g ↦ h_mem _, fun g x ↦ h_zero _ x, f, fun g ↦ hf_mem _, hf_low, hf_top⟩

end RibetColumns

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.DenominatorBound
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.OddPart end GRHReadable.New.OddPart
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.New.Patching.Isotypic end GRHReadable.New.Patching.Isotypic
namespace GRHReadable.New.Selmer.IsLiftSetting end GRHReadable.New.Selmer.IsLiftSetting
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The bound for denominators

The bound that Ribet's method gives for the denominator of the orthogonal projection to `Z`: an
operator on `Z`, with eigenvalues of bounded valuation, takes the projection of every integral form
orthogonal to the false lifts to an integral form. `O` is a descent pair of hermitian spaces of
ranks `r < n` (`New.DescentPair`). `Z` is a subspace of its forms spanned by vectors in the ranges
of the idempotents `New.Selmer.typeProjection O c` of types `c` in lift setting.

The *chain* at a place of norm `q` is `∏ (X - q ^ i)`, `i < t'`, with `t' = O.rankDiff`.

* `New.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts`: a form orthogonal
  to the false lifts differs from its projection to `Z`, in each type, only outside the weak lifts.
* `New.Selmer.exists_operator_ellVal_le_liftValuationBound`: the bound for denominators. An operator
  on `Z` preserves the Hecke eigenspaces, has eigenvalues of valuation at most
  `New.Selmer.liftValuationBound` and takes projections of integral forms orthogonal to the false
  lifts to integral forms.
* `New.Selmer.denominatorLe_clearingBound`: if `Z` is spanned by lifts whose twisted main summands
  have small Selmer groups with divisible coefficients (`New.Selmer.IsLiftGenerator`), then
  `New.Selmer.DenominatorLe` holds with exponent `β log ℓ`, where
  `β = New.Selmer.clearingBound D ℓ`. Its operator is `D.chosenGroupOrder` times that of
  `exists_operator_ellVal_le_liftValuationBound` (`New.Selmer.exists_operator_det_clearingBound`).

Notions from other files:
* `New.Selmer.AbsGal`: the absolute Galois group of the CM field `D.E` of the data `D`.
* `New.Data.chosenGroupOrder`: the product, over the chosen places above `D.levelPrime 0` and
  `D.levelPrime 1`, of the orders of the groups `GL (D.r * D.t)` over the residue fields.
* `New.Patching.Isotypic`: a system, that is the space of forms with given Hecke eigenvalues at
  almost all places. `B.Eigensystem L` is the set of systems that contain a nonzero form of level
  `L` over the base data `B`; the base level is `L = ![]`.
* `New.Selmer.normalisedRep`: the twist of a Galois representation by the character
  `normalizingAvatar O`.
* `New.Selmer.IsAuxTwist`: the character is anticyclotomic, its modulus avoids the given places and
  its ramification has bounded valuation.

## Relation to the literature

For a twist with short Selmer groups, an operator of bounded ℓ-adic valuation clears the denominator
of the projection to theta lifts on integral forms orthogonal to the false lifts. The bound counts
local losses, class number, level, odd classes and congruences between the characters; the orders of
the even classes, where Vandiver's conjecture lives, do not enter. Ribet-type bounds, Taylor–Wiles
primes in the residually reducible case and the mass formula case are treated in the following
works. Related work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's
method for GL2, 2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2,
2026; Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024.
-/

namespace New.Selmer

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Filter _root_.GRHReadable.New.Patching _root_.GRHReadable.New.Patching.Isotypic _root_.Real _root_.LinearMap _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.GRHReadable.New.Selmer.IsLiftSetting _root_.NeZero _root_.GRHReadable.New.OddPart _root_.PadicInt _root_.Units

/-- There is a common Ribet element for a finite family `sys` of systems, with normalised Galois
representations `N x`. Assume the following. The types `c` form a lift setting for `O` and the twist
`ϑ`, whose ramification is at most `ram`. The places `w j`, with tame generators `tame j` and
Frobenius elements `φ j`, form a triangle (`IsPrimeTriangle`) with bounds `D.halfGap * h` and
`D.halfGap ^ 22 * h`, where `h` is at most the valuation of `D.chosenGroupOrder`, the product of the
orders of general linear groups over the chosen residue fields. Each `N x` has the weights `wt` and
the type made from `c` and `O.rankDiff` eigenvalues `1` (`IsRepOfType`), and
`(N x g - ϑ.invAvatar g) (N x g - 1) = 0` on inertia above `ϑ.Q` and its conjugate. Each system in
`𝓧` lifts a row with a twisted lattice, and for `sys x₀` the Selmer length of the twisted row is at
most the finite `sel` (`IsLiftWithTwistedLattice`). The module `𝒥` holds `ℓ ^ ν` times all traces of
the `N x`, and the traces of the relations, with polynomials `e j` of value `1` at `1`, that tie
`tame j` to `φ j` (`IsTraceIdeal`). Then one family `f` of polynomials in the `X j` multiplies every
family `x ↦ det (1 - N x g)` into `𝒥`, has on `𝓧` no monomial properly dividing `∏ X j`, and has at
`x₀` a coefficient `d` of `∏ X j` with `D.chosenGroupOrder ^ 2 * d` of valuation at most
`liftValuationBound ℓ O ram sel`. -/
lemma exists_isCommonRibetElement_ellVal_le_oai {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {J : Type} [Fintype J] [LinearOrder J] {ν h : ℕ} {w : J → FinPlace D.E} {tame φ : J → AbsGal D}
    {exponent : J →o {e : Fin O.rankDiff // 0 < (e : ℕ)}} {g₀ : AbsGal D}
    (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_tri : IsPrimeTriangle ν w tame φ g₀ O.rankDiff exponent (D.halfGap * h) (D.halfGap ^ 22 * h))
    {Y : Type} [Fintype Y] {sys : Y → Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {wt : (D.E →+* ℂ) → Multiset ℤ}
    (h_isRepOfType : ∀ x : Y, IsRepOfType O O.rankDiff wt
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
      (Set.conjClosure ϑ.Q ∪ (Set.range w).conjClosure) (normalisedRep O (sys x).galRep))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
      ((normalisedRep O (sys x).galRep g).val - ϑ.invAvatar g • 1) *
        ((normalisedRep O (sys x).galRep g).val - 1) = 0)
    {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} (x₀ : sys ⁻¹' 𝓧) {sel : ENNReal}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel (sys x₀) x)
    (h_sel_ne_top : sel ≠ ⊤) {S : Subalgebra EllAdicIntegers (Y → MvPolynomial J (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial J (PadicAlgCl ℓ))} {e : J → EllAdicIntegers[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (normalisedRep O (sys x).galRep g).val)
      (ℓ ^ ν : EllAdicIntegers) tame φ (fun j : J ↦ j) e)
    (he : ∀ j : J, (e j).eval 1 = 1) :
    ∃ d : PadicAlgCl ℓ,
      IsCommonRibetElement 𝒥
        (fun (g : AbsGal D) (x : Y) ↦ (1 - (normalisedRep O (sys x).galRep g).val).det) x₀ d ∧
      ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d) ≤ liftValuationBound ℓ O ram sel := by
  choose jumps R hR h_trace γ y h_lattice h_selmer using
    fun x : sys ⁻¹' 𝓧 ↦ h_lift (sys x) x.prop
  obtain ⟨d, hd, hd_le⟩ :=
    ribet_columns hc hϑ h_le h_tri h_isRepOfType h_quad hR h_trace h_lattice h𝒥 he
    x₀ (h_selmer x₀ rfl) h_sel_ne_top
  refine ⟨d, hd, ?_⟩
  calc ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d)
      ≤ ellVal ((D.chosenGroupOrder : PadicAlgCl ℓ) ^ 2) + ellVal d := ellVal_mul_le
    _ = ellVal d + 2 * padicValNat ℓ D.chosenGroupOrder := by
        rw [ellVal_pow, ellVal_natCast (NeZero.ne _), add_comm, Nat.cast_ofNat]
    _ ≤ liftValuationBound ℓ O ram sel := hd_le

end New.Selmer
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.exists_isCommonRibetElement_ellVal_le_oai := @GRHReadable.New.Selmer.exists_isCommonRibetElement_ellVal_le_oai
