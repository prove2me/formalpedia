-- Prove2me | solution 1 for GRHReadable.New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:50:58.739366+00:00
-- url     : https://prove2.me/submissions/b3bdc321-e0bf-4361-ac51-3cc1621e8211

import Mathlib
import Definitions.hex_b8.hex_b8.Def_GRHReadableT124
import Theorems.hex_ea.hex_0b.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_relLength_constantAt_range_deepConstants_le
import Theorems.hex_8a.hex_25.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_relLength_deepConstants_raiseOrder_le

section
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations, relative lengths and Fitting ideals for Selmer group estimates

This file gives linear algebra for the Selmer group estimates. Conditions on a function `c : Γ → Bⁿ`
are written as relations: finitely supported matrix-valued `f` on `Γ` acting by `c ↦ ∑ γ, f γ • c γ`
(`New.relEval`). Sizes are lengths of modules in `ℕ∞`, and `addVal` is the valuation of a discrete
valuation ring, normalised to be 1 at a uniformiser. The zeroth Fitting ideal of a quotient is
controlled as relations are added.

## Main definitions and results

* `New.obeying R B`: the functions with values in `Bⁿ` killed by all relations in `R`. For
  `New.cocycleRelations ρ` these are the cocycles (`New.mem_obeying_cocycleRelations`).
* `New.relLength S T`: the length of `S / (S ⊓ T)`, with its monotonicity and additivity rules.
* `New.length_obeying_relationsOn_le`: the relations `New.relationsOn Z` of a finitely generated `Z`
  cut out a module of length at most `rank Z * length B`.
* `New.length_ker_le_addVal_det`, `New.exists_matrix_addVal_det_le_length`: lengths compared with
  valuations of determinants.
* `New.Lift.relLength_le_of_relations`: if `p ^ t L ≤ L'` and any `m + 1` elements of `L` killed by
  `p` modulo `L'` have a combination in `L'` with some coefficient `1`, the length of `L` modulo
  `L'` is at most `t m`.
* `New.Selmer.fittingIdeal.exists_addVal_le_relLength`: if `p ≠ 0`, `R` is Noetherian and
  `Φ (p • v) ∈ N` for all `v`, then for a condition `V` on the linear forms modulo `p`, some `c` of
  valuation at most the length modulo `V` of the forms that vanish on `Φ⁻¹ N` multiplies the Fitting
  ideal of an enlargement `K` of `N` into that of `N`; here `K` contains `Φ v` for every `v` killed
  by all the forms that satisfy `V`.

## Relation to the literature

Three standard properties of Fitting ideals are proved in the cases that are used, for fixed
generators: base change (Stacks Project, Tag 07ZA), the product rule for an exact sequence, and the
bound by a length.
-/

noncomputable section

/-!
## Modules cut out by matrix relations, their lengths and determinants

The classes `New.DVR` and `New.PadicIntegerRing` describe the coefficient rings: a discrete
valuation ring, and the integer ring of a finite extension of `ℚ_ℓ`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.LinearMap _root_.Finsupp _root_.LinearEquiv _root_.Finsupp.LinearEquiv _root_.IsDiscreteValuationRing _root_.GRHReadable.Ideal _root_.Ideal

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Ring A]
  {m M M' : Type*} [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (R : Set (Γ →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]
  {B' : Type*} [AddCommGroup B'] [Module O B']
  {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O') (Z : Submodule O (Γ → n → O))
  {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

/-! ### Relations, the functions they kill, and lengths modulo a submodule -/

lemma relLength_ker : relLength S f.ker = length A (S.map f) := by
  rw [← f.range_domRestrict S]
  exact (f.domRestrict S).quotKerEquivRange.length_eq

lemma relLength_eq_length_map_mkQ : relLength S T = length A (S.map T.mkQ) := by
  simp [← relLength_ker]

lemma relLength_comap : relLength S (Submodule.comap f T') = relLength (S.map f) T' := by
  rw [← T'.ker_mkQ, ← f.ker_comp, relLength_ker, map_comp, relLength_ker]

/-- The length of `S` modulo an intersection is at most the sum of its lengths modulo each of the
finitely many submodules intersected. -/
lemma relLength_iInf_le (T : m → Submodule A M) :
    relLength S (⨅ i : m, T i) ≤ ∑ i : m, relLength S (T i) := by
  -- `S ⧸ ⨅ i, T i` embeds in the product of the `S ⧸ T i`.
  let π : S →ₗ[A] ∀ i : m, S ⧸ (T i).submoduleOf S := pi fun i ↦ mkQ _
  have h_ker : (⨅ i : m, T i).submoduleOf S = ker π := by
    rw [ker_pi, submoduleOf, Submodule.comap_iInf]
    exact iInf_congr fun i ↦ (ker_mkQ _).symm
  calc relLength S (⨅ i : m, T i) ≤ length A (∀ i : m, S ⧸ (T i).submoduleOf S) :=
      length_le_of_injective _ (ker_eq_bot.1 (ker_liftQ_eq_bot' _ π h_ker))
    _ = ∑ i : m, relLength S (T i) := by simp [relLength, length_pi_of_fintype]

/-- The length of `S` is the sum of its length modulo `T` and the length of `S ⊓ T`. -/
lemma relLength_add_length_inf : relLength S T + length A ↥(S ⊓ T) = length A S := by
  -- Additivity of length in `0 → S ⊓ T → S → S ⧸ T → 0`.
  have h_exact : Function.Exact (inclusion (inf_le_left : S ⊓ T ≤ S)) (T.submoduleOf S).mkQ := by
    rw [exact_iff, ker_mkQ, range_inclusion]
    simp [submoduleOf]
  rw [length_eq_add_of_exact _ _ (inclusion_injective _) (mkQ_surjective _) h_exact, add_comm,
    relLength]
@[simp]
lemma relLength_bot : relLength S ⊥ = length A S := by rw [← ker_id, relLength_ker, S.map_id]

variable {R B S T Z}

/-! ### Maps and monotonicity of relative lengths -/

/-- If a linear map `f` maps `S` into `S'` and every point of `S` mapped into `T'` lies in `T`,
then the length of `S` modulo `T` is at most that of `S'` modulo `T'`. -/
lemma relLength_le_of_mapsTo (h_maps : ∀ x ∈ S, f x ∈ S') (h_back : ∀ x ∈ S, f x ∈ T' → x ∈ T) :
    relLength S T ≤ relLength S' T' := by
  -- `S ⧸ f⁻¹ T'` surjects onto `S ⧸ T` and injects into `S' ⧸ T'`.
  let K : Submodule A S := (T'.submoduleOf S').comap (f.restrict h_maps)
  have hK : K ≤ T.submoduleOf S := fun x ↦ h_back x x.2
  calc relLength S T ≤ length A (S ⧸ K) := length_le_of_surjective _ (factor_surjective hK)
    _ ≤ relLength S' T' :=
      length_le_of_injective (mapQ K (T'.submoduleOf S') (f.restrict h_maps) le_rfl)
        (by simp [K, ← ker_eq_bot, ker_mapQ])

lemma relLength_mono {S' T' : Submodule A M} (hS : S ≤ S') (hT : T' ≤ T) :
    relLength S T ≤ relLength S' T' :=
  relLength_le_of_mapsTo .id (fun _ hx ↦ hS hx) fun _ _ hx ↦ hT hx

/-! ### Length bounds over a discrete valuation ring -/

end New

/-!
## Relative lengths of p-adic integer modules

Lemmas on `New.relLength L L'`, the length of `L / (L ⊓ L')` ("the length of `L` modulo `L'`"), for
`ℤ_p`-submodules `L`, `L'`, `L''` of a module `V`, where `p` is a prime natural number (not the
`p : O` used above) and `m`, `n` are natural numbers.
-/

section RelativeLength

open _root_.Module _root_.Submodule _root_.Cardinal

namespace New.Lift

variable {p : ℕ}
  {V : Type*} [Fact p.Prime] [AddCommGroup V] [Module ℤ_[p] V]
  {L L' L'' : Submodule ℤ_[p] V} {m n : ℕ}

/-- If `L` has length at most `m` modulo `L'` and `L'` has length at most `n` modulo `L''`, then
`L` has length at most `m + n` modulo `L''`. -/
lemma relLength_trans (h_left : relLength L L' ≤ m) (h_right : relLength L' L'' ≤ n) :
    relLength L L'' ≤ ↑(m + n) :=
  -- Work modulo `L''` and filter the image of `L` by the image of `L'`.
  let π : V →ₗ[ℤ_[p]] V ⧸ L'' := L''.mkQ
  calc relLength L L'' = relLength (L.map π) (L'.map π) + length ℤ_[p] ↥(L.map π ⊓ L'.map π) := by
        rw [relLength_eq_length_map_mkQ, relLength_add_length_inf]
    _ ≤ relLength L ((L'.map π).comap π) + relLength L' L'' := by
        grw [length_mono inf_le_right, relLength_comap, relLength_eq_length_map_mkQ L']
    _ ≤ relLength L L' + relLength L' L'' := by grw [relLength_mono le_rfl (le_comap_map π L')]
    _ ≤ ↑(m + n) := by grw [h_left, h_right, Nat.cast_add]

end New.Lift

end RelativeLength

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.ExponentLattices
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- `x` has orders `c` at the letter `i` if and only if it lies in `L.kisinLocAinf` and in the
part at `i`, and `L.valueAt a μ x` lies in `hodgeFil (c a u)` for all `a`, all jumps `u` at the
letter `i.stepBack a` and all forms `μ` of type `u` at that letter. -/
lemma mem_withOrders_iff :
    x ∈ L.withOrders i c ↔
      x ∈ L.kisinLocAinf ∧ x ∈ L.letterPart i ∧ ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a),
        ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c a u) :=
  and_assoc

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

/-! ### Divisibility of `g x - x` by `zTau` -/


/-! ### Frobenius, values and retractions -/

/-! ### The gap rule and depth -/

end JumpLattice

end New.Lift.KummerChart

end ExponentLattices

/-! ## Invariants modulo a submodule and the depth lemma -/

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.Submodule _root_.DistribSMul _root_.algebraMap

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient}
  (Q : Submodule Ainf L.Ambient)

/-- Let the Kummer chart be unramified: `E = z + p` and the ramification index is `1`, so that the
number `d = k.differentBound` is `0`. Then the cost `k.cost a n = v_p(n) + d + 3a` is at most `3a`
if `n = 0` or `p` does not divide `n`. -/
lemma cost_le_of_isUnramified (hk : k.IsUnramified) (hn : (p : ℤ) ∣ n → n = 0) :
    k.cost a n ≤ 3 * a := by
  obtain ⟨-, -, h_different⟩ := hk
  have h_val : padicValInt p n = 0 := by grind [padicValInt.eq_zero_iff]
  simp [cost, h_val, h_different]

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SidePoints
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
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

/-- Under the gap condition, the only multiple of `p` in the windows of radius `n` around `0`,
`b` and `-b` is `0`. -/
lemma NoMultipleNear.eq_zero_of_dvd {p n : ℕ} {b y : ℤ} (h_gap : NoMultipleNear p n b)
    (hy : y ∈ twoWindows n b ∪ twoWindows n (-b)) (h_dvd : (p : ℤ) ∣ y) : y = 0 := by
  by_contra hy_ne
  exact h_gap y hy_ne (by grind) h_dvd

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SafeMoves
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- A jump `u` of `U` in the windows (`FitsWindows η σ β V`: the low window `[-η, η]` or the far
window `σ [β, β + V]`) is low, or `u` lies in `[β, β + V]`, or `-u` does. -/
lemma low_or_far_of_fitsWindows {η β V : ℕ} {σ : ℤˣ} {U : Finset ℤ} {u : ℤ}
    (hU : FitsWindows η σ β V U) (hu : u ∈ U) :
    -η ≤ u ∧ u ≤ η ∨ β ≤ u ∧ u ≤ β + V ∨ β ≤ -u ∧ -u ≤ β + V :=
  (hU u hu).imp_right (Or.imp And.right And.right)

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.DeepPoints
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Deep points and scaled cup coboundaries for a gap below zero or nonpositive jumps

A side `S` (`New.Lift.KummerChart.PairingSide`) has sets `S.jumpSet i` that hold the jumps at
each letter `i`. `S.pointsOver c i κ lo o` is the set of points over `p ^ κ c` at the letter `i`,
with orders `lo` and depth `o`. The steps from a depth `o` to a depth `o'` are the integers `y`
with `o l u ≤ y < o' l u`, each taken at its level `l`. The level `0` belongs to the prime `E` of
the chart `k`, and `d = k.differentBound`. This file raises the depth of points when all steps
occur at the level `0`, and bounds the cost of this with `New.Lift.KummerChart.cost`. It deduces
the cup conditions for paired sides in two cases: when no jump lies in `[-a, 0)`, and when the
chart is unramified and all jumps of the second side lie in `[-η, 0]`.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_noMultipleNear`: the depth can be raised
  at a cost of `p ^ ((8 n + 4) d)`. This needs every step to occur at `E` and within distance `n` of
  `0`, `b` or `-b`, and `p` to divide no nonzero integer within `n` of these.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_gap`,
  `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_jumps_nonpos`: the cup
  conditions when no jump lies in `[-a, 0)`, and when all jumps of `S'` lie in `[-η, 0]`.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_killsCokernel`: paired
  sides satisfy the cup conditions with exponent `H` when `3 (κ + (48 (a + η + W) + 4) d) ≤ H`. The
  hypotheses are these. The cokernels are killed. The jumps lie in opposite windows. At every `i`,
  `p` divides no nonzero integer within `6 (a + η + W)` of `0`, `b i` or `-b i`. Either no jump lies
  in `[-a, 0)`, or the chart is unramified and all jumps of `S'` lie in `[-η, 0]`.

Notions from other files:
* `New.Lift.KummerChart`: a Kummer chart `k` of the group `Γ` over `G_p`: a ring `Λ⟦z⟧` inside
  `A_inf` with a distinguished element `E` (`E = z + p` if the chart is unramified) and a subgroup
  `Γ'` of `Γ` of index prime to `p`. Its letters are the units of the residue field
  `𝔽_{p ^ k.f}`; a letter singles out embeddings of the coefficients, and `i.stepBack l` is the
  letter `l` steps of Frobenius before `i`.
* `New.Lift.KummerChart.PairingSide`: one side of a pairing: lattices `Y` and `paramLattice`, an
  `O`-linear map `cocycleMap` from `paramLattice` to the crystalline cocycles `Z_f(Y)`, and for each
  letter a finite set of integers that contains `0`. `S.extensionLattice` is the extension of the
  trivial lattice `paramLattice` by `Y` given by the cocycles of `S`, with the jump sets of `S`.
* Orders `o l u` prescribe, for every level `l` and jump `u` at `i.stepBack l`, a power of the
  uniformiser of `B_dR⁺` that divides the value of an element on the line `u` at the level `l`. An
  element has depth `o` if its differences with its translates by `Γ'` have orders `o`.
* `New.Lift.KummerChart.cost`: the cost `k.cost l n = v_p(n) + d + 3 l` of the step `n` at the level
  `l`, with `v_p(0) = 0`; here `d = 0` if the index `e` of the chart is `1`, and `d = v_p(e) + 1`
  otherwise.
* `New.Lift.KummerChart.PairingSide.KillsCokernel`: `p ^ κ * E ^ a` kills the cokernel at the letter
  `i`: it multiplies the letter-`i` part of `A_inf ⊗ C` into the image of the extension's module of
  standard exponents of level `0`.
* `New.Lift.FitsWindows`: `FitsWindows η ε b W U` says that `U` lies in the union of the low window
  `[-η, η]` and the far window `ε • [b, b + W]`.
* `New.Lift.Pairing.IsScaledCupCoboundary`: the cup conditions with exponent `H` for `c` and `c'`:
  the cup product of the cocycles `S.cocycleMap c` and `p ^ H • S'.cocycleMap c'` is a continuous
  coboundary.

## Relation to the literature

See `New.Congruences.Lifting.FewLowJumps` for related work.
-/

namespace New.Lift.KummerChart.PairingSide

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Period _root_.Int _root_.Finset.Int

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
variable {k : KummerChart Γ} {O : Coeffs} {S S' : PairingSide O}

/-- The integers within `n` of `0`, `b` or `-b`, described by inequalities. -/
lemma mem_twoWindows_union_iff {n : ℕ} {b y : ℤ} :
    y ∈ twoWindows n b ∪ twoWindows n (-b) ↔
      -n ≤ y ∧ y ≤ n ∨ b - n ≤ y ∧ y ≤ b + n ∨ -b - n ≤ y ∧ y ≤ -b + n := by
  grind

end New.Lift.KummerChart.PairingSide
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.FewLowJumps
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Few low jumps: length lost to depth and a submodule cupping to zero

For a side `S` (`New.Lift.KummerChart.PairingSide`), orders and depths are functions `o l u` of a
level `l` and a line `u`. The level `0` belongs to the prime `E` of the chart `k`.
`New.relLength S T` is the length of `S / (S ⊓ T)`. A point `x` of the extension lies in
`S.deepElements i c` if it lies over a constant at `i` and has the depth `c`: the differences
`g • x - x` have exponents `c` for all `g` in the subgroup `Γ'` of the chart. On an unramified
chart, this file bounds the length lost when the depth is raised, for a side with few jumps in the
low window. It concludes that most constants have deep points above them, and that these constants
satisfy the cup conditions with exponent `0`.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.deepConstants`: the constants below the points of the extension
  with a given pole order and depth.
* `New.Lift.KummerChart.PairingSide.exists_relLength_le_and_isScaledCupCoboundary`: the submodule of
  bounded colength that cups to zero.

Notions from other files:
* `New.Lift.KummerChart`: a Kummer chart `k` of the group `Γ` over `G_p`: a ring `Λ⟦z⟧` inside
  `A_inf` with a distinguished element `E` (`E = z + p` if the chart is unramified) and a subgroup
  `Γ'` of `Γ` of index prime to `p`. Its letters are the units of the residue field
  `𝔽_{p ^ k.f}`; a letter singles out embeddings of the coefficients, and `i.stepBack l` is the
  letter `l` steps of Frobenius before `i`.
* `New.Lift.KummerChart.PairingSide`: one side of a pairing: lattices `Y` and `paramLattice`, an
  `O`-linear map `cocycleMap` from `paramLattice` to the crystalline cocycles `Z_f(Y)`, and for each
  letter a finite set of integers that contains `0`. `S.extensionLattice` is the extension of the
  trivial lattice `paramLattice` by `Y` given by the cocycles of `S`, with the jump sets of `S`.
* Orders `o l u` prescribe, for every level `l` and jump `u` at `i.stepBack l`, a power of the
  uniformiser of `B_dR⁺` that divides the value of an element on the line `u` at the level `l`. An
  element has depth `o` if its differences with its translates by `Γ'` have orders `o`.
* `New.Lift.KummerChart.cost`: the cost `k.cost l n = v_p(n) + d + 3 l` of the step `n` at the level
  `l`, with `v_p(0) = 0`; here `d = 0` if the index `e` of the chart is `1`, and `d = v_p(e) + 1`
  otherwise.
* `New.Lift.KummerChart.PairingSide.KillsCokernel`: `p ^ κ * E ^ a` kills the cokernel at the letter
  `i`: it multiplies the letter-`i` part of `A_inf ⊗ C` into the image of the extension's module of
  standard exponents of level `0`.
* `New.Lift.FitsWindows`: `FitsWindows η ε b W U` says that `U` lies in the union of the low window
  `[-η, η]` and the far window `ε • [b, b + W]`.
* `New.Lift.Pairing.IsScaledCupCoboundary`: the cup conditions with exponent `H` for `c` and `c'`:
  the cup product of the cocycles `S.cocycleMap c` and `p ^ H • S'.cocycleMap c'` is a continuous
  coboundary.

## Relation to the literature

See `New.Congruences.Lifting.CutExponentBounds` and `New.Congruences.Lifting.CupOrthogonalityBounds`
for related work.
-/

section FewLowJumps

namespace New.Lift.KummerChart.PairingSide

open _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Period _root_.Int _root_.Finset.Int

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]

section DeepConstants

variable {k : KummerChart Γ} {O : k.Coeffs}

variable {S : k.PairingSide O} {i : k.Letter} {c : ℕ → ℤ → ℤ}

/-- Raising `c a u` by `1` removes the step `⟨u, c a u⟩` from the steps `⟨v, n⟩` with `v ∈ U` and
`c a v ≤ n < d v`. -/
lemma sigma_Ico_raiseOrder (U : Finset ℤ) (a : ℕ) (u : ℤ) (d : ℤ → ℤ) :
    (U.sigma fun v : ℤ ↦ Ico (raiseOrder c a u a v) (d v)) =
      (U.sigma fun v : ℤ ↦ Ico (c a v) (d v)).erase ⟨u, c a u⟩ := by
  ext ⟨v, n⟩
  grind [raiseOrder]

/-- All steps at one level. Let `S` be a side on an unramified chart `k`, `i` a letter, and
`S.deepConstants i 0 c` the constants at `i` below elements of the extension without pole and of
depth `c`. Suppose no multiple of `p` lies strictly between `c 0 v` and `c 0 v + p ^ a`,
`c l u ≥ -u` on the jumps `u ∈ S.jumpSet (i.stepBack l)`, and `c' ≤ c` there for `l ≠ a`. If `c' a`
is antitone on the jumps at `i.stepBack a`, then the quotient of these constants by those of depth
`c'` has length at most the sum, over the steps `⟨u, n⟩` with `c a u ≤ n < c' a u`, of the cost
`k.cost a n = v_p(n) + 3 a` times the residue degree `k.f` times the multiplicity of the jump
`u`. -/
lemma relLength_deepConstants_le_sum_cost (hk : k.IsUnramified) {a : ℕ} {c' : ℕ → ℤ → ℤ}
    (h_free : ∀ v : ℤ, ∀ n ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ n)
    (hc_ge : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), -u ≤ c l u)
    (hc'_le : ∀ l : ℕ, l ≠ a → ∀ u ∈ S.jumpSet (i.stepBack l), c' l u ≤ c l u)
    (h_anti : AntitoneOn (c' a) (S.jumpSet (i.stepBack a))) :
    relLength (S.deepConstants i 0 c) (S.deepConstants i 0 c') ≤
      (∑ s ∈ (S.jumpSet (i.stepBack a)).sigma fun u : ℤ ↦ Ico (c a u) (c' a u),
        k.cost a s.snd * (k.f * S.jumpMultiplicity (i.stepBack a) s.fst) : ℕ) := by
  -- Induct on the set of steps left, taking the first step on the least line that is not yet at
  -- its target.
  induction' h_steps : (S.jumpSet (i.stepBack a)).sigma fun u ↦ Ico (c a u) (c' a u)
    using eraseInduction with I ih generalizing c
  subst h_steps
  by_cases! h_left : ∀ v ∈ S.jumpSet (i.stepBack a), c' a v ≤ c a v
  · -- No step is left: the depth `c` implies the depth `c'`.
    have h_all_le : ∀ l : ℕ, ∀ v ∈ S.jumpSet (i.stepBack l), c' l v ≤ c l v := by
      intro l v hv
      obtain rfl | hl := eq_or_ne l a
      exacts [h_left v hv, hc'_le l hl v hv]
    have h_le : S.deepElements i c ≤ S.deepElements i c' :=
      fun x ⟨h_const, h_inv⟩ ↦ ⟨h_const, fun g ↦ mem_withOrders_of_le (h_inv g) h_all_le⟩
    exact (relLength_eq_zero.2 (map_mono (inf_le_inf_left _ h_le))).trans_le bot_le
  obtain ⟨u, ⟨hu, hu_lt⟩, h_min⟩ : ∃ u : ℤ, (u ∈ S.jumpSet (i.stepBack a) ∧ c a u < c' a u) ∧
      ∀ v ∈ S.jumpSet (i.stepBack a), c a v < c' a v → u ≤ v := by
    simpa using exists_min_image _ id (filter_nonempty_iff.2 h_left)
  have h_ord : ∀ v ∈ S.jumpSet (i.stepBack a), v < u → c a u < c a v := fun v hv hvu ↦
    calc c a u < c' a u := hu_lt
      _ ≤ c' a v := h_anti hv hu hvu.le
      _ ≤ c a v := not_lt.1 fun hv_lt ↦ (h_min v hv hv_lt).not_gt hvu
  have h_free_raised : ∀ v : ℤ, ∀ n ∈ Ioo (raiseOrder c a u 0 v)
      (raiseOrder c a u 0 v + p ^ a), ¬(p : ℤ) ∣ n := by
    obtain rfl | ha := eq_or_ne a 0
    · simp only [mem_Ioo, pow_zero]
      omega
    · simpa [raiseOrder, ha.symm] using h_free
  have h_le_raised (l : ℕ) (v : ℤ) : c l v ≤ raiseOrder c a u l v := by
    rw [raiseOrder]
    omega
  have h_mem : ⟨u, c a u⟩ ∈ (S.jumpSet (i.stepBack a)).sigma fun v ↦ Ico (c a v) (c' a v) :=
    mem_sigma.2 ⟨hu, left_mem_Ico.2 hu_lt⟩
  rw [← add_sum_erase _ _ h_mem]
  -- The raised depth still satisfies the hypotheses, and has one step less.
  exact relLength_trans (relLength_deepConstants_raiseOrder_le hk h_free hc_ge h_ord)
    (ih _ h_mem h_free_raised (fun l v hv ↦ (hc_ge l v hv).trans (h_le_raised l v))
      (fun l hl v hv ↦ (hc'_le l hl v hv).trans (h_le_raised l v))
      (sigma_Ico_raiseOrder _ a u (c' a)))

/-- Raising the depth at one level `a` costs bounded length. Let `S` be a side on an unramified
chart `k`, `i` a letter, and `S.deepConstants i 0 c` the constants at `i` below elements of the
extension without pole and of depth `c`. Let `n j` and `r j` bound the residue degree `k.f` times
the numbers of jumps at `j` in `[-η, η]` and of all jumps, counted with multiplicity. Suppose no
multiple of `p` lies strictly between `c 0 v` and `c 0 v + p ^ a`, that `c l u ≥ -u` on the jumps at
`i.stepBack l`, and that `c' ≤ c` there for `l ≠ a`. If `c' a` is antitone on the jumps at
`i.stepBack a`, and the costs `k.cost a y = v_p(y) + 3 a` of the steps `c a u ≤ y < c' a u` add up
to at most `costAll` (plus `costLow` when `|u| ≤ η`), then the quotient of the constants of depth
`c` by those of depth `c'` has length at most
`costAll * r (i.stepBack a) + costLow * n (i.stepBack a)`. -/
lemma relLength_deepConstants_le (c' : ℕ → ℤ → ℤ) (hk : k.IsUnramified) {η : ℕ} {n r : Letter → ℕ}
    (hn : ∀ j : Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j)
    (hr : ∀ j : Letter, ∑ u ∈ S.jumpSet j, k.f * S.jumpMultiplicity j u ≤ r j)
    (a costAll costLow : ℕ) (h_free : ∀ v : ℤ, ∀ y ∈ Ioo (c 0 v) (c 0 v + p ^ a), ¬(p : ℤ) ∣ y)
    (hc_ge : ∀ l : ℕ, ∀ u ∈ S.jumpSet (i.stepBack l), -u ≤ c l u)
    (hc'_le : ∀ l : ℕ, l ≠ a → ∀ u ∈ S.jumpSet (i.stepBack l), c' l u ≤ c l u)
    (h_anti : AntitoneOn (c' a) (S.jumpSet (i.stepBack a)))
    (h_cost : ∀ u ∈ S.jumpSet (i.stepBack a),
      ∑ y ∈ Ico (c a u) (c' a u), k.cost a y ≤
        costAll + if u ∈ Icc (-η : ℤ) η then costLow else 0) :
    relLength (S.deepConstants i 0 c) (S.deepConstants i 0 c') ≤
      (costAll * r (i.stepBack a) + costLow * n (i.stepBack a) : ℕ) := by
  -- Bound the sum over the steps line by line.
  set i' : Letter := i.stepBack a
  grw [relLength_deepConstants_le_sum_cost hk h_free hc_ge hc'_le h_anti, Nat.cast_le, sum_sigma]
  calc _ ≤ ∑ u ∈ S.jumpSet i',
          (costAll + if u ∈ Icc (-η : ℤ) η then costLow else 0) * (k.f * S.jumpMultiplicity i' u) :=
        sum_le_sum fun u hu ↦ by grw [← h_cost u hu, sum_mul]
    _ = costAll * ∑ u ∈ S.jumpSet i', k.f * S.jumpMultiplicity i' u +
          costLow * ∑ u ∈ S.jumpSet i' ∩ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity i' u := by
        rw [mul_sum, mul_sum, ← sum_ite_mem, ← sum_add_distrib]
        simp only [add_mul, ite_mul, zero_mul]
    _ ≤ costAll * r i' + costLow * n i' := by grw [hr, inter_subset_right, hn]

end DeepConstants

/-- In the unramified chart the steps `0, …, N` at the level `0` together cost `v_p(N!)`. Here the
cost of a step `n` at the level `0` is `v_p(n) + k.differentBound`. -/
lemma sum_cost_zero_eq_padicValNat_factorial {k : KummerChart Γ} (hk : k.IsUnramified) (N : ℕ) :
    ∑ m ∈ Ico (0 : ℤ) (N + 1), k.cost 0 m = padicValNat p N.factorial := by
  have h_cost (m : ℤ) : k.cost 0 m = padicValInt p m := by simp [cost, hk.2]
  simp only [h_cost]
  induction N with
  | zero => simp [show Ico (0 : ℤ) 1 = {0} from rfl]
  | succ N ih =>
    rw [Nat.cast_succ, ← insert_Ico_right_eq_Ico_add_one (by positivity), sum_insert (by simp), ih,
      ← Nat.cast_succ, padicValInt.of_nat, Nat.factorial_succ,
      padicValNat.mul N.succ_ne_zero N.factorial_ne_zero]

/-- In the unramified chart the steps `0, …, N` at the level `0` together cost at most `m` if
`N ≤ (p - 1) m`, by Legendre's formula. -/
lemma sum_cost_zero_le {k : KummerChart Γ} (hk : k.IsUnramified) {N m : ℕ} (hN : N ≤ (p - 1) * m) :
    ∑ y ∈ Ico (0 : ℤ) (N + 1), k.cost 0 y ≤ m := by
  rw [sum_cost_zero_eq_padicValNat_factorial hk]
  refine le_of_mul_le_mul_left ?_ (tsub_pos_of_lt (Fact.out : p.Prime).one_lt)
  grw [sub_one_mul_padicValNat_factorial, Nat.sub_le, hN]

/-- Let the Kummer chart `k` of the prime `p ≥ 5` be unramified, so that the cost `k.cost 0 y` of
the step `y` at the level `0` is `v_p(y)`, with `v_p(0) = 0`. Let `β + W + η ≤ (p - 3) a`, let `p`
divide no nonzero integer within `6 (a + η + W)` of `0` or `± β`, and let `t` be the least multiple
of `p` that is at least `β + W + a + η`. For `u` in `[-η, η]` or in `-[β, β + W]`, the steps `y`
with `2a + η - u ≤ y < t` cost at most `a + 1` together, and nothing if `u` is not in
`[-η, η]`. -/
lemma sum_cost_zero_Ico_multiple_le {k : KummerChart Γ} (hk : k.IsUnramified) (hp : 5 ≤ p)
    {a η W β : ℕ} {u t : ℤ}
    (h_top : β + W + η ≤ (p - 3) * a) (h_gap : NoMultipleNear p (6 * (a + η + W)) (β : ℤ))
    (hu : (-η ≤ u ∧ u ≤ η) ∨ (β ≤ -u ∧ -u ≤ β + W)) (ht_dvd : (p : ℤ) ∣ t)
    (_ht_ge : β + W + a + η ≤ t) (ht_lt : t < β + W + a + η + p) :
    ∑ y ∈ Ico (2 * a + η - u) t, k.cost 0 y ≤ if u ∈ Icc (-η : ℤ) η then a + 1 else 0 := by
  split_ifs with h_low
  · -- the steps lie in `[0, t]`, and `t ≤ (p - 1) (a + 1)`
    have h_split : (p - 1) * (a + 1) = (p - 3) * a + 2 * a + (p - 1) := by
      rw [show p - 1 = p - 3 + 2 by omega]
      ring
    have h_bound : t.toNat ≤ (p - 1) * (a + 1) := by omega
    have h_sub : Ico (2 * a + η - u) t ⊆ Ico (0 : ℤ) (t.toNat + 1) :=
      Ico_subset_Ico (by grind) (by omega)
    exact (sum_le_sum_of_subset h_sub).trans (sum_cost_zero_le hk h_bound)
  · -- a step `y < t` divisible by `p` has `y ≤ t - p`, so it is near `β` and hence is `0`
    refine sum_nonpos fun y hy ↦ cost_le_of_isUnramified hk fun h_dvd ↦
      h_gap.eq_zero_of_dvd ?_ h_dvd
    have h_dist : (p : ℤ) ≤ t - y := le_of_dvd (sub_pos.2 (mem_Ico.1 hy).2) (ht_dvd.sub h_dvd)
    grind [mem_twoWindows_union_iff]

/-- Let the Kummer chart `k` be unramified, so that the cost `k.cost 1 y` of the step `y` at the
level `1` is `v_p(y) + 3`. Let `6 (a + η + W) < β`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± β`, and let `u` lie in `[-η, η]` or in `σ • [β, β + W]`. The depth
`negativeWindowDepth a η W β' 1 u` is `W + 1 - u`, plus `2a` if `|u| ≤ η`; the window start `β'`
enters this function only at the level `0`, so it is arbitrary here. The steps `y ≥ -u` below this
depth cost at most `3 (W + 1)`, plus `6a` if `|u| ≤ η`. -/
lemma sum_cost_one_Ico_negativeWindowDepth_le {k : KummerChart Γ} (hk : k.IsUnramified)
    {a η W β : ℕ} (β' : ℕ) {σ : ℤˣ} {U : Finset ℤ} {u : ℤ} (h_far : 6 * (a + η + W) < β)
    (h_gap : NoMultipleNear p (6 * (a + η + W)) (β : ℤ)) (h_window : FitsWindows η σ β W U)
    (hu : u ∈ U) :
    ∑ y ∈ Ico (-u) (negativeWindowDepth a η W β' 1 u), k.cost 1 y ≤
      3 * (W + 1) + if u ∈ Icc (-η : ℤ) η then 6 * a else 0 := by
  have h_depth :
      negativeWindowDepth a η W β' 1 u = W + 1 - u + if -η ≤ u ∧ u ≤ η then 2 * a else 0 := by
    simp [negativeWindowDepth, abs_le]
  -- there are at most `W + 1 + 2 a` steps, each prime to `p` or `0`, hence of cost at most `3`
  have h_step : ∀ y ∈ Ico (-u) (negativeWindowDepth a η W β' 1 u), k.cost 1 y ≤ 3 * 1 := fun y hy ↦
    cost_le_of_isUnramified hk
      (h_gap.eq_zero_of_dvd (by grind [low_or_far_of_fitsWindows h_window hu]))
  grw [sum_le_card_nsmul _ _ _ h_step, h_depth, Int.card_Ico, smul_eq_mul]
  grind

/-- Let `S` be a side on an unramified Kummer chart `k` and `p ≥ 5`. At every letter `j` let
`b j + W + η ≤ (p - 3) a` and `6 (a + η + W) < b j`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± b j`, let the jumps of `S` lie in `[-η, η]` or in
`ε j • [b j, b j + W]`, and let `n j` and `r j` bound the residue degree `k.f` times the numbers of
low jumps and of all jumps, counted with multiplicity. Let `ε i = -1` and let `m = i.stepBack 1` be
the previous letter. `S.deepConstants i 0 o` consists of the constants at `i` below elements of the
extension without pole (orders `-u` on the line of each jump `u`) and of depth `o`. The depth
`raisedOrdersAtZero (2a + η)` is `2a + η - u` at the level `0` and `-u` above; the depth
`negativeWindowDepth a η W (b i)` is `b i + W + a + η` at the level `0`, `W + 1 - u` (plus `2a` if
`|u| ≤ η`) at the level `1`, and `-u` above. The quotient of the constants for the first depth by
those for the second has length at most `(a + 1) n i + 3 (W + 1) r m + 6a n m`. -/
lemma relLength_deepConstants_negativeWindowDepth_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ j : k.Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ j : k.Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : k.Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j))
    (hn : ∀ j : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j)
    (hr : ∀ j : k.Letter, ∑ u ∈ S.jumpSet j, k.f * S.jumpMultiplicity j u ≤ r j)
    (i : k.Letter) (hε : ε i = -1) :
    relLength (S.deepConstants i 0 (raisedOrdersAtZero (2 * a + η)))
        (S.deepConstants i 0 (negativeWindowDepth a η W (b i))) ≤
      ↑((a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by
  -- Use `relLength_deepConstants_le` twice: change the depth at the level `0` to a constant
  -- multiple of `p` (where it falls, nothing is paid), then raise the depth at the level `1`.
  have hp_pos : (0 : ℤ) < p := natCast_pos.2 p.pos_of_neZero
  have h_win : ∀ u ∈ S.jumpSet i, (-η ≤ u ∧ u ≤ η) ∨ (b i ≤ -u ∧ -u ≤ b i + W) := by
    simpa [FitsWindows, hε] using h_window i
  -- `q * p` is the least multiple of `p` that is at least `b i + W + a + η`
  obtain ⟨q, hq_ge, hq_lt⟩ : ∃ q : ℤ, b i + W + a + η ≤ q * p ∧ q * p < b i + W + a + η + p := by
    simpa using (existsUnique_add_zsmul_mem_Ico hp_pos 0 (b i + W + a + η)).exists
  let d (l : ℕ) (u : ℤ) : ℤ := if l = 0 then q * p else -u
  -- Level `0`: far lines are free, and a low line costs at most `a + 1`.
  have h_cost_zero : ∀ u ∈ S.jumpSet i, ∑ y ∈ Ico (raisedOrdersAtZero (2 * a + η) 0 u) (d 0 u),
    k.cost 0 y ≤
      0 + if u ∈ Icc (-η : ℤ) η then a + 1 else 0 := fun u hu ↦ by
    simpa [d, raisedOrdersAtZero] using sum_cost_zero_Ico_multiple_le hk hp (hb_le i) (hb_gap i)
      (h_win u hu)
      (dvd_mul_left _ q) hq_ge hq_lt
  have h_level_zero : relLength (S.deepConstants i 0 (raisedOrdersAtZero (2 * a + η)))
      (S.deepConstants i 0 d) ≤ ↑(0 * r i + (a + 1) * n i) := by
    refine relLength_deepConstants_le d hk hn hr 0 0 (a + 1) (fun v y hy ↦ ?_)
      (fun l u _ ↦ ?_) (fun l hl u _ ↦ ?_) antitoneOn_const h_cost_zero
    · rw [mem_Ioo, pow_zero] at hy
      omega
    · simp only [raisedOrdersAtZero]
      omega
    · simp only [d, raisedOrdersAtZero]
      omega
  -- Level `1`: a line has `W + 1` steps, `2 * a` more if it is low; each costs at most `3`.
  set m : Letter := i.stepBack 1
  have hm_far : 6 * (a + η + W) < b m := hb_gt m
  have h_cost_one : ∀ u ∈ S.jumpSet m, ∑ y ∈ Ico (d 1 u) (negativeWindowDepth a η W (b i) 1 u),
    k.cost 1 y ≤
      3 * (W + 1) + if u ∈ Icc (-η : ℤ) η then 6 * a else 0 := fun u hu ↦ by
    simpa [d] using
      sum_cost_one_Ico_negativeWindowDepth_le hk (b i) hm_far (hb_gap m) (h_window m) hu
  have h_anti : AntitoneOn (negativeWindowDepth a η W (b i) 1) (S.jumpSet m) := fun u hu v hv h_le ↦
    by
    have hu_win := low_or_far_of_fitsWindows (h_window m) hu
    have hv_win := low_or_far_of_fitsWindows (h_window m) hv
    simp only [negativeWindowDepth, one_ne_zero, ite_false, ite_true, abs_le]
    lia
  have h_level_one : relLength (S.deepConstants i 0 d)
      (S.deepConstants i 0 (negativeWindowDepth a η W (b i))) ≤
        ↑(3 * (W + 1) * r m + 6 * a * n m) := by
    refine relLength_deepConstants_le _ hk hn hr 1 _ _ (fun _ y hy ↦ ?_) ?_ ?_ h_anti h_cost_one
    · -- no multiple of `p` lies strictly between `q * p` and `q * p + p`
      exact (not_dvd_iff_lt_mul_succ y hp_pos).2 ⟨q, by simpa [d, mul_comm, mul_add] using hy⟩
    · -- the jumps `u` at `i` have `-u ≤ b i + W + η ≤ q * p`
      rintro (_ | l) u hu
      · have hu_win : (-η ≤ u ∧ u ≤ η) ∨ (b i ≤ -u ∧ -u ≤ b i + W) := h_win u hu
        simp only [d, ite_true]
        omega
      · simp [d]
    · -- at the level `0` the depth only falls, from `q * p` to `b i + W + a + η`
      rintro (_ | _ | l) hl u -
      · simpa only [d, negativeWindowDepth, ite_true] using hq_ge
      · exact absurd rfl hl
      · simp [d, negativeWindowDepth]
  simpa using relLength_trans h_level_zero h_level_one

/-- Let `S` be a side on an unramified Kummer chart `k` and `p ≥ 5`. At every letter `j` let
`b j + W + η ≤ (p - 3) a` and `6 (a + η + W) < b j`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± b j`, let the jumps of `S` lie in `[-η, η]` or in
`ε j • [b j, b j + W]`, and let `n j` and `r j` bound the residue degree `k.f` times the numbers of
low jumps and of all jumps, counted with multiplicity. The constants at the letter `i` are the
letter-`i` parts `S.constantAt i d` of `1 ⊗ d` for `d` in `S.paramLattice`. Their quotient by those
that lie below an element of the extension without pole whose differences with its translates by the
group of the chart have orders `fewLowJumpsDepth a η W (b i) (ε i)` has length at most
`(2a + 1) n i + 3 (W + 1) r m + 6a n m`, where `m = i.stepBack 1` is the previous letter. -/
lemma relLength_constantAt_deepConstants_le {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ j : k.Letter, b j + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ j : k.Letter, 6 * (a + η + W) < b j)
    (hb_gap : ∀ j : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b j))
    (h_window : ∀ j : k.Letter, FitsWindows η (ε j) (b j) W (S.jumpSet j))
    (hn : ∀ j : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity j u ≤ n j)
    (hr : ∀ j : k.Letter, ∑ u ∈ S.jumpSet j, k.f * S.jumpMultiplicity j u ≤ r j) (i : k.Letter) :
    relLength (S.constantAt i).range (S.deepConstants i 0 (fewLowJumpsDepth a η W (b i) (ε i))) ≤
      ↑((2 * a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by
  have h_pole : relLength (S.constantAt i).range
    (S.deepConstants i 0 (raisedOrdersAtZero (2 * a + η))) ≤
      ↑(a * n i) :=
    relLength_constantAt_range_deepConstants_le hk hp hb_le hb_gt hb_gap h_window hn i
  rw [fewLowJumpsDepth]
  split_ifs with hε
  · exact h_pole.trans (mod_cast by lia)
  · exact (relLength_trans h_pole (relLength_deepConstants_negativeWindowDepth_le hk hp hb_le hb_gt
    hb_gap
      h_window hn hr i ((units_eq_one_or _).resolve_left hε))).trans (mod_cast by lia)

/-- Let `S` be a side on an unramified chart `k` and `p ≥ 5`. At every letter `i` let
`b i + W + η ≤ (p - 3) a` and `6 (a + η + W) < b i`, let `p` divide no nonzero integer within
`6 (a + η + W)` of `0` or `± b i`, let the jumps lie in `[-η, η]` or in `ε i • [b i, b i + W]`, and
let `n i` and `r i` bound the residue degree `k.f` times the numbers of low jumps and of all jumps,
counted with multiplicity. Take the `d` in `S.paramLattice` such that at every letter `i` the
letter-`i` part `S.constantAt i d` of `1 ⊗ d` lies below an element of the extension without pole
whose differences with its translates by the group of the chart have the orders
`fewLowJumpsDepth a η W (b i) (ε i)`. They form a `ℤ_[p]`-submodule of `S.paramLattice` with
quotient of length at most `11 ∑ i, (n i (a + 1) + r i (W + 1))`. -/
lemma relLength_iInf_comap_deepConstants_le_oai {k : KummerChart Γ} {O : k.Coeffs}
    {S : k.PairingSide O} (hk : k.IsUnramified) (hp : 5 ≤ p) {a η W : ℕ}
    {b n r : k.Letter → ℕ} {ε : k.Letter → ℤˣ} (hb_le : ∀ i : k.Letter, b i + W + η ≤ (p - 3) * a)
    (hb_gt : ∀ i : k.Letter, 6 * (a + η + W) < b i)
    (hb_gap : ∀ i : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b i))
    (h_window : ∀ i : k.Letter, FitsWindows η (ε i) (b i) W (S.jumpSet i))
    (hn : ∀ i : k.Letter, ∑ u ∈ Icc (-η : ℤ) η, k.f * S.jumpMultiplicity i u ≤ n i)
    (hr : ∀ i : k.Letter, ∑ u ∈ S.jumpSet i, k.f * S.jumpMultiplicity i u ≤ r i) :
    relLength (⊤ : Submodule ℤ_[p] S.paramLattice)
        (⨅ i : k.Letter, (S.deepConstants i 0 (fewLowJumpsDepth a η W (b i) (ε i))).comap
          (S.constantAt i)) ≤
      (11 * ∑ i : k.Letter, (n i * (a + 1) + r i * (W + 1)) : ℕ) := by
  have h_len (i : Letter) :
      relLength ⊤ ((S.deepConstants i 0 (fewLowJumpsDepth a η W (b i) (ε i))).comap
          (S.constantAt i)) ≤
        ↑((2 * a + 1) * n i + (3 * (W + 1) * r (i.stepBack 1) + 6 * a * n (i.stepBack 1))) := by
    rw [relLength_comap, Submodule.map_top]
    exact relLength_constantAt_deepConstants_le hk hp hb_le hb_gt hb_gap h_window hn hr i
  -- `i ↦ i.stepBack 1` permutes the letters
  have h_perm (f : Letter → ℕ) : ∑ i : Letter, f (i.stepBack 1) = ∑ i : Letter, f i := by
    simp [Equiv.sum_comp]
  grw [relLength_iInf_le, sum_le_sum fun i _ ↦ h_len i]
  norm_cast
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, h_perm]
  lia

end New.Lift.KummerChart.PairingSide

end FewLowJumps
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le_oai := @GRHReadable.New.Lift.KummerChart.PairingSide.relLength_iInf_comap_deepConstants_le_oai
