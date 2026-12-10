-- Prove2me | solution 1 for GRHReadable.New.Selmer.nonempty_characterRows
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:12:52.397022+00:00
-- url     : https://prove2.me/submissions/f3dfe548-24f8-4546-bbf7-3aeb9f06ca82

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Average.finite_largeWeightSubmodule _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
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

variable [DVR O]

/-! ### Length bounds over a discrete valuation ring -/

/-- Let O be a discrete valuation ring and aO^n ⊆ L ⊆ O^n, a ≠ 0. There are a square matrix M with
rows in L and a submodule S of (O/a)^n whose annihilator in O^n is exactly L, with the valuation of
det M at most the length of S.

It is a consequence of the theorem on elementary divisors. -/
lemma exists_matrix_addVal_det_le_length (L : Submodule O (n → O)) (ha : a ≠ 0)
    (h_smul : ∀ v : n → O, a • v ∈ L) :
    ∃ M : Matrix n n O, ∃ S : Submodule O (n → QuotSpan a),
      -- (a) the rows of `M` lie in `L`
      (∀ i : n, M i ∈ L) ∧
      -- (b) `L` is the orthogonal of `S`
      (∀ v : n → O, v ∈ L ↔ ∀ w ∈ S, ∑ j : n, v j • w j = 0) ∧
      -- (c) the determinant bound
      addVal O (det M) ≤ length O S := by
  -- `L` is free of full rank, so it is the column span of a matrix `M`, and `N * M = a • 1` for
  -- some `N`. Take the matrix `Mᵀ`, and for `S` the image of `Nᵀ` on `n → O ⧸ a`.
  let g : (n → O) →ₗ[O] L := (lsmul O _ a).codRestrict L h_smul
  have hg : Function.Injective g := (lsmul_injective ha).codRestrict h_smul
  have b : (n → O) ≃ₗ[O] L :=
    ofFinrankEq _ _ (L.finrank_le.antisymm' (g.finrank_le_finrank_of_injective hg))
  obtain ⟨M, N, rfl, hNM⟩ : ∃ M N : Matrix n n O, L = M.toLin'.range ∧ N * M = a • 1 := by
    refine ⟨(L.subtype ∘ₗ b).toMatrix', (b.symm ∘ₗ g).toMatrix', by simp [LinearMap.range_comp],
      ext_iff_mulVec.2 fun v ↦ ?_⟩
    -- `g` is multiplication by `a`, with values in `L`.
    have hgb : g (b v : n → O) = a • b v := rfl
    simpa [← toLin'_apply, symm_apply_eq] using hgb
  have hN : N.det ≠ 0 := fun h_zero ↦ by simpa [h_zero, ha, eq_comm] using congrArg det hNM
  let Nt : End O (n → QuotSpan a) := Nᵀ • 1
  have h_pair (v : n → O) (x : n → QuotSpan a) :
      ∑ j, v j • Nt x j = ∑ i, (N *ᵥ v) i • x i := by
    simpa [Nt, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm] using
      Finset.sum_comm
  have h_orth (v : n → O) : v ∈ M.toLin'.range ↔
      ∀ w ∈ Submodule.map Nt ⊤, ∑ j : n, v j • w j = 0 := by
    constructor
    · -- For `v = M *ᵥ t` we get `N *ᵥ v = a • t`, which pairs to zero modulo `a`.
      rintro ⟨t, rfl⟩ _ ⟨x, -, rfl⟩
      simp [h_pair, hNM, smul_mulVec, smul_quot_eq_zero_of_dvd]
    · -- Conversely `a` divides `N *ᵥ v`, say `N *ᵥ v = a • t = N *ᵥ M *ᵥ t`, and `N` is injective.
      intro hv
      have h_dvd : ∀ i : n, a ∣ (N *ᵥ v) i := fun i ↦ by
        have h_sum : ∑ j, (N *ᵥ v) j • (Pi.single i 1 : n → QuotSpan a) j = 0 :=
          (h_pair v _).symm.trans (hv _ (Submodule.mem_map_of_mem mem_top))
        simpa [← Ideal.Quotient.eq_zero_iff_dvd, Algebra.smul_def, Pi.single_apply] using h_sum
      choose t ht using h_dvd
      have h_eq : N *ᵥ (M *ᵥ t) = N *ᵥ v := by simp [funext_iff, ht, hNM, smul_mulVec]
      exact ⟨t, mulVec_injective_of_det_ne_zero hN h_eq⟩
  -- Split the length of `n → O ⧸ a` into image and kernel of `Nᵀ`, then cancel the valuation
  -- of `det N`, which is finite.
  have h_add : addVal O (det Mᵀ) + addVal O N.det ≤
      length O (Submodule.map Nt ⊤) + addVal O N.det :=
    calc addVal O (det Mᵀ) + addVal O N.det = addVal O (det (N * M)) := by simp [add_comm]
      _ = length O (⊤ : Submodule O (n → QuotSpan a)) := by simp [hNM]
      _ = relLength ⊤ Nt.ker + length O ↥(⊤ ⊓ Nt.ker) := (relLength_add_length_inf ⊤ Nt.ker).symm
      _ ≤ length O (Submodule.map Nt ⊤) + addVal O N.det := by
        grw [relLength_ker, length_mono inf_le_right, length_ker_le_addVal_det, det_transpose]
  have h_rows (i : n) : Mᵀ i ∈ M.toLin'.range := ⟨Pi.single i 1, M.mulVec_single_one i⟩
  have h_val : addVal O N.det ≠ ⊤ := mt addVal_eq_top_iff.1 hN
  exact ⟨Mᵀ, Submodule.map Nt ⊤, h_rows, h_orth, (ENat.add_le_add_iff_right h_val).1 h_add⟩

end New

/-!
## Relative lengths of p-adic integer modules

Lemmas on `New.relLength L L'`, the length of `L / (L ⊓ L')` ("the length of `L` modulo `L'`"), for
`ℤ_p`-submodules `L`, `L'`, `L''` of a module `V`, where `p` is a prime natural number (not the
`p : O` used above) and `m`, `n` are natural numbers.
-/

namespace New.Selmer

/-!
## The Fitting ideal of a quotient under added relations

The zeroth Fitting ideal `New.Selmer.fittingIdeal N` of a quotient `R^ι / N`, defined by
determinants of square matrices with rows in `N`, and how it changes when `N` grows.
-/

section FittingIdeal

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Function _root_.Function

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (N : Submodule R (ι → R))

variable {N}

/-- Adding the relations `I • ⊤` to `N` changes the zeroth Fitting ideal only modulo `I`: for every
ideal `I`, the Fitting ideal of `N ⊔ I • ⊤` is contained in `fittingIdeal N ⊔ I`.

This is one inclusion of the base change property of Fitting ideals along `R → R ⧸ I`, stated
inside `R`. -/
lemma fittingIdeal.sup_smul_top_le {I : Ideal R} :
    fittingIdeal (N ⊔ I • ⊤) ≤ fittingIdeal N ⊔ I := by
  -- Write each row of `B` as `n i + m i` with `n i ∈ N` and `m i ≡ 0` modulo `I`; then
  -- `det B ≡ det n` modulo `I`.
  refine span_le.2 (Set.forall_mem_image.2 fun B hB ↦ ?_)
  choose n hn m hm h_row using fun (i : ι) ↦ mem_sup.1 (hB i)
  have h_zero (i j : ι) : Ideal.Quotient.mk I (m i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using smul_top_le_comap_smul_top I (.proj j) (hm i))
  have h_det : det B - det (of n) ∈ I := Ideal.Quotient.eq.1 (by simp [det_apply', ← h_row, h_zero])
  exact mem_sup.2 ⟨det (of n), subset_span ⟨of n, hn, rfl⟩, _, h_det, add_sub_cancel _ _⟩

/-- If `r • v ∈ N` and each row of the square matrix `s` lies in `N` or is equal to `v`, then
`r * det s` lies in the Fitting ideal of `N`. -/
lemma mul_det_mem_fittingIdeal {r : R} {v : ι → R} (h_smul : r • v ∈ N) {s : Matrix ι ι R}
    (hs : ∀ i : ι, s i ∈ N ∨ s i = v) :
    r * det s ∈ fittingIdeal N := by
  by_cases! h_all : ∀ a : ι, s a ∈ N
  · exact Ideal.mul_mem_left _ r (subset_span ⟨s, h_all, rfl⟩)
  obtain ⟨i, hi⟩ := h_all
  have hiv : s i = v := (hs i).resolve_left hi
  by_cases h_two : ∃ j : ι, j ≠ i ∧ s j = v
  · -- Two rows are equal.
    obtain ⟨j, hj, hjv⟩ := h_two
    simp [det_zero_of_row_eq hj (hjv.trans hiv.symm)]
  · -- Multiplying row `i` by `r` puts all rows in `N`.
    refine subset_span ⟨s.updateRow i (r • s i), fun j ↦ ?_, by simp [det_updateRow_smul]⟩
    obtain rfl | hji := eq_or_ne j i
    · simpa [hiv]
    · simpa [hji] using (hs j).resolve_right fun hjv ↦ h_two ⟨j, hji, hjv⟩

/-- If `r • v ∈ N`, then `r * d` lies in `fittingIdeal N` for every `d` in the Fitting ideal of
`N ⊔ R ∙ v`. In other words, adding the vector `v` to the relations costs at most the factor `r`.

This is a case of the inclusion `Fitt(M') * Fitt(M'') ≤ Fitt(M)` for an exact sequence
`M' → M → M'' → 0`: here `M' = R / (r)` maps to `M = R^ι / N` by `1 ↦ v`. -/
lemma fittingIdeal.mul_mem_of_smul_mem {r : R} {v : ι → R} (h_smul : r • v ∈ N) :
    ∀ d ∈ fittingIdeal (N ⊔ R ∙ v), r * d ∈ fittingIdeal N := by
  -- Each row of `B` is a combination of `v` and of elements of `N`. Expand `det B` in the rows.
  refine (span_le (p := comap (.mulLeft R r) (fittingIdeal N))).2
    (Set.forall_mem_image.2 fun B hB ↦ ?_)
  change r * det B ∈ fittingIdeal N
  have h_comb (i : ι) :
      ∃ c : (ι → R) →₀ R, ↑c.support ⊆ (N : Set (ι → R)) ∪ {v} ∧ ∑ w ∈ c.support, c w • w = B i :=
    mem_span_set.1 (by simpa only [← N.sup_span] using hB i)
  choose c hc h_row using h_comb
  have h_expand :
      det B = ∑ s ∈ Fintype.piFinset fun i ↦ (c i).support, (∏ i, c i (s i)) * det (of s) := by
    -- The determinant is multilinear in the rows.
    change detRowAlternating.toMultilinearMap B = _
    rw [← funext h_row, MultilinearMap.map_sum_finset]
    exact Finset.sum_congr rfl fun s _ ↦ det_mul_column (fun i ↦ c i (s i)) s
  rw [h_expand, Finset.mul_sum]
  -- In each term, every row of `s` lies in `N` or equals `v`.
  refine sum_mem fun s hs ↦ ?_
  rw [mul_left_comm]
  exact Ideal.mul_mem_left _ _
    (mul_det_mem_fittingIdeal h_smul fun i ↦ hc i (Fintype.mem_piFinset.1 hs i))

/-- Let `I` be a finite ordered set of indices. Suppose that for each `j ∈ I`, every submodule
`K ≥ N` that contains the `v i` with `i ∈ I`, `i < j` also contains `r j • v j`. Then there is
`K ≥ N` containing all `v j`, `j ∈ I`, such that `∏ j ∈ I, r j` multiplies `fittingIdeal K` into
`fittingIdeal N`.

This is the submultiplicativity of Fitting ideals along exact sequences, in the form
`fittingIdeal.mul_mem_of_smul_mem`, iterated along the filtration by the `v j`, whose steps are
cyclic modules killed by the `r j`. -/
lemma fittingIdeal.exists_ge_mul_prod_mem {J : Type*} [LinearOrder J] {I : Finset J} {v : J → ι → R}
    (r : J → R)
    (h_step : ∀ j ∈ I, ∀ K : Submodule R (ι → R), N ≤ K → ↑I ∩ Set.Iio j ⊆ v ⁻¹' K →
      r j • v j ∈ K) :
    ∃ K : Submodule R (ι → R), N ≤ K ∧ ↑I ⊆ v ⁻¹' K ∧
      ∀ d ∈ fittingIdeal K, d * ∏ j ∈ I, r j ∈ fittingIdeal N := by
  -- Induction on `I`, adding a largest index `e`: pass from `K` to `K ⊔ R ∙ v e` by
  -- `fittingIdeal.mul_mem_of_smul_mem`.
  induction I using Finset.induction_on_max with
  | empty => exact ⟨N, le_rfl, by simp, by simp⟩
  | insert e s h_max ih =>
    obtain ⟨K, hNK, hsK, hK⟩ := ih fun j hj K hNK h_below ↦ by
      refine h_step j (Finset.mem_insert_of_mem hj) K hNK fun i hi ↦ h_below ?_
      -- The new index `e` is larger than `j`, so `i ≠ e`.
      have hje : j < e := h_max j hj
      grind
    have he : r e • v e ∈ K := h_step e (Finset.mem_insert_self e s) K hNK fun i ⟨hi, hie⟩ ↦
      hsK ((Finset.mem_insert.1 hi).resolve_left (ne_of_lt hie))
    refine ⟨K ⊔ R ∙ v e, le_sup_of_le_left hNK, ?_, fun d hd ↦ ?_⟩
    · rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨mem_sup_right (mem_span_singleton_self (v e)), fun i hi ↦ mem_sup_left (hsK hi)⟩
    · rw [Finset.prod_insert fun he_mem ↦ (h_max e he_mem).false, ← mul_assoc, mul_comm d]
      exact hK (r e * d) (mul_mem_of_smul_mem he d hd)

end FittingIdeal

/-!
## Linear forms modulo p and the cost of a length in the Fitting ideal

Let `O` be a discrete valuation ring, `Φ : O^n → R^ι` an `O`-linear map and `N ≤ R^ι` a submodule
with `Φ (p • O^n) ⊆ N`, `p ≠ 0`. The quotient `O^n / Φ⁻¹ N` is studied through its linear forms with
values in `O / p`.
-/

section FittingDuality

open _root_.Submodule _root_.Module _root_.IsDiscreteValuationRing

variable {O R G n ι : Type} [CommRing O] [DVR O] [CommRing R] [Algebra O R]
  (Φ : (n → O) →ₗ[O] ι → R) (z : G → n → O) (N : Submodule R (ι → R)) (p : O)

omit [DVR O] in
variable {Φ z N p} in
/-- A function lies in `formsMod Φ z N p` if and only if it is `Ψ ∘ z` for an `O`-linear map
`Ψ : O^n → O / p` that vanishes on every `v` with `Φ v ∈ N`. -/
lemma mem_formsMod {f : G → Unit → QuotSpan p} :
    f ∈ formsMod Φ z N p ↔
      ∃ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p,
        (∀ ⦃v : n → O⦄, Φ v ∈ N → Ψ v = 0) ∧ Ψ ∘ z = f :=
  Iff.rfl

omit [DVR O] in
variable {Φ p} in
/-- Enlarging `N` imposes more conditions on the forms `Ψ`, so `formsMod Φ z N p` shrinks. -/
lemma formsMod_anti {N N' : Submodule R (ι → R)} (h_le : N ≤ N') :
    formsMod Φ z N' p ≤ formsMod Φ z N p := by
  rintro f ⟨Ψ, hΨ, rfl⟩
  exact mem_formsMod.2 ⟨Ψ, fun v hv ↦ hΨ (h_le hv), rfl⟩

variable {Φ N p}

/-- Duality. Let `p ≠ 0` with `Φ (p • O^n) ⊆ N`. If every `O`-linear map `Ψ : O^n → O / p` (with
values written in `Unit → O / p`) vanishing on `Φ⁻¹ N` vanishes at `v`, then `Φ v ∈ N`. -/
lemma mem_of_forall_form_eq_zero [Fintype n] (hp : p ≠ 0) (hN : ∀ v : n → O, Φ (p • v) ∈ N)
    {v : n → O}
    (h_kill : ∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, (∀ ⦃u : n → O⦄, Φ u ∈ N → Ψ u = 0) → Ψ v = 0) :
    Φ v ∈ N := by
  classical
  -- `Φ⁻¹ N` is the annihilator of a module `S` of vectors modulo `p`, and each `w ∈ S` gives a
  -- linear form that vanishes on `Φ⁻¹ N`.
  obtain ⟨-, S, -, (hS : ∀ u : n → O, Φ u ∈ N ↔ ∀ w ∈ S, ∑ j : n, u j • w j = 0), -⟩ :=
    exists_matrix_addVal_det_le_length ((N.restrictScalars O).comap Φ) hp hN
  refine (hS v).2 fun w hw ↦ ?_
  let Ψ : (n → O) →ₗ[O] Unit → QuotSpan p := .pi fun _ ↦ Fintype.linearCombination O w
  have hΨ : ∀ ⦃u : n → O⦄, Φ u ∈ N → Ψ u = 0 := fun u hu ↦ by
    simpa [Ψ, funext_iff, Fintype.linearCombination_apply] using (hS u).1 hu w hw
  exact congrFun (h_kill Ψ hΨ) ()

omit [DVR O] in
/-- If `Φ (p • O^n) ⊆ N`, `p` is associated to `ϖ ^ m` and `Φ v ∉ N`, then for some `k` the vector
`Φ (ϖ ^ k • v)` is outside `N` and `Φ (ϖ ^ (k + 1) • v)` is inside. -/
lemma exists_pow_smul_notMem_and_succ_mem {ϖ : O} {m : ℕ} {v : n → O}
    (hp_pow : Associated p (ϖ ^ m)) (hN : ∀ v : n → O, Φ (p • v) ∈ N) (hvN : Φ v ∉ N) :
    ∃ k : ℕ, Φ (ϖ ^ k • v) ∉ N ∧ Φ (ϖ ^ (k + 1) • v) ∈ N := by
  obtain ⟨u, hu⟩ := hp_pow
  have h_pow : Φ (ϖ ^ m • v) ∈ N := by simpa [← hu, mul_smul] using hN ((u : O) • v)
  exact Nat.exists_not_and_succ_of_not_zero_of_exists (by simpa using hvN) ⟨m, h_pow⟩

/-- Let `O` be a discrete valuation ring, `R` an `O`-algebra, `Φ : O^n → R^ι` an `O`-linear map
with `n` finite, and `z` a family of vectors of `O^n` indexed by `G`. For `p : O` and a submodule
`N` of `R^ι`, `formsMod Φ z N p` is the module of the functions `Ψ ∘ z` on `G`, where `Ψ` runs over
the `O`-linear forms `O^n → O / p` that vanish on `Φ⁻¹ N`; values in `O / p` are written as vectors
of length one, in `Unit → QuotSpan p`.

Assume `p ≠ 0` and `Φ (p • O^n) ⊆ N ≤ N'`. Let `V` be an `O`-module of functions `G → O / p` and
`v` a vector killed by every form `Ψ` with `Ψ ∘ z ∈ V`. If `Φ (a • v)` lies in `N'` but not in `N`
for some `a : O`, then the image of `formsMod Φ z N' p` in the quotient by `V` is strictly smaller
than the image of `formsMod Φ z N p`. -/
lemma map_mkQ_formsMod_lt {O R G n ι : Type} [CommRing O] [DVR O] [CommRing R] [Algebra O R]
    {Φ : (n → O) →ₗ[O] ι → R} (z : G → n → O) {N : Submodule R (ι → R)} {p : O} [Fintype n]
    (hp : p ≠ 0) (hN : ∀ u : n → O, Φ (p • u) ∈ N)
    {N' : Submodule R (ι → R)} (h_le : N ≤ N') {V : Submodule O (G → Unit → QuotSpan p)}
    {v : n → O} (h_kill : ∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, Ψ ∘ z ∈ V → Ψ v = 0) {a : O}
    (h_notMem : Φ (a • v) ∉ N) (h_mem : Φ (a • v) ∈ N') :
    (formsMod Φ z N' p).map V.mkQ < (formsMod Φ z N p).map V.mkQ := by
  -- If the images agree, each `Ψ` killing `Φ⁻¹ N` agrees modulo `V` with some `Ψ'` killing
  -- `Φ⁻¹ N'`. Then `Ψ' v = Ψ v`, so `Ψ` kills `a • v`, and duality gives `Φ (a • v) ∈ N`.
  refine lt_of_le_not_ge (map_mono (formsMod_anti z h_le)) fun h_ge ↦ h_notMem ?_
  refine mem_of_forall_form_eq_zero hp hN fun Ψ hΨ ↦ ?_
  have h_form : Ψ ∘ z ∈ formsMod Φ z N p := mem_formsMod.2 ⟨Ψ, hΨ, rfl⟩
  obtain ⟨_, ⟨Ψ', hΨ', rfl⟩, h_mod⟩ : ∃ f ∈ formsMod Φ z N' p, V.mkQ f = V.mkQ (Ψ ∘ z) :=
    mem_map.1 (h_ge (mem_map_of_mem h_form))
  have h_sub : Ψ' ∘ z - Ψ ∘ z ∈ V := (Submodule.Quotient.eq V).1 h_mod
  have h_eq : Ψ' v = Ψ v := sub_eq_zero.1 (h_kill (Ψ' - Ψ) h_sub)
  calc Ψ (a • v) = Ψ' (a • v) := by rw [map_smul, map_smul, h_eq]
    _ = 0 := hΨ' h_mem

/-- Let `p ≠ 0`, `Φ (p • O^n) ⊆ N`, and let `V` be an `O`-module of functions on `G` with values in
`O / p`. There are `c : O` and `K ≥ N` such that (a) the valuation of `c` is at most the length
modulo `V` of `formsMod Φ z N p`, the functions `g ↦ Ψ (z g)` for the linear `Ψ : O^n → O / p`
that vanish on `Φ⁻¹ N`; (b) `K` contains `Φ v` whenever every linear `Ψ` with `Ψ ∘ z ∈ V` kills
`v`; (c) `c` multiplies `fittingIdeal K`, the zeroth Fitting ideal of `R^ι / K`, into
`fittingIdeal N`.

This is a relative, dual form of the bound of a Fitting ideal by length over a discrete valuation
ring, for Noetherian `R`. -/
lemma fittingIdeal.exists_addVal_le_relLength [Fintype n] (hp : p ≠ 0)
    (hN : ∀ v : n → O, Φ (p • v) ∈ N) [IsNoetherianRing R] [Fintype ι] [DecidableEq ι]
    (V : Submodule O (G → Unit → QuotSpan p)) :
    ∃ (c : O) (K : Submodule R (ι → R)), N ≤ K ∧
      -- (a)
      addVal O c ≤ relLength (formsMod Φ z N p) V ∧
      -- (b)
      (∀ ⦃v : n → O⦄, (∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, Ψ ∘ z ∈ V → Ψ v = 0) → Φ v ∈ K) ∧
      -- (c)
      ∀ d ∈ fittingIdeal K, c • d ∈ fittingIdeal N := by
  -- Noetherian induction on `N`. If `K = N` fails (b), enlarge `N` by one vector `x` with
  -- `ϖ • x ∈ N`, `ϖ` a uniformiser: `ϖ` takes the new Fitting ideal into the old one, and the
  -- length of `formsMod` modulo `V` drops.
  induction N using IsNoetherian.induction with | _ N ih => ?_
  by_cases! h_base : ∀ v : n → O,
    (∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, Ψ ∘ z ∈ V → Ψ v = 0) → Φ v ∈ N
  · exact ⟨1, N, le_rfl, by simp, h_base, by simp⟩
  obtain ⟨v, hv, hvN⟩ := h_base
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  -- `p` is a power of `ϖ` up to a unit and `Φ (p • O^n) ⊆ N`, so some `Φ (ϖ ^ k • v)` is outside
  -- `N` with `Φ (ϖ ^ (k + 1) • v)` in `N`.
  obtain ⟨m, hm⟩ := associated_pow_irreducible hp hϖ
  obtain ⟨k, hk, hk_succ⟩ := exists_pow_smul_notMem_and_succ_mem hm hN hvN
  let N' : Submodule R (ι → R) := N ⊔ R ∙ Φ (ϖ ^ k • v)
  obtain ⟨c, K, hK, h_len, h_mem, h_fitting⟩ :=
    ih N' (lt_sup_iff_notMem.2 hk) fun w ↦ mem_sup_left (hN w)
  refine ⟨c * ϖ, K, le_sup_left.trans hK, ?_, h_mem, fun d hd ↦ ?_⟩
  · -- The image of `formsMod` modulo `V` is strictly smaller for `N'` than for `N`, so the length
    -- for `N` exceeds that for `N'` by at least 1, the valuation of `ϖ`.
    have h_drop : map V.mkQ (formsMod Φ z N' p) < map V.mkQ (formsMod Φ z N p) :=
      map_mkQ_formsMod_lt z hp hN le_sup_left hv hk (mem_sup_right (mem_span_singleton_self _))
    grw [addVal_mul, addVal_uniformizer hϖ, h_len]
    simpa only [relLength_eq_length_map_mkQ, length_submodule] using Order.height_add_one_le h_drop
  · have h_smul : (ϖ • 1 : R) • Φ (ϖ ^ k • v) ∈ N := by simpa [pow_succ', mul_smul] using hk_succ
    simpa [mul_smul] using mul_mem_of_smul_mem h_smul _ (h_fitting d hd)

end FittingDuality

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.Basic
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

/-!
## Spacing and signs of the b-places in a Galois orbit

For `e : E → ℚ̄_ℓ`, each `g` gives a complex embedding `New.Selmer.complexEmbeddingOf e g`, and so
an infinite place. The infinite places of `E` form a group identified with `(ℤ/q₁)ˣ` through the
action on the root of unity `New.Parameters.ζ`.

The results use two properties of the set `D.bPlaces` of b-places: its members have class `-1`
modulo `q₀` (`New.Data.placeClass_of_mem_bPlaces`) and it is sparse (`New.Data.sparse`).
-/

/-! ## Cocycles obeying the relations among the u(g) − 1, and summands of a lift -/

section CocyclesAndSummands

open _root_.GRHReadable.Matrix _root_.Matrix _root_.LinearMap _root_.Module _root_.Matrix.Module _root_.Submodule _root_.Finsupp _root_.GRHReadable.Ideal _root_.Ideal

open scoped _root_.Pointwise

section Cocycles

variable {O X G σ d : Type*} [CommRing O] [Group G] [Fintype σ] [DecidableEq σ] [Fintype d]
  [DecidableEq d] (u : X → G →* Matrix σ σ O) (ρ : G →* Matrix d d O)

variable {u ρ} in
lemma mem_ribetCocycles {a : O} {c : G → d → QuotSpan a} :
    c ∈ ribetCocycles u ρ a ↔
      (∀ g h : G, c (g * h) = c g + ρ g • c h) ∧
      ∀ θ : G →₀ O,
        linearCombination O (fun (g : G) (x : X) ↦ u x g - 1) θ = 0 → linearCombination O c θ = 0 :=
  and_congr_left' mem_obeying_cocycleRelations

end Cocycles

end CocyclesAndSummands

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

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.FittingBlock
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Selmer.fittingIdeal end GRHReadable.New.Selmer.fittingIdeal
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Modules of functions, Fitting ideals and trace ideals for Ribet's method

This file bounds Fitting ideals of modules `R^s / N` over `R = O[X j]`, `O` a discrete valuation
ring, through modules of functions, and states the conditions on traces and on common Ribet
elements. Each index `j : J` carries two pairs `τ j`, `τ' j` and `φ j`, `φ' j` of elements of `G`.
In the application `τ' j` is the inverse of the conjugate of `τ j`, so that `c (τ j) - c (τ' j)`
is the value at `τ j` of the sum of a cocycle `c` and its conjugate, an even class; likewise for
`φ`. The file also gives the linear algebra for several characters and for the main summand.

## Main definitions and results

* `New.Selmer.HasTriangleCost`, `New.Selmer.exists_mul_prod_X_mem_fittingIdeal`: if the module of
  functions `New.Selmer.formsMod` attached to `N ⊆ R^s`, `R = O[X j]`, satisfies a triangular
  condition along a finite set `I` of indices and a bound on lengths, then the Fitting ideal of
  `R^s / N` contains `∏ j ∈ I, X j` times a polynomial whose constant coefficient has bounded
  valuation.
* `New.Selmer.IsTraceIdeal`: an algebra `S` of families of polynomials in variables `X j` holds the
  characteristic polynomials, and an `S`-submodule `𝒥` holds the traces of given relations.

Notions from other files:
* `New.Selmer.fittingIdeal N`: the ideal of `R` generated by the determinants of square matrices
  with all rows in `N ⊆ R^ι`, the zeroth Fitting ideal of `R^ι / N`.
* `New.Selmer.formsMod Φ z N p`: the functions `g ↦ Ψ (z g)` on `G`, where `Ψ : O^n → O / p` runs
  over the `O`-linear maps that vanish on `Φ⁻¹ N`.
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
-/

namespace New.Selmer

open _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.IsDiscreteValuationRing _root_.GRHReadable.New.Selmer.fittingIdeal _root_.MvPolynomial

variable {O G J n : Type} [CommRing O] [DVR O] [LinearOrder J] [Fintype n]
  {s : Finset G} {Φ : (n → O) →ₗ[O] s → MvPolynomial J O}

omit [LinearOrder J] in
/-- Let `R` be the polynomial ring over `O` in the variables `X j` and `Φ : O^n → R^s`. Suppose
`p ≠ 0`, `Φ (p • O^n) ⊆ T`, and that modulo `T` the basis vector of `R^s` at each `g ∈ s` is
`Φ (z g)`. Let `T₀` be `T` plus all vectors of polynomials without constant term. Then the Fitting
ideal of `R^s / T` contains an element whose constant coefficient has valuation at most
`#s * addVal O C` plus the length, modulo `C`-torsion, of the module `formsMod Φ z T₀ p` of the
functions `Ψ ∘ z` for linear `Ψ : O^n → O / p` vanishing on `Φ⁻¹ T₀`. -/
lemma exists_mem_fittingIdeal_addVal_constantCoeff_le [DecidableEq G] [Finite J] {z : G → n → O}
    {T : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} {p : O} (C : O) (hp : p ≠ 0)
    (hT_smul_p : ∀ v : n → O, Φ (p • v) ∈ T)
    (h_basis : ∀ g : s, Φ (z g) - Pi.single g (1 : MvPolynomial J O) ∈ T) :
    ∃ d ∈ fittingIdeal T, addVal O (constantCoeff d) ≤
      relLength (formsMod Φ z (T ⊔ RingHom.ker (constantCoeff : MvPolynomial J O →+* O) • ⊤) p)
        (torsionBy O (G → Unit → QuotSpan p) C) + #s * addVal O C := by
  -- `K` adds to `T₀` the relations that make the forms `C`-torsion, at the cost `f`; it holds the
  -- rows of `C • 1`. So `f * C ^ #s` lies in `fittingIdeal T` up to a polynomial `r` without
  -- constant term.
  set T₀ : Submodule (MvPolynomial J O) (s → MvPolynomial J O) :=
    T ⊔ RingHom.ker (constantCoeff : MvPolynomial J O →+* O) • ⊤
  have hTT₀ : T ≤ T₀ := le_sup_left
  obtain ⟨f, K, hT₀K, hf, hC, hFittK⟩ : ∃ f : O, ∃ K ≥ T₀,
      addVal O f ≤ relLength (formsMod Φ z T₀ p) (torsionBy O (G → Unit → QuotSpan p) C) ∧
      (∀ ⦃w : n → O⦄, (∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p,
        Ψ ∘ z ∈ torsionBy O (G → Unit → QuotSpan p) C → Ψ w = 0) → Φ w ∈ K) ∧
      ∀ d ∈ fittingIdeal K, f • d ∈ fittingIdeal T₀ :=
    fittingIdeal.exists_addVal_le_relLength z hp (fun w ↦ hTT₀ (hT_smul_p w)) _
  have h_rows (g : s) : (C • (1 : Matrix s s (MvPolynomial J O))) g ∈ K := by
    have hCg : Φ (C • z g) ∈ K := hC fun Ψ hΨ ↦ by simpa using congrFun hΨ g
    have h_row : (C • (1 : Matrix s s (MvPolynomial J O))) g =
        Φ (C • z g) - C • (Φ (z g) - Pi.single g 1) := by
      ext1 g'
      simp [smul_sub, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h_row]
    exact sub_mem hCg (smul_of_tower_mem K C (hT₀K (hTT₀ (h_basis g))))
  have h_det : Matrix.det (C • (1 : Matrix s s (MvPolynomial J O))) ∈ fittingIdeal K :=
    subset_span ⟨C • 1, h_rows, rfl⟩
  obtain ⟨d, hd, r, hr, hdr⟩ :
      ∃ d ∈ fittingIdeal T, ∃ r : MvPolynomial J O, constantCoeff r = 0 ∧
        d + r = f • Matrix.det (C • (1 : Matrix s s (MvPolynomial J O))) :=
    mem_sup.1 (fittingIdeal.sup_smul_top_le (hFittK _ h_det))
  have hd_coeff : constantCoeff d = f * C ^ #s := by simp [eq_sub_of_add_eq hdr, hr]
  refine ⟨d, hd, ?_⟩
  grw [hd_coeff, addVal_mul, addVal_pow, hf, nsmul_eq_mul]

/-- Let `Φ : O^n → R^s` with `R = O[X j]`, `p ≠ 0`, `Φ (p • O^n) ⊆ T`, and put `y g = Φ (z g)`.
Suppose that `y (τ i) - y (τ' i) = X i • (y (φ i) - y (φ' i))` modulo `T` for all `i`, and that
`X i • (y (φ i) - y (φ' i))` lies in `T` for `i < j`. Suppose that every linear `Ψ : O^n → O / p`
that vanishes on `Φ⁻¹ T` and has `Ψ (z (τ i)) = Ψ (z (τ' i))` for `i < j` has
`C • Ψ (z (τ j)) = C • Ψ (z (τ' j))`. Then `C X j • (y (φ j) - y (φ' j))` lies in `T`. -/
lemma smul_X_smul_mem_of_forall_form {z : G → n → O}
    {T : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} {p C : O} {τ τ' φ φ' : J → G} {j : J}
    (hp : p ≠ 0) (hT_smul_p : ∀ v : n → O, Φ (p • v) ∈ T)
    (h_tie : ∀ i : J, Φ (z (τ i) - z (τ' i)) - X (R := O) i • Φ (z (φ i) - z (φ' i)) ∈ T)
    (h_lt : ∀ i < j, X (R := O) i • Φ (z (φ i) - z (φ' i)) ∈ T)
    (h_form : ∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, (∀ ⦃v : n → O⦄, Φ v ∈ T → Ψ v = 0) →
      (∀ i < j, Ψ (z (τ i)) = Ψ (z (τ' i))) → C • Ψ (z (τ j)) = C • Ψ (z (τ' j))) :
    (C • X (R := O) j) • Φ (z (φ j) - z (φ' j)) ∈ T := by
  have h_rel : Φ (C • (z (τ j) - z (τ' j))) ∈ T := by
    -- By duality it is enough that every form `Ψ` kills the vector.
    refine mem_of_forall_form_eq_zero hp hT_smul_p fun Ψ hΨ ↦ ?_
    have hΨ_τ (i : J) (hij : i < j) : Ψ (z (τ i)) = Ψ (z (τ' i)) := by
      rw [← sub_eq_zero, ← map_sub]
      exact hΨ ((sub_mem_iff_left T (h_lt i hij)).1 (h_tie i))
    rw [map_smul, map_sub, smul_sub, h_form Ψ hΨ hΨ_τ, sub_self]
  simpa [smul_sub] using sub_mem h_rel (smul_of_tower_mem T C (h_tie j))

/-- Let `O` be a discrete valuation ring, `R` the polynomial ring over `O` in the variables `X j`,
let `Φ : O^n → R^s` and put `y g = Φ (z g)`. Suppose `p ≠ 0` and `Φ (p • O^n) ⊆ N`. Suppose that
modulo `N`, the basis vector of `R^s` at each `g ∈ s` is `y g`, and `y (τ j) = X j • y (φ j)` and
`y (τ' j) = X j • y (φ' j)` for every `j`. Suppose that every `i` below a member of `I` lies in `I`
or has `X i • R^s ⊆ N`. Let `Z = formsMod Φ z N p` be the module of the functions `Ψ ∘ z` on `G`,
for linear `Ψ : O^n → O / p` vanishing on `Φ⁻¹ N`, and suppose `HasTriangleCost` for `Z`: there is a
set `A ⊆ G` with two properties, where `Z₀` is the part of `Z` that vanishes on `A`. (a) For `j ∈ I`
and `c ∈ Z₀`, if `c (τ i) = c (τ' i)` for all `i < j` and `c (φ i) = c (φ' i)` for those `i < j` in
`I`, then `C • c (τ j) = C • c (τ' j)`. (b) The length of `Z / Z₀` plus the length of `Z₁` modulo
its `C`-torsion is at most `b`, for every submodule `Z₁ ≤ Z₀` whose members `c` vanish at all `τ j`,
`τ' j` and have `c (φ j) = c (φ' j)` for `j ∈ I`. Then the Fitting ideal of `R^s / N` contains
`F * ∏ j ∈ I, X j` for some polynomial `F` whose constant coefficient has valuation at most
`b + (#I + #s) * addVal O C`. -/
lemma exists_mul_prod_X_mem_fittingIdeal [DecidableEq G] [Finite J] {z : G → n → O}
    {N : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} {p : O} {τ τ' φ φ' : J → G}
    {C : O} {I : Finset J} {b : ℕ∞} (hp : p ≠ 0)
    (h_cost : HasTriangleCost (formsMod Φ z N p) τ τ' φ φ' I C b)
    (hN_smul_p : ∀ v : n → O, Φ (p • v) ∈ N)
    (h_basis : ∀ g : s, Φ (z g) - Pi.single g (1 : MvPolynomial J O) ∈ N)
    (hτ : ∀ j : J, Φ (z (τ j)) - X (R := O) j • Φ (z (φ j)) ∈ N)
    (hτ' : ∀ j : J, Φ (z (τ' j)) - X (R := O) j • Φ (z (φ' j)) ∈ N)
    (hI : ∀ j ∈ I, ∀ i < j, i ∈ I ∨ ∀ v : s → MvPolynomial J O, X (R := O) i • v ∈ N) :
    ∃ F : MvPolynomial J O,
      addVal O (constantCoeff F) ≤ b + (#I + #s) * addVal O C ∧
      F * ∏ j ∈ I, X j ∈ fittingIdeal N := by
  -- Enlarge `N` in three stages and follow the Fitting ideal back. The first, to `K`, costs a
  -- length (`fittingIdeal.exists_addVal_le_relLength`). The second, to `T`, is a triangle
  -- (`fittingIdeal.exists_ge_mul_prod_mem`). In the third, what remains is read at `X j = 0`
  -- (`exists_mem_fittingIdeal_addVal_constantCoeff_le`).
  obtain ⟨A, h_tri, h_len⟩ := h_cost
  -- First stage: `K` adds the relations that make the forms vanish on `A`, at the cost `e`.
  obtain ⟨e, K, hNK, he, hA, hFittK⟩ : ∃ e : O, ∃ K ≥ N,
      addVal O e ≤ relLength (formsMod Φ z N p) (.pi A ⊥) ∧
      (∀ ⦃w : n → O⦄, (∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, Ψ ∘ z ∈ Submodule.pi A ⊥ → Ψ w = 0) →
        Φ w ∈ K) ∧
      ∀ d ∈ fittingIdeal K, e • d ∈ fittingIdeal N :=
    fittingIdeal.exists_addVal_le_relLength z hp hN_smul_p (.pi A ⊥)
  have sol_le {K' : Submodule (MvPolynomial J O) (s → MvPolynomial J O)} (hK' : K ≤ K') :
      formsMod Φ z K' p ≤ formsMod Φ z N p ⊓ .pi A ⊥ := by
    refine le_inf (formsMod_anti z (hNK.trans hK')) fun f hf g hg ↦ ?_
    obtain ⟨Ψ, hΨ, rfl⟩ := mem_formsMod.1 hf
    exact hΨ (hK' (hA fun _ h ↦ h g hg))
  -- Second stage: `T` adds the vectors `v j`, for `j ∈ I` in increasing order.
  let v : J → s → MvPolynomial J O := fun j ↦ Φ (z (φ j) - z (φ' j))
  have h_diff (i : J) : Φ (z (τ i) - z (τ' i)) - X (R := O) i • v i ∈ K := by
    simpa [v, smul_sub, sub_sub_sub_comm] using hNK (sub_mem (hτ i) (hτ' i))
  have h_step (j : J) (hj : j ∈ I) (T : Submodule (MvPolynomial J O) (s → MvPolynomial J O))
      (hKT : K ≤ T) (hvT : ↑I ∩ Set.Iio j ⊆ v ⁻¹' T) : (C • X (R := O) j) • v j ∈ T := by
    have h_lt (i : J) (hij : i < j) : X (R := O) i • v i ∈ T := by
      rcases hI j hj i hij with hi | hX
      · exact T.smul_mem (X i) (hvT ⟨hi, hij⟩)
      · exact hKT (hNK (hX (v i)))
    refine smul_X_smul_mem_of_forall_form hp (fun w ↦ hKT (hNK (hN_smul_p w)))
      (fun i ↦ hKT (h_diff i))
      h_lt fun Ψ hΨ hΨ_τ ↦ ?_
    exact h_tri j hj (Ψ ∘ z) (sol_le hKT (mem_formsMod.2 ⟨Ψ, hΨ, rfl⟩)) fun i hij ↦
      ⟨hΨ_τ i hij, fun hi ↦ Ψ.sub_mem_ker_iff.1 (hΨ (hvT ⟨hi, hij⟩))⟩
  obtain ⟨T, hKT, hvT, hFittT⟩ :
      ∃ T ≥ K, ↑I ⊆ v ⁻¹' T ∧ ∀ d ∈ fittingIdeal T, d * ∏ j ∈ I, C • X j ∈ fittingIdeal K :=
    fittingIdeal.exists_ge_mul_prod_mem (fun j ↦ C • X j) h_step
  -- Third stage: `T₀` adds the vectors of polynomials without constant term.
  let T₀ : Submodule (MvPolynomial J O) (s → MvPolynomial J O) :=
    T ⊔ RingHom.ker (constantCoeff : MvPolynomial J O →+* O) • ⊤
  obtain ⟨d, hd, hd_val⟩ : ∃ d ∈ fittingIdeal T, addVal O (constantCoeff d) ≤
      relLength (formsMod Φ z T₀ p) (torsionBy O (G → Unit → QuotSpan p) C) + #s * addVal O C :=
    exists_mem_fittingIdeal_addVal_constantCoeff_le C hp (fun w ↦ hKT (hNK (hN_smul_p w)))
      fun g ↦ hKT (hNK (h_basis g))
  have h_lengths : relLength (formsMod Φ z N p) (.pi A ⊥) +
      relLength (formsMod Φ z T₀ p) (torsionBy O (G → Unit → QuotSpan p) C) ≤ b := by
    refine h_len _ (sol_le (le_sup_of_le_left hKT)) fun c hc ↦ ?_
    obtain ⟨Ψ, hΨ, rfl⟩ := mem_formsMod.1 hc
    -- A vector that is `X j • y'` modulo `N` lies in `T₀`.
    have h_mem {j : J} {y y' : s → MvPolynomial J O} (hy : y - X (R := O) j • y' ∈ N) :
        y ∈ T₀ := by
      rw [← sub_add_cancel y (X (R := O) j • y')]
      exact add_mem_sup (hKT (hNK hy)) (smul_mem_smul (by simp) mem_top)
    exact ⟨fun j ↦ ⟨hΨ (h_mem (hτ j)), hΨ (h_mem (hτ' j))⟩,
      fun j hj ↦ Ψ.sub_mem_ker_iff.1 (hΨ (mem_sup_left (hvT hj)))⟩
  refine ⟨(e * C ^ #I) • d, ?_, ?_⟩
  · calc addVal O (constantCoeff ((e * C ^ #I) • d))
      _ = addVal O e + addVal O (constantCoeff d) + #I * addVal O C := by
        simp [add_right_comm]
      _ ≤ b + (#I + #s) * addVal O C := by
        grw [he, hd_val, ← add_assoc, h_lengths, add_assoc, add_mul, add_comm (#s * addVal O C)]
  · -- From `fittingIdeal T` back to `fittingIdeal K` costs `∏ j ∈ I, C • X j`, and back to
    -- `fittingIdeal N` costs `e`.
    simpa [prod_smul, mul_smul] using hFittK _ (hFittT d hd)

end New.Selmer

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice
open _root_.Finsupp (linearCombination)
open _root_.MvPolynomial hiding X C aeval eval funext comap ext

-- The coefficientwise map makes `MvPolynomial J L` an algebra over `MvPolynomial J O`.
attribute [local instance] algebraMvPolynomial

section SmallLemmas

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- Let `N` be a module of vectors over `A`, let `η e` be finitely many characters of `A`, and let
`c j` be finitely many coordinates. If for each `e` and each `i` some `w ∈ N` has coordinates
`w (c j)` that `η e` sends to the unit vector `i`, then for each `i` one `w ∈ N` does so for all `e`
at once. -/
lemma exists_common_unit_row {Λ A E ι κ : Type} [CommRing Λ] [Ring A] [Algebra Λ A] [Fintype E]
    [Fintype κ] [DecidableEq κ] (η : E → A →ₐ[Λ] Λ) (N : Submodule A (ι → A)) (c : κ → ι)
    (h_unit : ∀ (e : E) (i : κ), ∃ w ∈ N, ∀ j : κ, η e (w (c j)) = if j = i then 1 else 0) (i : κ) :
    ∃ w ∈ N, ∀ (e : E) (j : κ), η e (w (c j)) = if j = i then 1 else 0 := by
  classical
  choose m hm hm_eq using h_unit
  suffices ∃ w ∈ N, ∀ e ∈ univ, ∀ j : κ, η e (w (c j)) = if j = i then 1 else 0 by simpa
  -- Correct `w` on one more character `e` without changing it on the earlier ones.
  induction (univ : Finset E) using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert e s _ ih =>
    obtain ⟨w, hw, hw_eq⟩ := ih
    let w' : ι → A := w + ∑ j : κ, ((if j = i then 1 else 0) - w (c j)) • m e j
    have hw' : w' ∈ N := add_mem hw (sum_mem fun j _ ↦ N.smul_mem _ (hm e j))
    have h_new (j : κ) : η e (w' (c j)) = if j = i then 1 else 0 := by simp [w', hm_eq]
    have h_old (e' : E) (he' : e' ∈ s) (j : κ) : η e' (w' (c j)) = if j = i then 1 else 0 := by
      simp [w', hw_eq e' he']
    exact ⟨w', hw', (forall_mem_insert ..).2 ⟨h_new, h_old⟩⟩

/-- Let `R` be a `Λ`-algebra with characters `χ e : R →ₐ[Λ] Λ`, and let `π e` have `χ e (π e) = μ e`
and `χ e' (π e) = 0` for `e' ≠ e`. Let `N` be a module of relations among generators indexed by
`ι₀ ⊕ ι`. Suppose that the generators in `ι` suffice modulo the kernel of each `χ e`: for each `e`
and `i : ι₀` some `w ∈ N` is, under `χ e`, the unit vector `i` on `ι₀`. Let each row of `B e` be
`χ e` of the `ι`-part of some `w ∈ N` whose `ι₀`-part `χ e` kills. Then there is a square matrix `M`
with rows in `N` such that `det (χ e M) = μ e ^ #ι det (B e)` for all `e`. -/
lemma exists_rows_det_eq_pow_mul_det {Λ R E ι₀ ι : Type} [CommRing Λ] [Ring R] [Algebra Λ R]
    [Fintype E] [DecidableEq E] [Fintype ι₀] [DecidableEq ι₀] [Fintype ι] [DecidableEq ι]
    (χ : E → R →ₐ[Λ] Λ) {π : E → R} {μ : E → Λ}
    (hπ : ∀ e e' : E, χ e' (π e) = if e' = e then μ e else 0) (N : Submodule R (ι₀ ⊕ ι → R))
    (h_gen : ∀ (e : E) (i : ι₀), ∃ w ∈ N, ∀ j : ι₀, χ e (w (.inl j)) = if j = i then 1 else 0)
    (B : E → Matrix ι ι Λ)
    (hB : ∀ (e : E) (l : ι), ∃ w ∈ N,
      (∀ j : ι₀, χ e (w (.inl j)) = 0) ∧ ∀ i : ι, χ e (w (.inr i)) = B e l i) :
    ∃ M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R,
      (∀ k : ι₀ ⊕ ι, M k ∈ N) ∧
      ∀ e : E, (M.map (χ e)).det = μ e ^ Fintype.card ι * (B e).det := by
  classical
  -- The rows of `ι₀`: one relation that is the unit vector on every character at once
  -- (`exists_common_unit_row`). The rows of `ι`: `∑ e π e w e l` with `w e l` from `hB`, which is
  -- `μ e` times row `l` of `B e` on `χ e`, and zero on `ι₀`.
  choose w hw hw_zero hw_eq using hB
  have unit_row (i : ι₀) :
      ∃ v ∈ N, ∀ (e : E) (j : ι₀), χ e (v (.inl j)) = if j = i then 1 else 0 :=
    exists_common_unit_row χ N Sum.inl h_gen i
  choose v hv hv_eq using unit_row
  let M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R := Sum.elim v fun l ↦ ∑ e', π e' • w e' l
  have h_first (e : E) (i j : ι₀) : χ e (M (.inl i) (.inl j)) = if j = i then 1 else 0 :=
    hv_eq i e j
  have h_last (e : E) (l : ι) (k : ι₀ ⊕ ι) :
      χ e (M (.inr l) k) = μ e * χ e (w e l k) := by
    simp [M, Finset.sum_apply, hπ]
  refine ⟨M, fun k ↦ ?_, fun e ↦ ?_⟩
  · rcases k with i | l
    · exact hv i
    · exact sum_mem fun e' _ ↦ N.smul_mem _ (hw e' l)
  -- On `χ e` the matrix is block triangular, with `1` and `μ e • B e` on the diagonal.
  have h_blocks : M.map (χ e) = fromBlocks 1 ((M.map (χ e)).toBlocks₁₂) 0 (μ e • B e) := by
    ext (i | l) (j | j)
    · simp [h_first, one_apply, eq_comm (a := i)]
    · rfl
    · simp [h_last, hw_zero]
    · simp [h_last, hw_eq]
  rw [h_blocks, det_fromBlocks_zero₂₁, det_one, one_mul, det_smul]

/-- An element of the Fitting ideal of the image `f N` is a linear combination of determinants of
matrices `B i` whose rows are the images of elements `B' i j` of `N`. -/
lemma exists_sum_mul_det_of_mem_fittingIdeal_map {R ι M : Type} [CommRing R] [Fintype ι]
    [DecidableEq ι] [AddCommGroup M] [Module R M] {N : Submodule R M} {f : M →ₗ[R] ι → R} {d : R}
    (hd : d ∈ fittingIdeal (N.map f)) :
    ∃ (l : ℕ) (w : Fin l → R) (B : Fin l → Matrix ι ι R) (B' : Fin l → ι → M),
      (∀ (i : Fin l) (j : ι), B' i j ∈ N) ∧
      (∀ (i : Fin l) (j : ι), f (B' i j) = B i j) ∧
      ∑ i : Fin l, w i * (B i).det = d := by
  rw [fittingIdeal] at hd
  obtain ⟨l, w, D, hw⟩ :
      ∃ (l : ℕ) (w : Fin l → R) (D : Fin l → det '' {B : Matrix ι ι R | ∀ j : ι, B j ∈ N.map f}),
        ∑ i : Fin l, w i • (D i : R) = d :=
    mem_span_set'.1 hd
  have h_det (i : Fin l) :
      ∃ B : Matrix ι ι R, (∀ j : ι, ∃ b ∈ N, f b = B j) ∧ B.det = D i := (D i).prop
  choose B hB hB_det using h_det
  choose B' hB' hB'_eq using hB
  exact ⟨l, w, B, B', hB', hB'_eq, by simp [hB_det, ← hw]⟩

/-- A polynomial lies in `nonDivisorIdeal O J` if and only if none of its monomials divides
`∏ X j`. -/
lemma mem_nonDivisorIdeal [Fintype J] {f : MvPolynomial J O} :
    f ∈ nonDivisorIdeal O J ↔ ∀ d ∈ f.support, ¬d ≤ ∑ j : J, Finsupp.single j 1 :=
  Iff.rfl

/-- Let `X j` (`j : J`) be finitely many variables over the commutative ring `O`, each with a type
`ty j`. If `ty i < e`, the product of `X i` with `∏ j with ty j < e, X j` is divisible by `X i ^ 2`,
so it lies in `nonDivisorIdeal O J`, the ideal spanned by the monomials that do not divide
`∏ X j`. -/
lemma X_mem_colon_nonDivisorIdeal [Fintype J] {t : ℕ} {ty : J → Fin t} {i : J} {e : Fin t}
    (h_lt : ty i < e) :
    MvPolynomial.X i ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j} := by
  classical
  let d : J →₀ ℕ := Finsupp.single i 1 + ∑ j : J with ty j < e, Finsupp.single j 1
  have h_monomial : MvPolynomial.X i * ∏ j : J with ty j < e, MvPolynomial.X j =
      monomial d (1 : O) := by
    simp [d, MvPolynomial.X, ← monomial_sum_one]
  have h_not_le : ¬d ≤ ∑ j : J, Finsupp.single j 1 := fun h_le ↦ by
    simpa [d, h_lt, Finsupp.single_apply] using h_le i
  rw [mem_colon_singleton, smul_eq_mul, h_monomial, mem_nonDivisorIdeal]
  intro d' hd'
  rwa [mem_singleton.1 (support_monomial_subset hd')]

/-- The character step. Let `u x` (`x : Y`) be matrix representations of `G` over `O`. Let `Φ` send
vectors over `O` to rows, and let `N` hold the images under `Φ` of the cocycle rule of the vectors
`z g` for the character `ξ`, of the `z (δ w)`, of the linear relations among the families
`(u x g - 1)_x`, and of the multiples `(ξ g - 1) (c₁ z γ + z a)`. Then every `c` in
`formsMod Φ z N p`, that is, `c = Ψ ∘ z` for a linear form `Ψ` modulo `p` that vanishes on `Φ⁻¹ N`,
is a cocycle for `ξ` that obeys the linear relations and vanishes at the `δ w`; and if `c γ = 0`,
then every `ξ g - 1` kills `c a`. -/
lemma isCharacterCocycle_of_mem_formsMod [DVR O] {n ι R : Type} [CommRing R] [Algebra O R]
    (Φ : (n → O) →ₗ[O] ι → R) (z : G → n → O) (N : Submodule R (ι → R)) {p : O} (ξ : G →* O)
    (δ : W → G) (a γ : G) (c₁ : O) (h_cocycle : ∀ g h : G, Φ (z (g * h) - z g - ξ g • z h) ∈ N)
    (h_δ : ∀ w : W, Φ (z (δ w)) ∈ N)
    (h_rel : ∀ θ : G →₀ O, linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0 →
      Φ (linearCombination O z θ) ∈ N)
    (h_fix : ∀ g : G, Φ ((ξ g - 1) • (c₁ • z γ + z a)) ∈ N) :
    ∀ c ∈ formsMod Φ z N p, IsCharacterCocycle u ξ δ γ a c := by
  intro c hc
  obtain ⟨Ψ, hΨ, rfl⟩ := mem_formsMod.1 hc
  have h_coc (g h : G) : Ψ (z (g * h)) = Ψ (z g) + rankOneRep ξ g • Ψ (z h) := by
    have h_smul : rankOneRep ξ g • Ψ (z h) = ξ g • Ψ (z h) := by simp
    rw [h_smul, ← sub_eq_iff_eq_add', ← sub_eq_zero, ← map_sub, ← map_smul, ← map_sub]
    exact hΨ (h_cocycle g h)
  have h_rel_eq (θ : G →₀ O) (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
      linearCombination O (Ψ ∘ z) θ = 0 := by
    rw [← Finsupp.apply_linearCombination]
    exact hΨ (h_rel θ hθ)
  have h_obey : Ψ ∘ z ∈ ribetCocycles u (rankOneRep ξ) p :=
    mem_ribetCocycles.2 ⟨h_coc, h_rel_eq⟩
  have h_kill (hγ : Ψ (z γ) = 0) (g : G) : (ξ g - 1) • Ψ (z a) = 0 := by
    have h_fix_eq : Ψ ((ξ g - 1) • (c₁ • z γ + z a)) = 0 := hΨ (h_fix g)
    rwa [map_smul, map_add, map_smul, hγ, smul_zero, zero_add] at h_fix_eq
  exact ⟨h_obey, fun w ↦ hΨ (h_δ w), h_kill⟩

/-- Let `η` be a character of `A` and `p ≠ 0`. Let `N` hold `p` times every row and, for each
generator `gen i`, the row `v (z (gen i)) - eᵢ`, where `gen` is the identity on `s`. Let `E` read
rows under `η` on the `S₀`-coordinates only, and take the linear forms `Ψ` modulo `p` that kill
every `m` with `E (v m)` in the image of `N` under `E`. Suppose that every function `Ψ ∘ z` that
vanishes on `s` is zero. Then for each `i : S₀` some row in `N` is, under `η`, the unit vector `i`
on the `S₀`-coordinates. -/
lemma exists_unit_row {O G : Type} [CommRing O] [DVR O] {Λ A W S₀ : Type} [CommRing Λ]
    [Algebra O Λ] [Ring A] [Algebra Λ A] [Algebra O A] [IsScalarTower O Λ A] [Fintype W]
    [DecidableEq W] [Fintype S₀] [DecidableEq S₀] [DecidableEq G] {s : Finset G} (η : A →ₐ[Λ] Λ)
    (N : Submodule A (W ⊕ S₀ ⊕ s → A)) (v : (W ⊕ S₀ ⊕ s → O) →ₗ[O] W ⊕ S₀ ⊕ s → A)
    (gen : W ⊕ S₀ ⊕ s → G) (z : G → W ⊕ S₀ ⊕ s → O) {p : O} (hp : p ≠ 0)
    (h_p : ∀ w : W ⊕ S₀ ⊕ s → A, p • w ∈ N)
    (h_gen : ∀ i : W ⊕ S₀ ⊕ s, v (z (gen i)) - Pi.single i 1 ∈ N)
    (h_gen_s : ∀ j : s, gen (inr (inr j)) = j)
    (E : (W ⊕ S₀ ⊕ s → A) →ₗ[Λ] S₀ → Λ)
    (hE : ∀ (w : W ⊕ S₀ ⊕ s → A) (j : S₀), E w j = η (w (inr (inl j))))
    (h_detect :
      IsDetectedBy (formsMod (E.restrictScalars O ∘ₗ v) z ((N.restrictScalars Λ).map E) p) s)
    (i : S₀) :
    ∃ w ∈ N, ∀ j : S₀, η (w (inr (inl j))) = if j = i then 1 else 0 := by
  -- By duality (`mem_of_forall_form_eq_zero`), the image of `v (z (gen i))` lies in that of `N`;
  -- modulo `N` this row is the unit row `eᵢ`.
  let K : Submodule Λ (S₀ → Λ) := (N.restrictScalars Λ).map E
  have hK {w : W ⊕ S₀ ⊕ s → A} (hw : w ∈ N) : E w ∈ K := mem_map_of_mem hw
  have hK_p (m : W ⊕ S₀ ⊕ s → O) : E (v (p • m)) ∈ K := hK (by simpa using h_p (v m))
  -- The unit row at `g ∈ s` has no `S₀`-coordinates.
  have hK_s (g : s) : E (v (z g)) ∈ K := by
    have h_unit : E (Pi.single (inr (inr g)) 1) = 0 := funext fun j ↦ by simp [hE]
    simpa [h_gen_s, h_unit] using hK (h_gen (inr (inr g)))
  have hK_i : E (v (z (gen (inr (inl i))))) ∈ K := by
    refine mem_of_forall_form_eq_zero (Φ := E.restrictScalars O ∘ₗ v) hp hK_p fun Ψ hΨ ↦ ?_
    have h_zero : Ψ ∘ z = 0 :=
      h_detect _ (mem_formsMod.2 ⟨Ψ, hΨ, rfl⟩) fun g hg ↦ hΨ (hK_s ⟨g, hg⟩)
    exact congrFun h_zero (gen (inr (inl i)))
  have hK_unit : E (Pi.single (inr (inl i)) 1) ∈ K := by
    simpa using K.sub_mem hK_i (hK (h_gen (inr (inl i))))
  obtain ⟨w, hw, hw_eq⟩ : ∃ w ∈ N, E w = E (Pi.single (inr (inl i)) 1) := mem_map.1 hK_unit
  exact ⟨w, hw, fun j ↦ by simpa [hE, Pi.single_apply] using congrFun hw_eq j⟩

/-- Clearing the `S₀`-coordinates. Let the rows `ν i ∈ N` be, under the character `η`, the unit
vectors on the `S₀`-coordinates. Subtracting multiples of them turns a row `w ∈ N` into a row of `N`
that is zero under `η` on the `S₀`-coordinates; on the `S`-coordinates it is the result of
eliminating the `S₀`-coordinates of `w` by the `ν i`. -/
lemma exists_row_apply_eq_zero {Λ A W S₀ S : Type} [CommRing Λ] [Ring A] [Algebra Λ A]
    [Fintype S₀] [DecidableEq S₀] [Fintype S] [DecidableEq S] (η : A →ₐ[Λ] Λ)
    {N : Submodule A (W ⊕ S₀ ⊕ S → A)} {ν : S₀ → W ⊕ S₀ ⊕ S → A} (hν : ∀ i : S₀, ν i ∈ N)
    (hν_eq : ∀ i j : S₀, η (ν i (inr (inl j))) = if j = i then 1 else 0)
    {w : W ⊕ S₀ ⊕ S → A} (hw : w ∈ N) :
    ∃ w' ∈ N,
      (∀ i : S₀, η (w' (inr (inl i))) = 0) ∧
      (fun j : S ↦ η (w' (inr (inr j)))) =
        vecMulLinear
          (fromRows (-of fun (i : S₀) (j : S) ↦ η (ν i (inr (inr j)))) (1 : Matrix S S Λ))
          fun l : S₀ ⊕ S ↦ η (w (inr l)) := by
  refine ⟨w - ∑ i : S₀, w (inr (inl i)) • ν i,
    sub_mem hw (sum_mem fun i _ ↦ N.smul_mem _ (hν i)), fun i ↦ ?_, funext fun j ↦ ?_⟩
  · simp [hν_eq]
  · simp [vecMul_eq_sum, one_apply, sub_eq_neg_add]

end SmallLemmas

end New.Selmer

end RibetFirstOrder
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.RibetMatrices
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tied rows and the matrices of Ribet's method to first order

This file sets up Ribet's method to first order: the action of `O[X j][G]` through representations
and characters, the tie ideal and the tied rows. It then finds matrices of tied rows with bounded
determinant on the main summand, and matrices of tied rows that serve all characters at once
through Fitting ideals.

## Main definitions and results

* `New.Selmer.tieIdeal`, `New.Selmer.tiedRows`: the left ideal of `O[X j][G]` spanned by what every
  `u x` kills, `p I`, the relations that tie `τ k` to `φ k`, and `I ρ₀`, with `I` the augmentation
  ideal; and the rows whose element lies in it. The actions are `polyAction` and `polyChar`; the
  relations are `coordRows_cocycle_mem_tiedRows` and the lemmas after it.
* `New.Selmer.exists_tiedRows_addVal_det_le`: the main summand, for the tied rows: matrices of
  tied rows whose determinant on the block is bounded by the length of a module of cocycles.
* `New.Selmer.nonempty_characterRows`: matrices of tied rows that serve all characters at once.

Notions from other files:
* `New.Selmer.fittingIdeal N`: the ideal of `R` generated by the determinants of square matrices
  with all rows in `N ⊆ R^ι`, the zeroth Fitting ideal of `R^ι / N`.
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
* `New.Selmer.IsTraceIdeal` (`FittingBlock`): `S` holds the characteristic polynomials, and the
  `S`-module `𝒥` holds the traces of given relations.
* `New.Selmer.IsCharacterCocycle` (`FittingBlock`): a cocycle `c : G → O / p` for the character
  `χ` that obeys the linear relations among the `(u x g - 1)_x` and vanishes at the `δ v`; if
  `c γ = 0`, then every `χ g - 1` kills `c a`.
* `New.Selmer.IsDetectedBy` (`FittingBlock`): an element of the module that vanishes on `s` is zero.
-/

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice

open _root_.Finsupp (linearCombination)

open _root_.MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

/-! ### The set-up of Ribet's method to first order

The group algebra `Λ[G]`, `Λ = O[X j]`, acts through every representation and character over `O`
(`polyAction`, `polyChar`). -/

section SetUp

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- The element `c g` of `O[X j][G]` acts by `c` times the matrix `ρ g`. -/
lemma polyAction_single {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O) (g : G)
    (c : MvPolynomial J O) :
    polyAction J ρ (MonoidAlgebra.single g c) =
      c • (Algebra.ofId O (MvPolynomial J O)).mapMatrix (ρ g) := by
  simp [polyAction]

/-- The action of a polynomial in a group element `g` is that polynomial in the matrix `ρ g`. -/
lemma polyAction_aeval {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O) (g : G)
    (P : O[X]) :
    polyAction J ρ (aeval (MonoidAlgebra.single g (1 : MvPolynomial J O)) P) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (aeval (ρ g) P) := by
  have h_single : (polyAction J ρ).restrictScalars O (MonoidAlgebra.single g 1) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix (ρ g) := by
    simp [polyAction_single]
  rw [← aeval_algHom_apply (Algebra.ofId O (MvPolynomial J O)).mapMatrix, ← h_single,
    aeval_algHom_apply, AlgHom.restrictScalars_apply]

/-- The element `c g` of `O[X j][G]` acts by `c * ξ g`. -/
lemma polyChar_single (ξ : G →* O) (g : G) (c : MvPolynomial J O) :
    polyChar J ξ (MonoidAlgebra.single g c) = c * .C (ξ g) := by
  simp [polyChar]

/-- The entry `i` of the row of `m` is `m i` times the unit of `O[X j][G]`. -/
lemma coordRows_apply {ι : Type} (m : ι → O) (i : ι) :
    coordRows J ι m i = m i • (1 : (MvPolynomial J O)[G]) :=
  rfl

/-- A character reads the entry `j` of the row of `m` as the constant `m j`. -/
lemma polyChar_coordRows {ι : Type} (ξ : G →* O) (m : ι → O) (j : ι) :
    polyChar J ξ (coordRows J ι m j) = MvPolynomial.C (m j) := by
  rw [coordRows_apply, AlgHom.map_smul_of_tower, map_one, MvPolynomial.C_eq_smul_one]

lemma rowValue_apply {ι : Type} [Fintype ι] (gen : ι → G) (r : ι → (MvPolynomial J O)[G]) :
    rowValue J gen r = ∑ i : ι, r i * (MonoidAlgebra.single (gen i) 1 - 1) :=
  rfl

lemma evalRowAtChar_apply (ξ : G →* O) {W' ι' : Type} (w : W' ⊕ ι' → (MvPolynomial J O)[G])
    (i : ι') :
    evalRowAtChar J ξ W' ι' w i = polyChar J ξ (w (inr i)) :=
  rfl

/-- What every `u x` kills lies in the tie ideal. -/
lemma ker_le_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]} :
    (⨅ x : Y, RingHom.ker (polyAction J (u x))) ≤ tieIdeal u p τ φ ε ρ₀ :=
  le_sup_left.trans (le_sup_left.trans le_sup_left)

/-- `p` times the augmentation ideal lies in the tie ideal. -/
lemma map_augmentationIdeal_le_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}
    {ρ₀ : (MvPolynomial J O)[G]} :
    (augmentationIdeal (O := O) (G := G) J).map (.mulRight (MvPolynomial J O)[G] (p • 1)) ≤
      tieIdeal u p τ φ ε ρ₀ :=
  le_sup_right.trans (le_sup_left.trans le_sup_left)

/-- The tie `τ k - 1 - X j * (ε j)(φ k) * (φ k - 1)` of index `k = (j, b)` lies in the tie
ideal. -/
lemma tie_mem_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}
    (k : J × Bool) :
    MonoidAlgebra.single (τ k) 1 - 1 - (MvPolynomial.X k.1 : MvPolynomial J O) •
      (aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) *
        (MonoidAlgebra.single (φ k) 1 - 1)) ∈ tieIdeal u p τ φ ε ρ₀ :=
  mem_sup_left (mem_sup_right (subset_span ⟨k, rfl⟩))

/-- For `r` in the augmentation ideal, `r ρ₀` lies in the tie ideal. -/
lemma mul_mem_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}
    {r : (MvPolynomial J O)[G]} (hr : r ∈ augmentationIdeal (O := O) (G := G) J) :
    r * ρ₀ ∈ tieIdeal u p τ φ ε ρ₀ :=
  mem_sup_right (mem_map_of_mem hr)

lemma mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {p : O} {τ φ : J × Bool → G}
    {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]} {r : ι → (MvPolynomial J O)[G]} :
    r ∈ tiedRows u gen p τ φ ε ρ₀ ↔ rowValue J gen r ∈ tieIdeal u p τ φ ε ρ₀ :=
  Iff.rfl

end SetUp

section TiedRows

variable {O Y G J σ : Type} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G]
  (u : Y → G →* Matrix σ σ O)

variable {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O} {p : O} {τ φ : J × Bool → G}
  {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}

/-- Under `u x`, the element `∑ m i (gen i - 1)` of the row of a vector `m` over `O` acts as the
combination of the matrices `u x (gen i) - 1` with coefficients `m i`. -/
lemma polyAction_rowValue_coordRows (x : Y) (m : ι → O) :
    polyAction J (u x) (rowValue J gen (coordRows J ι m)) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix
        (Fintype.linearCombination O (fun (i : ι) (y : Y) ↦ u y (gen i) - 1) m x) := by
  rw [rowValue_apply, Fintype.linearCombination_apply, Finset.sum_apply, map_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [coordRows_apply, smul_one_mul, AlgHom.map_smul_of_tower, Pi.smul_apply, map_smul,
    map_sub, map_one, polyAction_single, one_smul]

/-- If the `z g` are coordinates of the `u · g - 1` in the `u · gen i - 1`, then the element of the
row of `z g` acts under `u x` as `g - 1`. -/
lemma polyAction_rowValue_coordRows_of_areCoordinates (hz : AreCoordinates u gen z) (x : Y)
    (g : G) :
    polyAction J (u x) (rowValue J gen (coordRows J ι (z g))) =
      polyAction J (u x) (MonoidAlgebra.single g 1) - 1 := by
  simp only [polyAction_rowValue_coordRows, hz g, polyAction_single, one_smul, map_sub, map_one]

/-- The element `∑ w i (gen i - 1)` of every row `w` lies in the augmentation ideal. -/
lemma rowValue_mem_augmentationIdeal (w : ι → (MvPolynomial J O)[G]) :
    rowValue J gen w ∈ augmentationIdeal (O := O) (G := G) J := by
  simp [RingHom.mem_ker, rowValue_apply, polyChar_single]

/-- A row whose element `∑ r i (gen i - 1)` is killed by every `u x` is tied, that is, its element
lies in the tie ideal. -/
lemma mem_tiedRows_of_forall_eq_zero {r : ι → (MvPolynomial J O)[G]}
    (h_zero : ∀ x : Y, polyAction J (u x) (rowValue J gen r) = 0) :
    r ∈ tiedRows u gen p τ φ ε ρ₀ :=
  (mem_tiedRows u).2
    (ker_le_tieIdeal u ((Submodule.mem_iInf _).2 fun x ↦ RingHom.mem_ker.2 (h_zero x)))

/-- The cocycle rule. Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Then the row of
`z (g h) - z g` minus `g` times the row of `z h` is tied, as every `u x` kills its element. -/
lemma coordRows_cocycle_mem_tiedRows (hz : AreCoordinates u gen z) (g h : G) :
    coordRows J ι (z (g * h) - z g) -
      MonoidAlgebra.single g (1 : MvPolynomial J O) • coordRows J ι (z h) ∈
      tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  -- The element acts as `(g h - 1) - (g - 1) - g (h - 1) = 0`.
  have h_mul : polyAction J (u x) (MonoidAlgebra.single (g * h) 1) =
      polyAction J (u x) (MonoidAlgebra.single g 1) *
        polyAction J (u x) (MonoidAlgebra.single h 1) := by
    rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]
  simp [polyAction_rowValue_coordRows_of_areCoordinates u hz, h_mul, mul_sub]

/-- If the `z g` are coordinates of the `u · g - 1` (`hz`), then the row `coordRows J ι (z (gen i))`
minus the unit vector `i` is tied: it lies in `tiedRows u gen p τ φ ε ρ₀`, so its element
`∑ r i (gen i - 1)` lies in the tie ideal. -/
lemma coordRows_gen_sub_single_mem_tiedRows [DecidableEq ι] (hz : AreCoordinates u gen z) (i : ι) :
    coordRows J ι (z (gen i)) - Pi.single i 1 ∈ tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  have h_unit : rowValue (O := O) J gen (Pi.single i 1) = MonoidAlgebra.single (gen i) 1 - 1 := by
    simp [rowValue]
  simp [polyAction_rowValue_coordRows_of_areCoordinates u hz, h_unit]

/-- If the `z g` are coordinates of the `u · g - 1` in the `u · gen i - 1` (`AreCoordinates`) and
`∑ θ g (u · g - 1) = 0`, then the row `coordRows` of `∑ θ g z g` lies in
`tiedRows u gen p τ φ ε ρ₀`. -/
lemma coordRows_linearCombination_mem_tiedRows (hz : AreCoordinates u gen z) (θ : G →₀ O)
    (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
    coordRows J ι (linearCombination O z θ) ∈ tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  have h_comb : Fintype.linearCombination O (fun (i : ι) (y : Y) ↦ u y (gen i) - 1)
      (linearCombination O z θ) = linearCombination O (fun (g : G) (y : Y) ↦ u y g - 1) θ := by
    simp only [Finsupp.apply_linearCombination, Function.comp_def, hz]
  rw [polyAction_rowValue_coordRows, h_comb, hθ, Pi.zero_apply, map_zero]

/-- `p` times a row is tied: its element lies in `p` times the augmentation ideal. -/
lemma smul_mem_tiedRows (w : ι → (MvPolynomial J O)[G]) : p • w ∈ tiedRows u gen p τ φ ε ρ₀ := by
  have h_smul : rowValue J gen (p • w) = rowValue J gen w * (p • 1) := by
    rw [LinearMap.map_smul_of_tower, mul_smul_one]
  rw [mem_tiedRows, h_smul]
  exact map_augmentationIdeal_le_tieIdeal u (mem_map_of_mem (rowValue_mem_augmentationIdeal w))

end TiedRows

section TiedRelations

variable {O L Y G J σ : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}

/-- The ties. Let `u x` (`x : Y`) be representations of `G` over `O`, let the `z g` be coordinates
of the families `(u x g - 1)_x` in the `(u x (gen l) - 1)_x`, and let `i = (j, b)`. For every `p`
and `ρ₀`, the row of `z (τ i)` minus `X j * (ε j)(φ i)` times the row of `z (φ i)` is tied: its
element is the tie `τ i - 1 - X j * (ε j)(φ i) * (φ i - 1)` plus elements that every `u x` kills. -/
lemma coordRows_tau_sub_mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (i : J × Bool) :
    coordRows J ι (z (τ i)) - (MvPolynomial.X i.1 : MvPolynomial J O) •
      aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ i)) (ε i.1) • coordRows J ι (z (φ i)) ∈
        tiedRows u gen p τ φ ε ρ₀ := by
  have h_ker (g : G) : rowValue J gen (coordRows J ι (z g)) - (MonoidAlgebra.single g 1 - 1) ∈
      ⨅ x : Y, RingHom.ker (polyAction J (u x)) := by
    simp [RingHom.mem_ker, polyAction_rowValue_coordRows_of_areCoordinates u hz]
  set c : (MvPolynomial J O)[G] := aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ i)) (ε i.1)
  have h_val : rowValue J gen (coordRows J ι (z (τ i)) -
      (MvPolynomial.X i.1 : MvPolynomial J O) • c • coordRows J ι (z (φ i))) =
      (MonoidAlgebra.single (τ i) 1 - 1 -
        (MvPolynomial.X i.1 : MvPolynomial J O) • (c * (MonoidAlgebra.single (φ i) 1 - 1))) +
      ((rowValue J gen (coordRows J ι (z (τ i))) - (MonoidAlgebra.single (τ i) 1 - 1)) -
        (MvPolynomial.X i.1 : MvPolynomial J O) • (c *
          (rowValue J gen (coordRows J ι (z (φ i))) - (MonoidAlgebra.single (φ i) 1 - 1)))) := by
    simp only [map_sub, LinearMap.map_smul_of_tower, map_smul, smul_eq_mul, mul_sub, smul_sub]
    abel
  rw [mem_tiedRows, h_val]
  refine add_mem (tie_mem_tieIdeal u i) (ker_le_tieIdeal u ?_)
  exact sub_mem (h_ker (τ i))
    (Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_left _ c (h_ker (φ i))))

/-- If the `z g` are coordinates of the `u · g - 1`, then the element of the row `normaliserRow`
acts under every `u x` as `ρ₀ = e + (1 - e) (a - 1)`, `e = c₁ (γ - 1)` (`tiedNormaliser`). -/
lemma polyAction_rowValue_normaliserRow {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (γ a : G) (c₁ : O) (x : Y) :
    polyAction J (u x) (rowValue J gen (normaliserRow z γ a c₁)) =
      polyAction J (u x) (tiedNormaliser J γ a c₁) := by
  simp [normaliserRow, tiedNormaliser, polyAction_rowValue_coordRows_of_areCoordinates u hz,
    AlgHom.map_smul_of_tower]

/-- The multiples of `ρ₀`. Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`,
with `u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Put
`ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`) in `O[X j][G]`, the variables
`X j` being indexed by `J`, and let `c₁ z γ + (1 - n) z a` be its row (`normaliserRow`). Then
`g - 1` times this row is tied. -/
lemma sub_one_smul_normaliserRow_mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (γ a : G) (c₁ : O) (g : G) :
    (MonoidAlgebra.single g (1 : MvPolynomial J O) - 1) • normaliserRow z γ a c₁ ∈
      tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁) := by
  -- The row value is `(g - 1) ρ₀` plus `g - 1` times an element that every `u x` kills.
  set g₁ : (MvPolynomial J O)[G] := MonoidAlgebra.single g 1 - 1 with hg₁
  have h_diff : rowValue J gen (g₁ • normaliserRow z γ a c₁) = g₁ * tiedNormaliser J γ a c₁ +
      g₁ * (rowValue J gen (normaliserRow z γ a c₁) - tiedNormaliser J γ a c₁) := by
    rw [map_smul, smul_eq_mul, mul_sub, add_sub_cancel]
  have h_aug : g₁ ∈ augmentationIdeal (O := O) (G := G) J := by
    simp [hg₁, RingHom.mem_ker, polyChar_single]
  have h_ker : rowValue J gen (normaliserRow z γ a c₁) - tiedNormaliser J γ a c₁ ∈
      ⨅ x : Y, RingHom.ker (polyAction J (u x)) := by
    simp [RingHom.mem_ker, polyAction_rowValue_normaliserRow u hz]
  rw [mem_tiedRows, h_diff]
  exact add_mem (mul_mem_tieIdeal u h_aug) (ker_le_tieIdeal u (Ideal.mul_mem_left _ g₁ h_ker))

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, and let the generators
`gen` with index in `W'` be the `δ w`. Suppose that the polynomial `o w * (X - 1)` kills every
`u x (δ w)`. Then the row whose only entry, at `w`, is the value of the polynomial `o w` at `δ w` in
the group algebra `O[X j][G]` is tied, as every `u x` kills its element. -/
lemma single_mem_tiedRows {W' κ' : Type} [Fintype W'] [DecidableEq W'] [Fintype κ'] [DecidableEq κ']
    {gen : W' ⊕ κ' → G} {δ : W' → G} (h_gen : ∀ w : W', gen (inl w) = δ w)
    {o : W' → O[X]} (hδ_poly : ∀ (w : W') (x : Y), aeval (u x (δ w)) (o w * (X - 1)) = 0) (w : W') :
    Pi.single (inl w) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (δ w)) (o w)) ∈
      tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  have h_val : rowValue J gen
      (Pi.single (inl w) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (δ w)) (o w))) =
      aeval (MonoidAlgebra.single (δ w) (1 : MvPolynomial J O)) (o w * (X - 1)) := by
    simp [rowValue, h_gen]
  rw [h_val, polyAction_aeval, hδ_poly, map_zero]

end TiedRelations

section Steps

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}

/-! ### The matrix on the main summand -/

/-! ### The matrix on the characters -/

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, let the generators
`gen` be the `δ w` and the `gen' i`, with `u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and
`x` (`AreCoordinates`), and let the character `ξ` be trivial at `γ`. Read rows on `ξ` with the
`δ`-coordinates forgotten (`evalRowAtChar`), apply a linear map `A`, and let `K` contain the image
of the tied rows for `ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`). Then for
every linear form `Ψ` with values in `O / p` on coordinate vectors that kills the vectors sent into
`K`, the function `Ψ ∘ z` is a cocycle for `ξ` in the sense of `IsCharacterCocycle`: it obeys the
linear relations among the families `(u x g - 1)_x`, vanishes at the `δ w`, and if it vanishes at
`γ` then every `ξ g - 1` kills its value at `a`. -/
lemma isCharacterCocycle_of_tiedRows [DVR O] {ξ : G →* O}
    [Fintype W] {δ : W → G} {ι' : Type} [Fintype ι'] {gen' : ι' → G} {z : G → W ⊕ ι' → O}
    (hz : AreCoordinates u (δ ⊕ᵥ gen') z)
    {γ a : G} (hξγ : ξ γ = 1) (c₁ : O) {r' : Type}
    (A : (ι' → MvPolynomial J O) →ₗ[MvPolynomial J O] r' → MvPolynomial J O)
    {K : Submodule (MvPolynomial J O) (r' → MvPolynomial J O)}
    (hK : ((tiedRows u (δ ⊕ᵥ gen') p τ φ ε (tiedNormaliser J γ a c₁)).restrictScalars
      (MvPolynomial J O)).map (A ∘ₗ evalRowAtChar J ξ W ι') ≤ K) :
    ∀ c ∈ formsMod ((A ∘ₗ evalRowAtChar J ξ W ι').restrictScalars O ∘ₗ coordRows J (W ⊕ ι')) z K p,
      IsCharacterCocycle u ξ δ γ a c := by
  classical
  set Φ : (W ⊕ ι' → O) →ₗ[O] r' → MvPolynomial J O :=
    (A ∘ₗ evalRowAtChar J ξ W ι').restrictScalars O ∘ₗ coordRows J (W ⊕ ι')
  -- A tied row that `ξ` reads as `m` off the `δ`-coordinates puts `Φ m` into `K`.
  have h_row (m : W ⊕ ι' → O) {w : W ⊕ ι' → (MvPolynomial J O)[G]}
      (hw : w ∈ tiedRows u (δ ⊕ᵥ gen') p τ φ ε (tiedNormaliser J γ a c₁))
      (h_read : ∀ i : ι', polyChar J ξ (w (inr i)) = MvPolynomial.C (m (inr i))) :
      Φ m ∈ K := by
    have h_eq : evalRowAtChar J ξ W ι' w = evalRowAtChar J ξ W ι' (coordRows J (W ⊕ ι') m) := by
      funext i
      rw [evalRowAtChar_apply, evalRowAtChar_apply, h_read, polyChar_coordRows]
    exact hK ⟨w, hw, congrArg A h_eq⟩
  have h_cocycle (g h : G) : Φ (z (g * h) - z g - ξ g • z h) ∈ K := by
    refine h_row _ (coordRows_cocycle_mem_tiedRows u hz g h) fun i ↦ ?_
    simp [polyChar_coordRows, polyChar_single]
  have h_δ (w : W) : Φ (z (δ w)) ∈ K := by
    refine h_row _ (coordRows_gen_sub_single_mem_tiedRows u hz (inl w)) fun i ↦ ?_
    simp [polyChar_coordRows]
  have h_rel (θ : G →₀ O) (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
      Φ (linearCombination O z θ) ∈ K :=
    h_row _ (coordRows_linearCombination_mem_tiedRows u hz θ hθ) fun i ↦
      polyChar_coordRows ξ _ (inr i)
  -- On `ξ`, the row `(g - 1) normaliserRow` is `(ξ g - 1) (c₁ z γ + z a)`, as `ξ γ = 1`.
  have h_fix (g : G) : Φ ((ξ g - 1) • (c₁ • z γ + z a)) ∈ K := by
    refine h_row _ (sub_one_smul_normaliserRow_mem_tiedRows u hz γ a c₁ g) fun i ↦ ?_
    simp [normaliserRow, polyChar_coordRows, polyChar_single, hξγ, AlgHom.map_smul_of_tower,
      MvPolynomial.smul_eq_C_mul]
  exact isCharacterCocycle_of_mem_formsMod u Φ z K ξ δ a γ c₁ h_cocycle h_δ h_rel h_fix

/-- The ties hold on the character `ξ e`. Let `u x` (`x : Y`) be matrix representations of the group
`G` over `O`, let the generators `gen` be the `δ w` and the `gen' i`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`), and let `ε k.1` have
the value `1` modulo `p` at `ξ e (φ k)`. Then the row of `z (τ k) - X k.1 · z (φ k)`, read on `ξ e`
with the `δ`-coordinates forgotten (`evalRowAtChar`) and then mapped by `A`, is the image of a tied
row for `ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`). -/
lemma tie_mem_map_tiedRows {t : ℕ} {ξ : Fin t → G →* O} [Fintype W] {δ : W → G}
    {ι' : Type} [Fintype ι'] {gen' : ι' → G} {z : G → W ⊕ ι' → O}
    (hz : AreCoordinates u (δ ⊕ᵥ gen') z)
    {γ a : G} {c₁ : O} (e : Fin t) {r' : Type}
    (A : (ι' → MvPolynomial J O) →ₗ[MvPolynomial J O] r' → MvPolynomial J O) (k : J × Bool)
    (hε : p ∣ (ε k.1).eval (ξ e (φ k)) - 1) :
    A (fun l : ι' ↦ polyChar J (ξ e) (coordRows J (W ⊕ ι') (z (τ k)) (inr l))) -
        (MvPolynomial.X k.1 : MvPolynomial J O) •
          A (fun l : ι' ↦ polyChar J (ξ e) (coordRows J (W ⊕ ι') (z (φ k)) (inr l))) ∈
      ((tiedRows u (δ ⊕ᵥ gen') p τ φ ε (tiedNormaliser J γ a c₁)).restrictScalars
        (MvPolynomial J O)).map (A ∘ₗ evalRowAtChar J (ξ e) W ι') := by
  -- On `ξ e` the factor is `1 + p c`; the row `p X c z (φ k)` is tied and corrects the tie.
  obtain ⟨c, hc⟩ : ∃ c : O, (ε k.1).eval (ξ e (φ k)) - 1 = p * c := hε
  have h_ε : polyChar J (ξ e)
      (aeval (MonoidAlgebra.single (φ k) (1 : MvPolynomial J O)) (ε k.1)) = 1 + .C p * .C c := by
    rw [← map_mul, ← hc, map_sub, map_one, add_sub_cancel]
    simp [polyChar_single, aeval_eq_sum_range, eval_eq_sum_range, MvPolynomial.smul_eq_C_mul]
  refine ⟨_, add_mem (coordRows_tau_sub_mem_tiedRows u hz k) (smul_mem_tiedRows u
    ((.X k.1 : MvPolynomial J O) • coordRows J (W ⊕ ι') (c • z (φ k)))), ?_⟩
  rw [← A.map_smul, ← A.map_sub, LinearMap.comp_apply]
  refine congrArg A (funext fun l ↦ ?_)
  have h_ring (x y₁ y₂ p' c' : MvPolynomial J O) :
      y₁ - x * ((1 + p' * c') * y₂) + p' * (x * (c' * y₂)) = y₁ - x * y₂ := by ring
  simp [h_ε, h_ring, coordRows, polyChar_single, evalRowAtChar_apply, MvPolynomial.smul_eq_C_mul]

/-- The Fitting block of one character `ξ e`. Let `u x` (`x : Y`) be matrix representations of the
group `G` over `O`, a discrete valuation ring with valuation `v`, let `gen` list the `δ w` and the
members of `s₀` and of `s` (`ribetGenerators`), with `u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all
`g` and `x` (`AreCoordinates`), and let the characters be trivial on `γ`. Suppose that `p ≠ 0`, that
`ε j` is `1` modulo `p` at `ξ e (φ (j, b))`, and that every module `Z` of character cocycles for
`ξ e` satisfies `HasTriangleCost` along the `j` of type `ty j = e`. Read the tied rows for
`ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`) on `ξ e` (`evalRowAtChar`), and
subtract from the `s`-part of each row the `s`-parts of any given rows `ν i`, weighted by the
`s₀`-coordinates of the row. Then some `Γ`, whose constant term has valuation at most
`b e + (#{ty j = e} + #s) v(C)`, has `Γ ∏ X j` (over `ty j = e`) in the Fitting ideal of the image,
enlarged by the vectors over the colon ideal `(𝔫 : ∏ X j)` (over `ty j < e`). Here `𝔫` is spanned by
the monomials that do not divide the product of all variables (`nonDivisorIdeal`). `HasTriangleCost`
asks for a set `A ⊆ G` such that, with `Z₀` the part of `Z` vanishing on `A`: for `j` of type `e`
and `c ∈ Z₀`, `C` kills `c (τ (j, true)) - c (τ (j, false))` as soon as
`c (τ (i, true)) = c (τ (i, false))` for all `i < j` and `c (φ (i, true)) = c (φ (i, false))` for
the `i < j` of type `e`; and the length of `Z / Z₀` plus the length of `Z₁` modulo its `C`-torsion
is at most `b e`, for every submodule `Z₁ ≤ Z₀` whose members vanish at all `τ k` and have
`c (φ (j, true)) = c (φ (j, false))` for `j` of type `e`. -/
lemma exists_mem_fittingIdeal_character [DVR O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
    {ξ : Fin t → G →* O} [Fintype W] [DecidableEq W] {δ : W → G} {s₀ s : Finset G}
    {z : G → W ⊕ s₀ ⊕ s → O} (hz : AreCoordinates u (ribetGenerators δ s₀ s) z)
    {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1) (c₁ : O) (hp : p ≠ 0) {C : O} (ty : J →o Fin t)
    {b : Fin t → ℕ∞} (e : Fin t) (hε : ∀ k : J × Bool, p ∣ (ε k.1).eval (ξ e (φ k)) - 1)
    (h_cost : ∀ Z : Submodule O (G → Unit → QuotSpan p),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) →
      HasTriangleCost Z (fun j : J ↦ τ (j, true)) (fun j : J ↦ τ (j, false))
        (fun j : J ↦ φ (j, true)) (fun j : J ↦ φ (j, false)) {j : J | ty j = e} C (b e))
    (ν : s₀ → W ⊕ s₀ ⊕ s → (MvPolynomial J O)[G]) :
    ∃ Γ : MvPolynomial J O,
      addVal O (constantCoeff Γ) ≤ b e + (#{j : J | ty j = e} + #s) * addVal O C ∧
      Γ * ∏ j : J with ty j = e, MvPolynomial.X j ∈ fittingIdeal
        (((tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)).restrictScalars
          (MvPolynomial J O)).map
          (vecMulLinear
            (fromRows (-of fun (i : s₀) (j : s) ↦ polyChar J (ξ e) (ν i (inr (inr j))))
              (1 : Matrix s s (MvPolynomial J O))) ∘ₗ evalRowAtChar J (ξ e) W (s₀ ⊕ s)) ⊔
        (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j} • ⊤) := by
  let Λ : Type := MvPolynomial J O
  let η : Λ[G] →ₐ[Λ] Λ := polyChar J (ξ e)
  let v : (W ⊕ s₀ ⊕ s → O) →ₗ[O] W ⊕ s₀ ⊕ s → Λ[G] := coordRows J (W ⊕ s₀ ⊕ s)
  let A : (s₀ ⊕ s → Λ) →ₗ[Λ] s → Λ :=
    vecMulLinear (fromRows (-of fun i j ↦ η (ν i (inr (inr j)))) (1 : Matrix s s Λ))
  let F : (W ⊕ s₀ ⊕ s → Λ[G]) →ₗ[Λ] s → Λ := A ∘ₗ evalRowAtChar J (ξ e) W (s₀ ⊕ s)
  let K : Submodule Λ (s → Λ) :=
    ((tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)).restrictScalars Λ).map
      F ⊔
      (nonDivisorIdeal O J).colon {∏ j with ty j < e, MvPolynomial.X j} • ⊤
  let Φ : (W ⊕ s₀ ⊕ s → O) →ₗ[O] s → Λ := F.restrictScalars O ∘ₗ v
  have h_cocycle : ∀ c ∈ formsMod Φ z K p, IsCharacterCocycle u (ξ e) δ γ a c :=
    isCharacterCocycle_of_tiedRows u hz (hξγ e) c₁ A le_sup_left
  have h_smul (w : W ⊕ s₀ ⊕ s → O) : Φ (p • w) ∈ K :=
    mem_sup_left ⟨p • v w, smul_mem_tiedRows u (v w), by simp [Φ]⟩
  have h_gen (g : s) : Φ (z g) - Pi.single g (1 : Λ) ∈ K := by
    have h_unit : F (Pi.single (inr (inr g)) 1) = Pi.single g 1 := by
      ext1
      simp [Λ, F, A, evalRowAtChar_apply, vecMul_eq_sum, Pi.single_apply, one_apply, ite_apply,
        eq_comm]
    have h_row : Φ (z g) - Pi.single g 1 = F (v (z g) - Pi.single (inr (inr g)) 1) := by
      simp [Φ, h_unit]
    rw [h_row]
    exact mem_sup_left (mem_map_of_mem (coordRows_gen_sub_single_mem_tiedRows u hz (inr (inr g))))
  have h_tie (k : J × Bool) : Φ (z (τ k)) - (MvPolynomial.X k.1 : Λ) • Φ (z (φ k)) ∈ K :=
    mem_sup_left (tie_mem_map_tiedRows u hz e A k (hε k))
  refine exists_mul_prod_X_mem_fittingIdeal hp (h_cost _ h_cocycle) h_smul h_gen
    (fun j ↦ h_tie (j, true)) (fun j ↦ h_tie (j, false)) fun j hj i hij ↦ ?_
  -- An earlier variable `X i` has type `e`, or it lies in the colon ideal.
  have hj_type : ty j = e := by simpa using hj
  obtain h_eq | h_lt : ty i = e ∨ ty i < e := ((ty.mono hij.le).trans_eq hj_type).eq_or_lt
  · exact .inl (by simp [h_eq])
  · exact .inr fun w ↦ mem_sup_right (smul_mem_smul (X_mem_colon_nonDivisorIdeal h_lt) mem_top)

/-- Complete the rows `L k` (`k : κ`) to a square matrix by, for each `w : W`, the row with entry
`o w (δ w)` at `inl w` and `0` elsewhere. If the character `ξ` is `1` at every `δ w`, then this
matrix read on `ξ` (`polyChar`) is block triangular. Its determinant is `∏ o w (1)` times the
determinant of the matrix `L k (inr k')` read on `ξ`, that is, the `L k` without the coordinates in
`W`. -/
lemma det_map_polyChar_tame_rows {κ : Type} [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {ξ : G →* O} {δ : W → G} (hξδ : ∀ w : W, ξ (δ w) = 1) (o : W → O[X])
    (L : κ → W ⊕ κ → (MvPolynomial J O)[G]) :
    ((of (Sum.elim (fun w : W ↦
        Pi.single (inl w) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (δ w)) (o w))) L)).map
          (polyChar J ξ)).det =
      .C (∏ w : W, (o w).eval 1) *
        ((of fun k k' : κ ↦ L k (inr k')).map (polyChar J ξ)).det := by
  set P : Matrix (W ⊕ κ) (W ⊕ κ) (MvPolynomial J O) := (of (Sum.elim (fun w : W ↦
    Pi.single (inl w) (aeval (MonoidAlgebra.of (MvPolynomial J O) G (δ w)) (o w))) L)).map
      (polyChar J ξ) with hP
  have h_blocks : P = fromBlocks (diagonal fun w ↦ .C ((o w).eval 1)) 0 P.toBlocks₂₁
      ((of fun k k' : κ ↦ L k (inr k')).map (polyChar J ξ)) := by
    ext1 (w | k) (w' | k')
    · simp [hP, polyChar_single, hξδ, diagonal_apply, Pi.single_apply, eq_comm,
        apply_ite (polyChar J ξ), aeval_eq_sum_range, MvPolynomial.smul_eq_C_mul,
        eval_eq_sum_range]
    · simp [hP]
    · rfl
    · rfl
  rw [h_blocks, det_fromBlocks_zero₁₂, det_diagonal, map_prod]

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, and let `gen` list the
`δ w` and the members of `s₀` and of `s` (`ribetGenerators`), with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Suppose that
`p ≠ 0`, that the characters `ξ e` are trivial on `γ`, and that in every module of character
cocycles for a `ξ e` a member that vanishes on `s` is zero (`IsDetectedBy`). Then there are tied
rows `ν i`, for `ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`), whose `s₀`-part
is the unit vector `i` on every character. -/
lemma exists_unit_rows_mem_tiedRows [DVR O] [DecidableEq G] {t : ℕ} {ξ : Fin t → G →* O}
    [Fintype W] [DecidableEq W] {δ : W → G} {s₀ s : Finset G} {z : G → W ⊕ s₀ ⊕ s → O}
    (hz : AreCoordinates u (ribetGenerators δ s₀ s) z) {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1)
    (c₁ : O) (hp : p ≠ 0)
    (h_detect : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) → IsDetectedBy Z s) :
    ∃ ν : s₀ → W ⊕ s₀ ⊕ s → (MvPolynomial J O)[G],
      (∀ i : s₀, ν i ∈ tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)) ∧
      ∀ (e : Fin t) (i j : s₀), polyChar J (ξ e) (ν i (inr (inl j))) = if j = i then 1 else 0 := by
  let N : Submodule (MvPolynomial J O)[G] (W ⊕ s₀ ⊕ s → (MvPolynomial J O)[G]) :=
    tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)
  -- The forms modulo `p` that kill the image of `N` give cocycles, so `s` detects them.
  have h_one (e : Fin t) (i : s₀) :
      ∃ w ∈ N, ∀ j : s₀, polyChar J (ξ e) (w (inr (inl j))) = if j = i then 1 else 0 := by
    let F : (W ⊕ s₀ ⊕ s → (MvPolynomial J O)[G]) →ₗ[MvPolynomial J O] s₀ → MvPolynomial J O :=
      LinearMap.funLeft _ _ inl ∘ₗ evalRowAtChar J (ξ e) W (s₀ ⊕ s)
    let Z : Submodule O (G → Unit → QuotSpan p) :=
      formsMod (F.restrictScalars O ∘ₗ coordRows J (W ⊕ s₀ ⊕ s)) z
        ((N.restrictScalars (MvPolynomial J O)).map F) p
    have hZ : ∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c :=
      isCharacterCocycle_of_tiedRows u hz (hξγ e) c₁ (LinearMap.funLeft _ _ inl) le_rfl
    exact exists_unit_row (polyChar J (ξ e)) N (coordRows J (W ⊕ s₀ ⊕ s)) (ribetGenerators δ s₀ s) z
      hp (smul_mem_tiedRows u) (coordRows_gen_sub_single_mem_tiedRows u hz) (fun _ ↦ rfl) F
      (fun _ _ ↦ rfl) (h_detect e Z hZ) i
  have h_all (i : s₀) : ∃ w ∈ N, ∀ (e : Fin t) (j : s₀),
      polyChar J (ξ e) (w (inr (inl j))) = if j = i then 1 else 0 :=
    exists_common_unit_row (fun e ↦ polyChar J (ξ e)) N (fun j : s₀ ↦ inr (inl j)) h_one i
  choose ν hν hν_eq using h_all
  exact ⟨ν, hν, fun e i j ↦ hν_eq i e j⟩

/-- Let the rows `ν i ∈ N` be the unit vectors on the `S₀`-coordinates under the character `χ`
(`polyChar`). Read `N` on `χ` (`evalRowAtChar`) and eliminate the `S₀`-coordinates by the `ν i`. An
element `d` of the Fitting ideal of the image is a combination of determinants of matrices `B i`
whose rows lift to rows `B' i j ∈ N`: on `χ`, `B' i j` is zero on the `S₀`-coordinates and is row
`j` of `B i` on the `S'`-coordinates. -/
lemma exists_sum_mul_det_of_mem_fittingIdeal_evalRowAtChar {S₀ S' : Type} [Fintype S₀]
    [DecidableEq S₀] [Fintype S'] [DecidableEq S'] (χ : G →* O)
    {N : Submodule (MvPolynomial J O)[G] (W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G])}
    {ν : S₀ → W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G]} (hν : ∀ i : S₀, ν i ∈ N)
    (hν_eq : ∀ i j : S₀, polyChar J χ (ν i (inr (inl j))) = if j = i then 1 else 0)
    {d : MvPolynomial J O}
    (hd : d ∈ fittingIdeal ((N.restrictScalars (MvPolynomial J O)).map
      (vecMulLinear (fromRows (-of fun (i : S₀) (j : S') ↦ polyChar J χ (ν i (inr (inr j))))
        (1 : Matrix S' S' (MvPolynomial J O))) ∘ₗ evalRowAtChar J χ W (S₀ ⊕ S')))) :
    ∃ (l : ℕ) (w : Fin l → MvPolynomial J O) (B : Fin l → Matrix S' S' (MvPolynomial J O))
      (B' : Fin l → S' → W ⊕ S₀ ⊕ S' → (MvPolynomial J O)[G]),
      (∀ (i : Fin l) (j : S'), B' i j ∈ N) ∧
      (∀ (i : Fin l) (j : S') (k : S₀), polyChar J χ (B' i j (inr (inl k))) = 0) ∧
      (∀ (i : Fin l) (j : S'), (fun k : S' ↦ polyChar J χ (B' i j (inr (inr k)))) = B i j) ∧
      ∑ i : Fin l, w i * (B i).det = d := by
  obtain ⟨l, w, B, B₁, hB₁, hB₁_eq, hw⟩ := exists_sum_mul_det_of_mem_fittingIdeal_map hd
  have h_clear (i : Fin l) (j : S') : ∃ w' ∈ N,
      (∀ k : S₀, polyChar J χ (w' (inr (inl k))) = 0) ∧
      (fun k : S' ↦ polyChar J χ (w' (inr (inr k)))) = B i j := by
    rw [← hB₁_eq i j]
    exact exists_row_apply_eq_zero (polyChar J χ) hν hν_eq (hB₁ i j)
  choose B' hB' hB'_zero hB'_eq using h_clear
  exact ⟨l, w, B, B', hB', hB'_zero, hB'_eq, hw⟩

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, let `gen` list the
`δ v` and the members of `s₀` and of `s` (`ribetGenerators`), with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`), and put
`ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`). The characters `ξ e` are
trivial on `γ` and on the `δ v`; `o v * (X - 1)` kills the `u x (δ v)`; `p ≠ 0` and `ε j` is `1`
modulo `p` at the `ξ e (φ (j, b))`; `q e` is `C` on `ξ e` and `0` on the other characters. Every
module `Z` of character cocycles for `ξ e` satisfies `HasTriangleCost` along the `j` of type
`ty j = e`, and a member of `Z` that vanishes on `s` is zero (`IsDetectedBy`). Then
(`CharacterRows`) there are matrices `B e i` and weights `w e i` over `O[X j]`, and for each choice
`i` of one `B e (i e)` on every character a matrix of tied rows with determinant
`(∏ o v (1)) C ^ #s det (B e (i e))` on `ξ e`, such that `∑ w e i det (B e i)` is `Γ e ∏ X j` (over
`ty j = e`) modulo the colon ideal `(nonDivisorIdeal O J : ∏ X j)` (over `ty j < e`), for a
polynomial `Γ e` whose constant term has valuation at most `b e + (#{ty j = e} + #s) * addVal O C`.
`HasTriangleCost` asks for a set `A ⊆ G` such that, with `Z₀` the part of `Z` vanishing on `A`: for
`j` of type `e` and `c ∈ Z₀`, `C` kills `c (τ (j, true)) - c (τ (j, false))` as soon as
`c (τ (i, true)) = c (τ (i, false))` for all `i < j` and `c (φ (i, true)) = c (φ (i, false))` for
the `i < j` of type `e`; and the length of `Z / Z₀` plus the length of `Z₁` modulo its `C`-torsion
is at most `b e`, for every submodule `Z₁ ≤ Z₀` whose members vanish at all `τ k` and have
`c (φ (j, true)) = c (φ (j, false))` for `j` of type `e`. -/
lemma nonempty_characterRows_oai [DVR O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
    {ξ : Fin t → G →* O} [Fintype W] [DecidableEq W] {δ : W → G} {o : W → O[X]}
    (hξδ : ∀ (v : W) (e : Fin t), ξ e (δ v) = 1)
    (hδ_poly : ∀ (v : W) (x : Y), aeval (u x (δ v)) (o v * (X - 1)) = 0) {s₀ s : Finset G}
    {z : G → W ⊕ s₀ ⊕ s → O} (hz : AreCoordinates u (ribetGenerators δ s₀ s) z)
    {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1) (c₁ : O) (hp : p ≠ 0)
    (hε : ∀ (e : Fin t) (k : J × Bool), p ∣ (ε k.1).eval (ξ e (φ k)) - 1) {C : O}
    {q : Fin t → (MvPolynomial J O)[G]}
    (hq : ∀ e e' : Fin t, polyChar J (ξ e') (q e) = if e' = e then .C C else 0)
    (ty : J →o Fin t) {b : Fin t → ℕ∞}
    (h_cost : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) →
      HasTriangleCost Z (fun j : J ↦ τ (j, true)) (fun j : J ↦ τ (j, false))
        (fun j : J ↦ φ (j, true)) (fun j : J ↦ φ (j, false)) {j : J | ty j = e} C (b e))
    (h_detect : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) → IsDetectedBy Z s) :
    Nonempty (CharacterRows u ξ δ o s₀ s γ a c₁ C p τ φ ε ty b) := by
  let Λ : Type := MvPolynomial J O
  let η (e : Fin t) : Λ[G] →ₐ[Λ] Λ := polyChar J (ξ e)
  let N : Submodule Λ[G] (W ⊕ s₀ ⊕ s → Λ[G]) :=
    tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)
  obtain ⟨ν, hν, hν_eq⟩ : ∃ ν : s₀ → W ⊕ s₀ ⊕ s → Λ[G], (∀ i : s₀, ν i ∈ N) ∧
      ∀ (e : Fin t) (i j : s₀), η e (ν i (inr (inl j))) = if j = i then 1 else 0 :=
    exists_unit_rows_mem_tiedRows u hz hξγ c₁ hp h_detect
  -- `K e` is the image of `N` on `ξ e`, with the `s₀`-coordinates eliminated by the `ν i`, and
  -- `𝔮 e` is the colon ideal of the variables of earlier types.
  let K (e : Fin t) : Submodule Λ (s → Λ) := (N.restrictScalars Λ).map
    (vecMulLinear (fromRows (-of fun i j ↦ η e (ν i (inr (inr j)))) (1 : Matrix s s Λ)) ∘ₗ
      evalRowAtChar J (ξ e) W (s₀ ⊕ s))
  let 𝔮 (e : Fin t) : Ideal Λ := (nonDivisorIdeal O J).colon {∏ j with ty j < e, .X j}
  have h_block (e : Fin t) : ∃ Γ : Λ,
      addVal O (constantCoeff Γ) ≤ b e + (#{j : J | ty j = e} + #s) * addVal O C ∧
      Γ * ∏ j with ty j = e, .X j ∈ fittingIdeal (K e ⊔ 𝔮 e • ⊤) :=
    exists_mem_fittingIdeal_character u hz hξγ c₁ hp ty e (hε e) (h_cost e) ν
  choose Γ hΓ_val hΓ using h_block
  have h_split (e : Fin t) :
      ∃ d ∈ fittingIdeal (K e), ∃ ζ ∈ 𝔮 e, d + ζ = Γ e * ∏ j with ty j = e, .X j :=
    mem_sup.1 (fittingIdeal.sup_smul_top_le (hΓ e))
  choose d hd ζ hζ hdζ using h_split
  have h_expand (e : Fin t) : ∃ (l : ℕ) (w : Fin l → Λ) (B : Fin l → Matrix s s Λ)
      (B' : Fin l → s → W ⊕ s₀ ⊕ s → Λ[G]),
      (∀ (i : Fin l) (j : s), B' i j ∈ N) ∧
      (∀ (i : Fin l) (j : s) (k : s₀), η e (B' i j (inr (inl k))) = 0) ∧
      (∀ (i : Fin l) (j : s), (fun k : s ↦ η e (B' i j (inr (inr k)))) = B i j) ∧
      ∑ i : Fin l, w i * (B i).det = d e :=
    exists_sum_mul_det_of_mem_fittingIdeal_evalRowAtChar (ξ e) hν (hν_eq e) (hd e)
  choose l w B B' hB' hB'_zero hB'_eq hw using h_expand
  -- Choose one `B e (i e)` for each `e`. Without the coordinates of the `δ v`, the rows `ν j` and
  -- `B' e (i e) j` meet the hypotheses of `exists_rows_det_eq_pow_mul_det`.
  let forget : (W ⊕ s₀ ⊕ s → Λ[G]) →ₗ[Λ[G]] s₀ ⊕ s → Λ[G] := LinearMap.funLeft _ _ inr
  have h_several (i : ∀ e : Fin t, Fin (l e)) : ∃ M' : Matrix (s₀ ⊕ s) (s₀ ⊕ s) Λ[G],
      (∀ k : s₀ ⊕ s, ∃ r ∈ N, forget r = M' k) ∧
      ∀ e : Fin t, (M'.map (η e)).det = .C C ^ #s * (B e (i e)).det := by
    simpa using exists_rows_det_eq_pow_mul_det η (μ := fun _ ↦ .C C) hq (N.map forget)
      (fun e j ↦ ⟨forget (ν j), mem_map_of_mem (hν j), hν_eq e j⟩) (fun e ↦ B e (i e))
      fun e j ↦ ⟨forget (B' e (i e) j), mem_map_of_mem (hB' e (i e) j), hB'_zero e (i e) j,
        congrFun (hB'_eq e (i e) j)⟩
  -- The rows of `M' i` come from tied rows `L i k`; the relations of the `δ v` complete them.
  choose M' hM' hM'_det using h_several
  choose L hL hL_eq using hM'
  let M (i : ∀ e : Fin t, Fin (l e)) : Matrix (W ⊕ s₀ ⊕ s) (W ⊕ s₀ ⊕ s) Λ[G] :=
    of (Sum.elim (fun v ↦ Pi.single (inl v) (aeval (MonoidAlgebra.of Λ G (δ v)) (o v))) (L i))
  have hM (i : ∀ e : Fin t, Fin (l e)) (j : W ⊕ s₀ ⊕ s) : M i j ∈ N := by
    obtain v | k := j
    · exact single_mem_tiedRows u (fun _ ↦ rfl) hδ_poly v
    · exact hL i k
  have hM_det (i : ∀ e : Fin t, Fin (l e)) (e : Fin t) :
      ((M i).map (η e)).det = .C ((∏ v : W, (o v).eval 1) * C ^ #s) * (B e (i e)).det := by
    have forget_L : (of fun k k' : s₀ ⊕ s ↦ L i k (inr k')) = M' i := funext (hL_eq i)
    rw [det_map_polyChar_tame_rows (fun v ↦ hξδ v e), forget_L, hM'_det, map_mul, map_pow,
      mul_assoc]
  exact ⟨{ count := l, coeff := w, charMatrix := B, tiedMatrix := M, multiplier := Γ
           detSum := d, correction := ζ
           tied := hM
           det_map := hM_det
           sum_det := hw
           addVal_constantCoeff_le := hΓ_val
           correction_mem_colon := hζ
           add_eq_mul_prod := hdζ }⟩

end Steps

end New.Selmer

end RibetFirstOrder
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.nonempty_characterRows_oai := @GRHReadable.New.Selmer.nonempty_characterRows_oai
