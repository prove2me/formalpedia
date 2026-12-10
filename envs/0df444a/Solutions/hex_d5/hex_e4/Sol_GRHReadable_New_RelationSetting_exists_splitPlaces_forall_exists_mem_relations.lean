-- Prove2me | solution 1 for GRHReadable.New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:39:02.754791+00:00
-- url     : https://prove2.me/submissions/fb67c59b-5fe1-4b93-bae9-dd5f6f93aa57

import Mathlib
import Definitions.hex_b8.hex_b8.Def_GRHReadableT124
import Theorems.hex_50.hex_b9.Thm_GRHReadable_New_IsLargeLevel_SplitPlaces_mem_and_conj_mem

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUOfNatMatrix _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsInt _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeGfMemSubgroupOfIsLevel _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs

This file studies how inertia and Frobenius elements act on roots of unity and on roots of a
uniformiser over a henselian local field, and in particular over `ℚ_p`. Over `ℚ_ℓ`, with `G_ℓ`
(`New.Gp ℓ`) its absolute Galois group, a Frobenius for `q` raises roots of unity of order prime to
`ℓ` to the `q`-th power, and inertia fixes them. For Weil pairs, degrees add under products and are
determined by the Galois element.

## Main definitions and results

* `New.Cohomology.exists_inertia_smul_eq_of_orbit_subset`,
  `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`: inertia is transitive on the roots of an
  Eisenstein polynomial, in particular on the `n`-th roots of `π`.
* `New.IsLocalGalois.tame_inertia`: the tame theorem. Characters of inertia of order prime to the
  residue characteristic are governed by the action on an `n`-th root `y` of a uniformiser `π`.
  Its three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
  `New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
  `New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.
* `New.Selmer.apply_eq_pow_of_isFrob`: a Frobenius for `q` (`New.IsFrob`) raises a root of unity of
  order prime to `ℓ` to the `q`-th power.
* `New.Selmer.exists_inertia_cyclotomicGp_eq`: every natural number prime to `p` is a value of the
  `p`-adic cyclotomic character on inertia. Inertia permutes the primitive `p ^ (k + 1)`-th roots of
  unity transitively, and `New.Selmer.exists_cyclotomicGp_eq_of_isClosed` passes to the limit by
  compactness.
* `New.Period.IsWeilPair.eq_pow_of_isFrob`: for a homomorphism `j` from a group `Γ` to the absolute
  Galois group of `ℚ_p` and a Weil pair `(j s, m)`, the element `j s` determines `p ^ m`.

Notions from other files:
* `New.IsLocalGalois`: Γ = Gal(Ω/k), with Ω algebraically closed of characteristic 0, stabilises A,
  and A ∩ k is a discrete valuation ring with finite residue field. So k is a henselian local field.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Tame characters of inertia and roots of a uniformiser

`A` is a valuation ring of the algebraically closed field `Ω`; `A x` means `A.valuation x`, and
`valuationVia k A π` is `A` of the image of `π` in `Ω`, and `A.valuation` is written
multiplicatively: value `1` means a unit of `A`, value below `1` the maximal ideal.
-/

namespace New

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.IsSepClosed _root_.MulAction _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Set _root_.Set _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {Γ k Ω : Type*} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.val) {s : Γ} (hs : s ∈ inertiaGroup Γ A)
  {n : ℕ} (hn : A.valuation n = 1) {y : Ω} (hy : y ^ n = algebraMap k Ω π)

namespace Cohomology

/-! ### Inertia and roots of order prime to the residue characteristic -/

include hs hn hy

/-- Let `s` lie in the inertia group of `A` (`hs`), `n` be a unit of `A` (`hn`) and `y ^ n = π`
with `π` in `kˣ` (`hy`). Then `s ^ i • y / y = (s • y / y) ^ i` for every natural number `i`. -/
lemma inertia_pow_smul_div [SMulCommClass Γ k Ω] (i : ℕ) : s ^ i • y / y = (s • y / y) ^ i := by
  induction i with
  | zero => simp [ne_zero_of_tame_root hn hy]
  | succ i ih =>
    -- `s ^ i • y` is another `n`-th root of `π`, so `s` multiplies it by `s • y / y`.
    have root : (s ^ i • y) ^ n = algebraMap k Ω π := by simp [← smul_pow', hy]
    rw [pow_succ', mul_smul, smul_root_eq_ratio_mul hs hn hy root, mul_div_assoc, ih, pow_succ']

end Cohomology

include hπ

variable [TopologicalSpace Γ] [G : IsLocalGalois Γ k A]

/-! ### Transitivity of inertia on roots of a uniformiser -/

/-- Let `f` be a homomorphism on inertia with open kernel of index dividing `n ^ M`, with
`f g ^ n = 1` for all `g`; let `n` be a unit of `A` and `y₁ ^ (n ^ M * n) = π` for the
uniformiser `π` (the section hypothesis `hπ`). Then every element of inertia that fixes `y₁` lies
in the kernel of `f`. -/
private lemma IsLocalGalois.stabilizer_le_ker_of_pow_eq {P : Type*} [Monoid P] {n : ℕ}
    (hn : A.valuation n = 1) (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen)
    (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) {M : ℕ} (card_dvd : f.ker.index ∣ n ^ M) {y₁ : Ω}
    (hy : y₁ ^ (n ^ M * n) = algebraMap k Ω π) :
    stabilizer (inertiaGroup Γ A) y₁ ≤ f.ker := by
  have h_fact : Fact f.ker.IsOpen := ⟨hf⟩
  obtain ⟨y₁_ne, ⟨N_ne⟩⟩ :=
    ne_zero_of_tame_root (A := A) (n := n ^ M * n) (by aesop) hy
  have hn_ne : NeZero n := ⟨right_ne_zero_of_mul N_ne⟩
  -- By Galois theory it is enough that an `r` fixing `y₁` fixes the fixed field of `f.ker`.
  intro r hr
  refine (fixingSubgroup_fixedFieldOf f.ker).le fun ⟨x, hx⟩ ↦ ?_
  apply eq_of_sub_eq_zero
  by_contra h_ne
  -- Otherwise `r x - x`, which `f.ker` fixes, has an orbit of size dividing `n ^ M * n`. As
  -- `y₁ ^ (n ^ M * n) = π`, it has the valuation of a power of `y₁`.
  have ker_le : f.ker ≤ stabilizer (inertiaGroup Γ A) (r • x - x) :=
    fun g hg ↦ mem_stabilizer_iff.2 (sub_mem (smul_mem_fixedPoints_of_normal r hx) hx ⟨g, hg⟩)
  obtain ⟨m, hm⟩ : (stabilizer (inertiaGroup Γ A) (r • x - x)).index ∣ n ^ M * n :=
    (index_dvd_of_le ker_le).trans (card_dvd.mul_right n)
  obtain ⟨d, hd⟩ := G.exists_valuation_pow_inertia_index hπ h_ne
  let w : Ω := (r • x - x) / y₁ ^ (m * d)
  have w_unit : A.valuation w = 1 := by
    simp_all [w, valuationVia, ← hy, zpow_mul, ← zpow_natCast, zpow_comm, zpow_left_inj₀,
      zpow_ne_zero]
  -- Each `r ^ i • w / w` is `1` modulo the maximal ideal, but their sum over `i < n`
  -- telescopes to a multiple of `r ^ n • x - x = 0`. So `n` would not be a unit.
  have pow_fix : r ^ n • x = x := hx ⟨r ^ n, by simp [hP]⟩
  have sum_eq : ∑ i ∈ range n, ((r ^ i).1 • w / w - 1) = -n := by
    -- `↓` rewrites the subgroup action before simp splits the sum
    simp [w, smul_div₀', ← sum_div, smul_sub, smul_smul, smul_eq_self_of_mem_zpowers _ hr,
      ← pow_succ, ↓← Subgroup.smul_def, sum_range_sub (r ^ · • x), pow_fix]
  have h_sum_lt : A.valuation (∑ i ∈ range n, ((r ^ i).1 • w / w - 1)) < 1 :=
    A.valuation.map_sum_lt' one_pos fun i _ ↦ valuation_smul_div_sub_one_lt_one (r ^ i).2 w_unit
  simp only [sum_eq, Valuation.map_neg, hn, lt_self_iff_false] at h_sum_lt

/-! ### The tame theorem -/

omit hπ in
/-- If `f` is trivial on the stabiliser of `y` in inertia (where `y ^ n = π`), then `f g = f s ^ i`
whenever `g` moves `y` by the `i`-th power of the ratio by which `s` moves it. -/
private lemma map_eq_pow_of_smul_div_eq (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π)
    {P : Type*} [Monoid P] {f : inertiaGroup Γ A →* P}
    (h_stab : stabilizer (inertiaGroup Γ A) y ≤ f.ker) (s g : inertiaGroup Γ A) (i : ℕ)
    (h_eq : (g : Γ) • y / y = ((s : Γ) • y / y) ^ i) : f g = f s ^ i := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  refine (f.eq_iff.mpr (h_stab ?_)).trans (map_pow f s i)
  simp_all [mul_smul, ← inertia_pow_smul_div s.property hn hy, Subgroup.smul_def]

omit hπ in
/-- First part of the tame theorem. Let `k` be a local field (`New.IsLocalGalois Γ k A`), `π` a
uniformiser of `k`, `n` a unit of `A` and `y ^ n = π`. A homomorphism `f` on inertia with open
kernel and `f g ^ n = 1` for all `g` is trivial on the stabiliser of `y` in inertia, so `f g`
depends only on `g y / y`. -/
lemma IsLocalGalois.stabilizer_le_ker_of_pow_eq_one (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) :
    stabilizer (inertiaGroup Γ A) y ≤ f.ker := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  -- The image of `f` has order dividing some `n ^ M`; pass to a root `y₁` with `y₁ ^ n ^ M = y`.
  obtain ⟨M, card_dvd⟩ : ∃ M : ℕ, f.ker.index ∣ n ^ M := by
    have h_finite := quotient_finite_of_isOpen _ hf
    -- Every element of the finite quotient by `f.ker` has order dividing `n`.
    exact IsPGroup.exists_card_dvd_pow fun g ↦ ⟨1, g.ind' (by simp [← mk_pow, hP])⟩
  obtain ⟨y₁, rfl⟩ := exists_pow_nat_eq y (n ^ M)
  rw [← pow_mul] at hy
  have hN : A.valuation ↑(n ^ M * n) = 1 := by aesop
  obtain ⟨y₁_ne, ⟨N_ne⟩⟩ := ne_zero_of_tame_root hN hy
  -- An `r` that fixes `y₁` fixes every `x` in the fixed field of `f.ker`, so by Galois theory it
  -- lies in `f.ker`.
  have deep : stabilizer (inertiaGroup Γ A) y₁ ≤ f.ker :=
    IsLocalGalois.stabilizer_le_ker_of_pow_eq hπ hn f hf hP card_dvd hy
  -- Now let `r` fix `y`; write `r y₁ / y₁ = ξ ^ n` and take `t` in inertia with `t y₁ = ξ y₁`.
  intro r hr
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Ω, ξ ^ n = r • y₁ / y₁ := exists_pow_nat_eq _ n
  have h_pow_eq : (ξ * y₁) ^ (n ^ M * n) = y₁ ^ (n ^ M * n) := by
    simp_all [mul_pow, pow_mul' ξ, div_pow]
  obtain ⟨t, t_ine, ht⟩ := G.exists_inertia_smul_eq_of_pow_eq hπ N_ne.pos hy h_pow_eq
  -- Then `r` and `t ^ n` move `y₁` alike, so `f r = f t ^ n = 1`.
  have same : f r = f (⟨t, t_ine⟩ ^ n) := by
    refine f.eq_iff.mpr (deep ?_)
    -- `t ^ n` multiplies `y₁` by `(t y₁ / y₁) ^ n = ξ ^ n = r y₁ / y₁`, as `r` does.
    have h_ratio : (t ^ n) • y₁ / y₁ = r • y₁ / y₁ := by
      rw [inertia_pow_smul_div t_ine hN hy n, ht, mul_div_cancel_right₀ ξ y₁_ne, hξ]
    simpa [mul_smul, inv_smul_eq_iff] using ((div_left_inj' y₁_ne).mp h_ratio).symm
  rw [MonoidHom.mem_ker, same, map_pow, hP]

omit hπ in
/-- Second part of the tame theorem. Assume `IsLocalGalois Γ k A`: `Γ` is the Galois group of an
algebraically closed field `Ω` of characteristic 0 over `k`, it stabilises the valuation subring
`A`, and `A ∩ k` is a discrete valuation ring with finite residue field. Let `π` be a uniformiser of
`k` for `A`, `n` a natural number that is a unit of `A`, `y ^ n = π`, and `f` a monoid homomorphism
on the inertia group of `A` with open kernel and `f g ^ n = 1` for all `g`. If `s` is in inertia and
`s • y / y` is a primitive `n`-th root of unity, then every value `f g` is a power `f s ^ i`. -/
lemma IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1)
    (s : inertiaGroup Γ A) (hs_prim : IsPrimitiveRoot (s • y / y) n) (g : inertiaGroup Γ A) :
    ∃ i : ℕ, f g = f s ^ i := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  -- `g y / y` is an `n`-th root of unity, hence a power of the primitive one `s y / y`.
  have h_root : ((g : Γ) • y / y) ^ n = 1 := by simp [div_pow, ← smul_pow', hy]
  obtain ⟨i, -, h_pow⟩ := hs_prim.eq_pow_of_pow_eq_one h_root
  exact ⟨i, map_eq_pow_of_smul_div_eq hn hy (stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP) s g i
    h_pow.symm⟩

omit hπ in
/-- Third part of the tame theorem. Assume `IsLocalGalois Γ k A`: `Γ` is the Galois group of an
algebraically closed field `Ω` of characteristic 0 over `k`, it stabilises the valuation subring
`A`, and `A ∩ k` is a discrete valuation ring with finite residue field. Let `π` be a uniformiser of
`k` for `A`, `n` a natural number that is a unit of `A`, `y ^ n = π`, and `f` a monoid homomorphism
on the inertia group of `A` with open kernel and `f g ^ n = 1` for all `g`. If `s` is in inertia and
`φ` is a `q`-Frobenius (it stabilises `A` and `φ • x ≡ x ^ q` modulo the maximal ideal for all
`x ∈ A`), then `φ s φ⁻¹` is in inertia and `f (φ s φ⁻¹) = f s ^ q`. -/
lemma IsLocalGalois.map_conj_eq_pow_of_isFrob (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1)
    (s : inertiaGroup Γ A) {q : ℕ} {φ : Γ} (hφ : IsFrob A q φ) :
    f ⟨φ * s * φ⁻¹, hφ.conj_mem_inertiaGroup s⟩ = f s ^ q := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  refine map_eq_pow_of_smul_div_eq hn hy (stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP) s _ q ?_
  have h_root : ((s : Γ) • y / y) ^ n = 1 := by simp [div_pow, ← smul_pow', hy]
  -- `φ s φ⁻¹ y / y = φ (s y / y)`, and `φ` raises `n`-th roots of unity to the power `q`.
  simp [smul_root_eq_ratio_mul (b := _ • y) s.property hn hy, ← smul_pow', *, mul_smul,
    ← cyclotomicCharMod_eq_iff.mp (hφ.cyclotomicCharMod_eq hn)]

include hn hy in
/-- The tame theorem. Let `k` be a local field (the section instance `IsLocalGalois Γ k A`), `n` be
a unit of `A`, `y ^ n = π` a uniformiser of `k`, and `f` a homomorphism on inertia with open kernel
and `f g ^ n = 1` for all `g`. Then (a) `f` is trivial on the stabiliser of `y`, so `f g` depends
only on `g y / y`; and for `s` in inertia, (b) if `s y / y` is a primitive `n`-th root of unity,
every `f g` is a power of `f s`; (c) if `φ` is a `q`-Frobenius, `φ s φ⁻¹` is in inertia and
`f (φ s φ⁻¹) = f s ^ q`. The three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
`New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
`New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.

Here `hπ`, `hn` and `hy` are the section hypotheses. The theorem treats one `n` at a time and does
not construct the map onto the inverse limit of roots of unity.

This is a finite-level form of the structure of tame inertia (Serre, Local Fields, IV §2), stated
for homomorphisms with open kernel that are killed by `n`. -/
lemma IsLocalGalois.tame_inertia {P : Type*} [Monoid P] (f : inertiaGroup Γ A →* P)
    (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) :
    -- (a)
    stabilizer (inertiaGroup Γ A) y ≤ f.ker ∧
    ∀ s : inertiaGroup Γ A,
      -- (b)
      (IsPrimitiveRoot (s • y / y) n → ∀ g : inertiaGroup Γ A, ∃ i : ℕ, f g = f s ^ i) ∧
      -- (c)
      ∀ (q : ℕ) (φ : Γ), IsFrob A q φ → ∃ h_mem :
      φ * s * φ⁻¹ ∈ inertiaGroup Γ A, f ⟨φ * s * φ⁻¹, h_mem⟩ = f s ^ q :=
  ⟨stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP, fun s ↦
    ⟨exists_map_eq_pow_of_isPrimitiveRoot hπ hn hy f hf hP s, fun _ _ hφ ↦
      ⟨hφ.conj_mem_inertiaGroup s, map_conj_eq_pow_of_isFrob hπ hn hy f hf hP s hφ⟩⟩⟩

end New

/-!
## Weil pairs: products, powers and uniqueness of the degree

`New.Period.IsWeilPair s m` says that `s` in the absolute Galois group of `ℚ_p` acts on the residue
field of `ℚ̄_p` as `x ↦ x ^ (1 / p ^ m)`. The lemmas concern elements `j s`, where `j` is a
homomorphism from a group `Γ` to this Galois group.
-/

/-!
## Inertia and roots of unity of order prime to p

Over `ℚ_p`, inertia fixes the roots of unity of order prime to `p`
(`New.Selmer.apply_eq_self_of_mem_inertiaGroup`). For `f ≠ 0` the natural number `p ^ f - 1` is such
an order: it is nonzero (a `NeZero` instance) and prime to `p` (`New.Selmer.not_dvd_pow_sub_one`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ExistenceTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer characters, power indices and the existence theorem for totally complex fields

This file proves the existence theorem of class field theory for a totally complex number field `K`:
a continuous homomorphism from the finite ideles of `K` to a `T₁` group that is trivial on `Kˣ`
factors through the Artin map. The proof uses Kummer theory when `K` contains the `n`-th roots of
unity; otherwise it passes to a cyclic extension of `K` inside `K(μ_n)` and composes with the norm.

`Γ` is the Galois group of `Ω/K`, where `Ω` is the fixed algebraic closure of `ℚ`.
`New.idelesPowAt S n` is the group of finite ideles that are `n`-th powers at the places of `S`.

* `New.exists_comp_artinMap`: the existence theorem.
* `New.exists_kummer_chars`: Kummer characters, and the ideles killed by those of the `S`-units.
* `New.index_pow_local_le`, `New.index_idelesPowAt_ne_zero_and_le`: bounds on the index of local
  `n`-th powers.
* `New.QZChar.eq_zero_of_unramified_off`, `New.sum_ord_smul_frob_eq_zero`: consequences of the
  product formula for `New.artinMap`.
* `New.OddPart.exists_detecting_points_hom`: finitely many points of `Γ` that detect the characters
  killed by `m` and unramified off `S`.

Notions from other files:
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the topological
  abelianisation of `Γ`.
* `New.QZChar.abelianLift`: the homomorphism that a character χ of Γ induces on Γ^ab, with values in
  ℚ/ℤ written multiplicatively.
* `New.idelesUnitOff S`: the finite ideles whose components at the finite places outside `S` are
  units.
* `New.cyclotomicCharMod`: the cyclotomic character Γ → (ℤ/n)^×; it is trivial iff Γ fixes μ_n.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.NumberField _root_.QuotientGroup _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.QZ _root_.GRHReadable.New.DiscreteUnits _root_.NeZero _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Pi _root_.Fact

attribute [local instance low] Fintype.ofFinite

section Kummer

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ} [NeZero n]
  [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-! ### Kummer theory and the existence theorem -/

/-- Let `Γ`, the Galois group of `Ω/K`, fix the `n`-th roots of unity, and let `ζ` be the root of
unity of order `n` chosen in `New.rootPowHom`. There is an additive map `κ` from the `Γ`-invariant
units of `Ω` to the characters `Γ → ℤ/n` such that (a) `ζ ^ κ x g = g a / a` whenever `a ^ n = x`,
and (b) for `K` totally complex and `S` a finite set of finite places such that `Kˣ` and the ideles
that are units outside `S` generate the finite ideles and that contains the places above `n` (the
three unnamed hypotheses, in this order), an idele whose Artin symbol is killed by `κ u` (short for
`κ (ofBase Γ Ω u)`) for every `S`-unit `u` is a principal idele times an idele that is an `n`-th
power at each place of `S` and a unit elsewhere. The map is `New.kummerChar`. -/
lemma exists_kummer_chars (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) :
    ∃ κ : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants →+
        Z1 (Representation.trivial ℤ Γ (ZMod n)),
      (∀ (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) (a : DiscreteUnits Ω),
        n • a = ↑x → ∀ g : Γ, (rootPowHom Ω n).val ((κ x).val g) = unitsRep g a - a) ∧
      ∀ [IsTotallyComplex K] {S : Set (FinPlace K)}, S.Finite →
        principalIdele.range ⊔ idelesUnitOff S = ⊤ →
        (∀ v : FinPlace K, ↑n ∈ v.asIdeal → v ∈ S) →
        ∀ a : (𝔸f K)ˣ,
          (∀ u : S.unit K,
            abelianLift (ofZModCocycle n (κ (ofBase Γ Ω (Additive.ofMul u.val))))
              (artinMap Γ a) = 1) →
          a ∈ principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S :=
  ⟨kummerChar K h_fix, rootPowHom_kummerChar h_fix, mem_sup_of_kummerChar_artinMap_eq_one h_fix⟩

end Kummer

universe u_1 u_2 u_3

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerLevels
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer cocycles, N-units, split places and the equivariant S-unit theorem

This file prepares the counting of Selmer groups over a number field `K`. Here `G` is the profinite
Galois group of an algebraically closed field `Ω` over `K`, and finite places of `Ω` are valuation
subrings (`ClosurePlace`), and `B N` is the valuation of `N` at `B`. `New.DiscreteUnits Ω` is `Ωˣ`
written additively, and `New.Z1` are the continuous 1-cocycles.

## Main definitions and results

* `New.IsLargeLevel.sUnits`, `New.IsLargeLevel.fixedSUnits`, `New.IsLargeLevel.fixedSUnitsRep`: the
  `N`-units of `Ω`, those fixed by an open normal subgroup `U`, and the latter as a representation
  of `G ⧸ U`.
* `New.selmerZ1`: cocycles with local conditions.
* `New.IsLargeLevel.SplitPlaces`: a family of distinct primes outside `N`, each with a Frobenius
  element in `U`. Here `N` is adapted to `U`: inertia above primes not dividing `N` lies in `U`, and
  the primes dividing `N` generate the class groups of the number fields between `K` and the fixed
  field of `U`.
* `New.IsLargeLevel.dirichlet_fixedSUnits`: for an open normal subgroup `Q` of `G`, the `N`-units of
  the fixed field of `Q`, times `ℤ`, form a finitely generated group of rank at most the number of
  places of that field above `N` and infinity, and have linearly independent equivariant additive
  maps to `ℝ` indexed by these places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.IsPlaceOver`: the valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.IsFrob`: for a given q, σ stabilises A and σx ≡ x^q modulo the maximal ideal of A for every x
  in A.
* `New.inertiaAbove`: for a set S of primes of K, the union of the inertia groups in Gal(Ω/K) of all
  valuation subrings of Ω over a prime in S.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

namespace New

variable {G K R X : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
  (m N : ℕ) [NeZero m] [MulAction G X]
  (I : Set G) {M : DiscreteModule R G} (x : Z1 M.ρ) (V : DiscreteModule R Gal(Ω/K)) {v : FinPlace K}
  {B : ClosurePlace} (U : OpenNormalSubgroup G)

open _root_.NeZero _root_.NumberField _root_.Pointwise _root_.MulSemiringAction _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.QuotientGroup

/-! ### Inertia, places above `N` and cocycles -/

/-! ### Selmer cocycles, `N`-units and split places -/

namespace IsLargeLevel

variable {m N I U} {ι : Type} (s : SplitPlaces m N I U ι)

/-! ### `N`-units of `K` and split primes -/

/-- An element `x` of `Kˣ`, sent to `Ωˣ` by `DiscreteUnits.ofBase`, is an `N`-unit of `Ω` exactly
when it is an `S`-unit of `K` (`Set.unit`) for `S` the set of primes that divide `N`, that is, a
unit at every prime of `K` that does not divide `N`. -/
lemma ofBase_mem_sUnits {N : ℕ} {x : Kˣ} :
    (DiscreteUnits.ofBase G Ω (Additive.ofMul x)).val ∈ sUnits N ↔
      x ∈ unit {w : FinPlace K | ↑N ∈ w.asIdeal} K := by
  -- For `B` over `w`, the condition on `x` at `B` is the condition on `x` at `w`.
  have h_same {B : ClosurePlace} {w : FinPlace K} (hB : IsPlaceOver B w) :
      (B N = 1 → valuationVia K B x = 1) ↔ (↑N ∉ w.asIdeal → w.valuation K x = 1) :=
    hB.valuation_natCast_eq_one_iff.imp hB.valuationVia_eq_one_iff
  change (∀ B : ClosurePlace, B N = 1 → valuationVia K B x = 1) ↔ _
  refine ⟨fun h (w : FinPlace K) ↦ (h_same w.isPlaceOver_placeOver).1 (h _),
    fun h B hN ↦ by_contra fun hx ↦ ?_⟩
  -- If `x` is not a unit at `B`, then `B` is not trivial on `K`, so it lies over some prime `w`.
  obtain ⟨w, hB⟩ := exists_isPlaceOver_of_val_ne_one K (A := B) (by simp) hx
  exact hx ((h_same hB).2 (h w) hN)

end IsLargeLevel

end New

/-!
## Places above N and infinity and the equivariant unit theorem

For an open normal subgroup `Q` of `G`, `New.IsLargeLevel.fixedSUnits N Q` is the group of `N`-units
of `Ω` fixed by `Q`, written additively, with its action of `G ⧸ Q`. The unit theorem is stated for
its product with `ℤ`: this summand shifts all the logarithms at infinity at once and makes up for
the `- 1` in Dirichlet's rank.
-/

section EquivariantUnits

open _root_.Quot _root_.NumberField _root_.Pointwise _root_.MulAction _root_.NumberField.InfinitePlace _root_.Units _root_.NumberField.Units _root_.GRHReadable.Matrix _root_.Matrix _root_.NeZero _root_.GRHReadable.Function _root_.Function _root_.Module _root_.Matrix.Module _root_.LinearMap _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

namespace New

variable (G : Type)
  {K : Type} [Group G] [TopologicalSpace G] [Field K] [NumberField K] (N : ℕ) [NeZero N]

/-- If an abelian group `B` is the image of a finitely generated one `A`, the rank of `B × ℤ` is
at most that of `A` plus one. -/
lemma finrank_prod_int_le_of_surjective {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] {f : A →ₗ[ℤ] B} (hf : Surjective f) :
    finrank ℤ (B × ℤ) ≤ finrank ℤ A + 1 := by
  refine finrank_le_of_rank_le ?_
  calc Module.rank ℤ (B × ℤ)
    _ ≤ Module.rank ℤ A + Module.rank ℤ ℤ := by
      grw [rank_eq_of_surjective fst_surjective, ker_fst, rank_range_le,
        rank_le_of_surjective _ hf]
    _ = (finrank ℤ A + 1 : ℕ) := by simp

/-- Let `M` give, for each place in `S` or at infinity, a function on pairs of an `S`-unit `u` and
an integer `n`: at `v ∈ S` it vanishes exactly when `u` is a unit at `v`, and at an infinite place
`w` it is `log |u|_w + n`. These functions are linearly independent over ℝ. For logarithms at all
places this is the nonvanishing of the `S`-regulator. -/
lemma linearIndependent_sUnit_log {S : Set (FinPlace K)} [Fintype S]
    {M : S ⊕ InfinitePlace K → S.unit K × ℤ → ℝ}
    (h_fin : ∀ (v : S) (u : S.unit K × ℤ), M (Sum.inl v) u = 0 ↔ v.val.valuation K u.1.val = 1)
    (h_inf : ∀ (w : InfinitePlace K) (u : S.unit K × ℤ),
      M (Sum.inr w) u = Real.log (w u.1.val) + u.2) :
    LinearIndependent ℝ M := by
  classical
  -- It is enough to find one pair for each place such that the matrix of values is invertible. At
  -- `v ∈ S` take an `S`-unit of valuation `exp h` at `v` and one elsewhere in `S`; at infinity,
  -- `(1, 1)` and the fundamental units. The matrix is block triangular.
  obtain ⟨h, h_ne, h_principal⟩ : ∃ h ≠ (0 : ℕ), ∀ d : S → ℤ, ∃ x : S.unit K, ∀ v : S,
      (v : FinPlace K).valuation K ((x : Kˣ) : K) = WithZero.exp (h * d v) :=
    exists_valuation_eq_exp_mul S.toFinite
  choose y hy using h_principal
  let η : {w // w ≠ dirichletUnitTheorem.w₀} ≃ Fin (Units.rank K) := (equivFinRank K).symm
  let atInfinite (w : InfinitePlace K) : S.unit K × ℤ :=
    if hw : w = dirichletUnitTheorem.w₀ then (1, 1) else
      (⟨.mk0 _ (coe_ne_zero (fundSystem K (η ⟨w, hw⟩))),
        by simp [notMem_of_isUnit, unit, Subgroup.copy]⟩, 0)
  let pair : S ⊕ InfinitePlace K → S.unit K × ℤ :=
    Sum.elim (fun v ↦ (y (Pi.single v 1), 0)) atInfinite
  let A : Matrix (S ⊕ InfinitePlace K) (S ⊕ InfinitePlace K) ℝ := of fun i j ↦ M j (pair i)
  refine .of_comp (funLeft ℝ ℝ pair) (linearIndependent_cols_of_det_ne_zero (A := A) ?_)
  -- Units of `𝓞 K` have valuation one at every finite place, so `M` vanishes on them at `v ∈ S`.
  have h_lower : A.toBlocks₂₁ = 0 := by
    ext w v
    show M (Sum.inl v) (atInfinite w) = 0
    by_cases hw : w = dirichletUnitTheorem.w₀ <;> simp [h_fin, atInfinite, hw, notMem_of_isUnit]
  -- The block of the places in `S` is diagonal, with nonzero diagonal as `h ≠ 0`.
  have h_finite : A.toBlocks₁₁.det ≠ 0 := det_ne_zero_of_sum_col_lt_diag fun v ↦ by
    -- the entries off the diagonal vanish
    rw [Finset.sum_eq_zero (by simp +contextual [A, pair, toBlocks₁₁, h_fin, hy])]
    simp [A, pair, toBlocks₁₁, h_fin, hy, h_ne]
  -- The block of the infinite places, with column `w` scaled by `w.mult`, is the matrix whose
  -- determinant is `[K : ℚ]` times the regulator, up to sign.
  have h_reg : finrank ℚ K * regulator K =
      |(of fun i (w : InfinitePlace K) ↦ (w.mult : ℝ) * A.toBlocks₂₂ i w).det| := by
    convert finrank_mul_regulator_eq_det K _ η using 3
    ext i w
    by_cases hi : i = dirichletUnitTheorem.w₀ <;> simp [A, pair, atInfinite, toBlocks₂₂, h_inf, hi]
  have h_infinite : A.toBlocks₂₂.det ≠ 0 := fun h_zero ↦ by
    simp [det_mul_row, h_zero, regulator_ne_zero, finrank_pos.ne'] at h_reg
  rw [← A.fromBlocks_toBlocks, h_lower, det_fromBlocks_zero₂₁]
  exact mul_ne_zero h_finite h_infinite

variable [Algebra K Ω] [MulSemiringAction G Ω] [IsProGalois G K Ω]

/-- Let the profinite group `G` act on `Ω` as the Galois group of `Ω` over the number field `K`,
let `N ≠ 0`, and let the valuation subring `A v` of `Ω` lie over `v` for each prime `v` of `K`.
Lift each prime `v` dividing `N` to `A v`, and each infinite place of `K` to a chosen infinite
place of `Ω` over it. The lifts lie in `PlaceAboveLevel N`: the valuation subrings of `Ω` in which
`N` has valuation below one, together with the infinite places of `Ω`. Then sending a place of `K`
above `N` or infinity to the orbit of its lift is a bijection onto the `G`-orbits of
`PlaceAboveLevel N`. -/
lemma PlaceAboveLevel.bijective_orbits (G : Type) {K : Type} [Group G] [TopologicalSpace G]
    [Field K] [NumberField K] (N : ℕ) [NeZero N] [Algebra K Ω] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] {A : FinPlace K → ClosurePlace}
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v) :
    let liftFinite (v : {v : FinPlace K | (N : 𝓞 K) ∈ v.asIdeal}) :
        {B : ClosurePlace // B.valuation N < 1} :=
      ⟨A v, (hA v).valuation_natCast_lt_one_iff.mpr v.property⟩
    let liftInfinite : InfinitePlace K → InfinitePlace Ω := surjInv comap_surjective
    Bijective
      (Quotient.mk (orbitRel G (PlaceAboveLevel N)) ∘ Sum.map liftFinite liftInfinite) := by
  intro liftFinite liftInfinite
  have comap_lift (w : InfinitePlace K) : (liftInfinite w).comap (algebraMap K Ω) = w :=
    surjInv_eq comap_surjective w
  constructor
  · -- Injectivity: two places of `Ω` in one orbit lie over the same place of `K`.
    rintro (v | v) (w | w) h_eq
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      have h_smul : g • A w = A v := congrArg Subtype.val (Sum.inl.inj hg)
      have h_over : IsPlaceOver (A v) (w : FinPlace K) := by
        rw [← h_smul]
        exact (hA w).smul g
      exact congrArg Sum.inl (Subtype.ext ((hA v).unique h_over))
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      cases hg
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      cases hg
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      have h_smul : MulSemiringAction.toAlgEquiv K Ω g • liftInfinite w = liftInfinite v :=
        Sum.inr.inj hg
      have h_under :
          (liftInfinite w).comap (algebraMap K Ω) = (liftInfinite v).comap (algebraMap K Ω) :=
        InfinitePlace.mem_orbit_iff.1 ⟨MulSemiringAction.toAlgEquiv K Ω g, h_smul⟩
      rw [comap_lift, comap_lift] at h_under
      rw [h_under]
  · -- Surjectivity: `G` is transitive on the places of `Ω` over a given place of `K`.
    rintro ⟨⟨B, hB⟩ | u⟩
    · obtain ⟨v, hv⟩ : ∃ v : FinPlace K, IsPlaceOver B v :=
        exists_isPlaceOver_of_val_ne_one K out hB.ne
      obtain ⟨g, hg⟩ : ∃ g : G, g • B = A v := hv.exists_smul G (hA v)
      exact ⟨.inl ⟨v, hv.valuation_natCast_lt_one_iff.1 hB⟩,
        sound ⟨g, congrArg Sum.inl (Subtype.ext hg)⟩⟩
    · let w : InfinitePlace K := u.comap (algebraMap K Ω)
      obtain ⟨g, hg⟩ : ∃ g : G, MulSemiringAction.toAlgAut G K Ω g • u = liftInfinite w :=
        (toAlgAut_surjective G).exists.1 (mem_orbit_iff.2 (comap_lift w).symm)
      exact ⟨.inr w, sound ⟨g, congrArg Sum.inr hg⟩⟩

omit [NeZero N] in
/-- For an open normal subgroup `Q`, the units of the fixed field `F` of `Q` away from the primes
dividing `N` map onto the `N`-units of `Ω` fixed by `Q`, by the inclusion of `Fˣ` in `Ωˣ`. -/
lemma exists_surjective_sUnit_to_fixedSUnits (Q : OpenNormalSubgroup G) :
    let F : IntermediateField K Ω := fixedFieldOf Q.1.1
    let S : Set (FinPlace F) := {v : FinPlace F | ↑N ∈ v.asIdeal}
    ∃ ε : Additive (S.unit F) →+ IsLargeLevel.fixedSUnits N Q,
      Surjective ε ∧ ∀ x : Additive (S.unit F),
        (ε x).1 = (DiscreteUnits.ofBase Q.1.1 Ω (.ofMul x.toMul.1)).1 := by
  intro F S
  -- An `S`-unit of `F` is an `N`-unit of `Ω` fixed by `Q`.
  let ε : Additive (S.unit F) →+ IsLargeLevel.fixedSUnits N Q :=
    .mk' (fun x ↦ ⟨(DiscreteUnits.ofBase Q.1.1 Ω (.ofMul x.toMul.1)).1,
        IsLargeLevel.ofBase_mem_sUnits.2 x.toMul.2, Subtype.prop _⟩) fun x y ↦ Subtype.ext (by simp)
  refine ⟨ε, fun ⟨y, y_unit, y_fix⟩ ↦ ?_, fun x ↦ rfl⟩
  -- Conversely, a unit of `Ω` fixed by `Q` comes from some `x : Fˣ`, which is then an `S`-unit.
  obtain ⟨x, hx⟩ := (DiscreteUnits.ofBase_bijective Q.1.1 (K := F)).surjective ⟨y, y_fix⟩
  obtain rfl : (DiscreteUnits.ofBase Q.1.1 Ω x).1 = y := congrArg Subtype.val hx
  exact ⟨.ofMul ⟨x.toMul, IsLargeLevel.ofBase_mem_sUnits.1 y_unit⟩, rfl⟩

include K

/-- The order, normalised on `K`, of `g⁻¹ y` at a place `B` above `N` is the order of `y` at
`g • B`. -/
lemma ordRat_inv_smul {B : ValuationSubring Ω} (hB : B.valuation N < 1) (g : G)
    (y : DiscreteUnits Ω) : ordRat K B (unitsRep g⁻¹ y) = ordRat K (g • B) y := by
  obtain ⟨v, hv⟩ := exists_isPlaceOver_of_val_ne_one K out hB.ne
  simp [← hv.ordRat_smul g]

/-- Dirichlet's theorem for the group `E = fixedSUnits N Q` of `N`-units of the fixed field of `Q`,
with the action of `G ⧸ Q` (`fixedSUnitsRep`). Let `X` be the set of `Q`-orbits of
`PlaceAboveLevel N`, the places of `Ω` above `N` and infinity. Then `E` is finitely generated, and
there are additive maps `Λ z` from `E × ℤ` to `ℝ`, for `z : X`, such that (a) `G ⧸ Q`, acting
trivially on `ℤ`, permutes the `Λ z` as it permutes the `z`, and (b) the `Λ z` are linearly
independent over `ℝ`. Moreover (c) the rank of `E × ℤ` is at most `#X`. -/
lemma IsLargeLevel.dirichlet_fixedSUnits (Q : OpenNormalSubgroup G) :
    let X := orbitRel.Quotient Q.toOpenSubgroup.toSubgroup (PlaceAboveLevel N)
    Module.Finite ℤ (fixedSUnits N Q) ∧
    ∃ Λ : X → fixedSUnits N Q × ℤ →ₗ[ℤ] ℝ,
      -- (a)
      (∀ (g : G ⧸ Q.toOpenSubgroup.toSubgroup) (z : X) (y : fixedSUnits N Q × ℤ),
        Λ z
            ((fixedSUnitsRep N Q).prod
              (Representation.trivial ℤ (G ⧸ Q.toOpenSubgroup.toSubgroup) ℤ) g⁻¹ y) =
          Λ (g • z) y) ∧
      -- (b)
      LinearIndependent ℝ Λ ∧
      -- (c)
      finrank ℤ (fixedSUnits N Q × ℤ) ≤ Nat.card X := by
  intro X
  -- The orbits `X` are the places of the fixed field `F` of `Q` above `N` and infinity.
  let F : IntermediateField K Ω := fixedFieldOf Q.1.1
  let S : Set (FinPlace F) := {v : FinPlace F | ↑N ∈ v.1}
  have : Fintype S := (finite_natCast_mem N).fintype
  let e : S ⊕ InfinitePlace F ≃ X :=
    .ofBijective _ (PlaceAboveLevel.bijective_orbits _ N FinPlace.isPlaceOver_placeOver)
  -- `fixedSUnits N Q` is the image of the `S`-units of `F`, to which Dirichlet's theorem applies.
  obtain ⟨S_units_finite, rank_eq⟩ : Module.Finite ℤ (Additive (S.unit F)) ∧
      finrank ℤ (Additive (S.unit F)) + 1 = S.ncard + Fintype.card (InfinitePlace F) :=
    SUnit.dirichlet_unit_theorem S.toFinite
  obtain ⟨ε, ε_onto, hε⟩ := exists_surjective_sUnit_to_fixedSUnits G (K := K) N Q
  let ε' : S.unit F × ℤ → fixedSUnits N Q × ℤ := fun u ↦ (ε (.ofMul u.1), u.2)
  -- The order of `y` at a finite place, `log |y|_w + n` at an infinite one; both are equivariant.
  let lg (y : DiscreteUnits Ω) (n : ℤ) : PlaceAboveLevel N → ℝ :=
    Sum.elim (fun B ↦ ordRat K B.1 y) fun w ↦ (w y.toMul.1).log + n
  have lg_smul (g : G) (y : DiscreteUnits Ω) (n : ℤ) :
      ∀ z : PlaceAboveLevel N, lg (unitsRep g⁻¹ y) n z = lg y n (g • z)
    | .inl B => congrArg Rat.cast (ordRat_inv_smul G N B.2 g y)
    | .inr _ => rfl
  have lg_orbit (y : fixedSUnits N Q) (n : ℤ) (z z' : PlaceAboveLevel N) :
      orbitRel Q.1.1 _ z z' → lg y n z = lg y n z' := by
    rintro ⟨g, rfl⟩
    have h_fix : unitsRep (g : G)⁻¹ (y : DiscreteUnits Ω) = y := y.2.2 g⁻¹
    exact (lg_smul g y n z').symm.trans (by rw [h_fix])
  let Λ (x : X) : fixedSUnits N Q × ℤ →+ ℝ :=
    -- Both branches of `lg` are additive in `(y, n)`.
    .mk' (fun y ↦ x.liftOn (lg y.1 y.2) (lg_orbit y.1 y.2)) <| by
      obtain ⟨_ | _⟩ := x <;> simp [lg, Real.log_mul, add_add_add_comm]
  -- Read through `e` and `ε'`, the `Λ x` are as in `linearIndependent_sUnit_log`.
  have Λ_fin (v : S) (u : S.unit F × ℤ) :
      Λ (e (.inl v)) (ε' u) = 0 ↔ v.1.valuation F u.1.1 = 1 := by
    change (ordRat K (placeOver v.1) (ε (.ofMul u.1)).1 : ℝ) = 0 ↔ _
    rw [hε, Rat.cast_eq_zero, v.1.isPlaceOver_placeOver.isPlaceOver_below.ordRat_eq_zero_iff]
    exact v.1.isPlaceOver_placeOver.valuationVia_eq_one_iff
  have Λ_inf (w : InfinitePlace F) (u : S.unit F × ℤ) :
      Λ (e (.inr w)) (ε' u) = (w u.1.1).log + u.2 := by
    change Real.log (surjInv comap_surjective w (ε (.ofMul u.1)).1.toMul.1) + u.2 = _
    rw [hε]
    change Real.log ((surjInv comap_surjective w).comap (algebraMap F Ω) u.1.1) + u.2 = _
    rw [surjInv_eq comap_surjective w]
  have h_indep : LinearIndependent ℝ fun z u ↦ Λ (e z) (ε' u) :=
    linearIndependent_sUnit_log Λ_fin Λ_inf
  refine ⟨.of_surjective ε.toIntLinearMap ε_onto, fun x ↦ (Λ x).toIntLinearMap, ?_, ?_, ?_⟩
  · rintro ⟨g⟩ ⟨z⟩ y
    exact lg_smul g y.1 y.2 z
  · exact (linearIndependent_equiv e).1 (.of_comp (pi fun u ↦ applyₗ' ℝ (ε' u)) h_indep)
  · -- The summand `ℤ` makes up for the `- 1` in Dirichlet's rank.
    rw [← Nat.card_congr e]
    calc finrank ℤ (fixedSUnits N Q × ℤ)
      _ ≤ finrank ℤ (Additive (S.unit F)) + 1 :=
        finrank_prod_int_le_of_surjective (f := ε.toIntLinearMap) ε_onto
      _ = Nat.card (S ⊕ InfinitePlace F) := by simp [rank_eq]

end New

end EquivariantUnits

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteModule.trivialisedCocycles end GRHReadable.New.DiscreteModule.trivialisedCocycles
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Trivialised cocycles and power residue relations at split primes

Let `G` act on a discrete module `V`. A trivialised cocycle is a pair `(f, z)` of a continuous map
`z : G → V` vanishing on `I` and a map `f : X → V` with `g • f x = f (g • x) + z g`; when `X` is
nonempty, `z` is then a cocycle. At split primes off `N`, the values of such cocycles on tame
generators `γ i` of inertia satisfy linear relations.

## Main definitions and results

* `New.DiscreteModule.trivialisedCocycles`: pairs `(f, z)` of a continuous `z : G → V` vanishing on
  `I` and `f : X → V` with `g • f x = f (g • x) + z g`; so `z` is the coboundary of `f x` on the
  stabiliser of `x`.
* `New.DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps`,
  `New.DiscreteModule.trivialisedCocycles.corestrict_mem`: such pairs are built from data at one
  point per orbit, and by corestriction.
* `New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact`: the bound `(#V) ^ k` for
  the number of such pairs (`New.DiscreteModule.HasFewCocycles`) passes from the ends of a short
  exact sequence to the middle term.
* `New.IsLargeLevel.SplitPlaces.exists_powerResidueSymbols` (as one conjunction,
  `power_residue_reciprocity`): the `m`-th power residue symbols of the `N`-units of the field of
  `U` give linear relations among these values when `V` is trivial on `U`. If the field of `U` is
  totally complex, solutions of the relations give such cocycles.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of `G`; `New.DiscreteModule.restrictTo` restricts the action to a subgroup.
* `New.Z1`: the `R`-module of continuous 1-cocycles of `ρ`, that is, of continuous maps
  `f : G → M` with `f (g * h) = f g + ρ g (f h)`.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`. The subgroup `U` fixes the `m`-th roots of
  unity, and `m` divides `N`.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U; `fixedSUnitsRep` is the
  action of G / U on them.
* `New.IsTameGeneratorFor`: γ lies in the inertia group of A, and γy/y is the root of unity
  `New.rootPowHom Ω m 1` for some m-th root y of some uniformiser π of K for A.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

/-! ## Cocycles trivialised at places and corestriction -/

section TrivialisedCocycles

open _root_.GRHReadable.Function _root_.Function _root_.QuotientGroup _root_.MulAction _root_.Quotient _root_.QuotientGroup.Quotient _root_.MulAction.Quotient _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.GRHReadable.AddSubgroup _root_.AddSubgroup

namespace New.DiscreteModule

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (X : Type) [MulAction G X]
  (I : Set G) (V : DiscreteModule R G) {A B C : DiscreteModule R G} {ι : A.Hom B} {π : B.Hom C}

variable {X I V} in
/-- Membership in `New.DiscreteModule.trivialisedCocycles`, written out. -/
lemma mem_trivialisedCocycles {f : X → V} {z : G → V} :
    (f, z) ∈ V.trivialisedCocycles X I ↔
      Continuous z ∧ (∀ (g : G) (x : X), V.ρ g (f x) = f (g • x) + z g) ∧ ∀ g ∈ I, z g = 0 :=
  Iff.rfl

namespace trivialisedCocycles

variable {X I V} {k : ℕ}

/-- If `X` is nonempty, the second component `z` of a trivialised cocycle `(f, z)` is a continuous
1-cocycle. -/
lemma snd_mem_Z1 [Nonempty X] {p : (X → V) × (G → V)} (hp : p ∈ V.trivialisedCocycles X I) :
    p.2 ∈ Z1 V.ρ := by
  obtain ⟨f, z⟩ := p
  obtain ⟨h_cont, h_triv, -⟩ :
      Continuous z ∧ (∀ (g : G) (x : X), V.ρ g (f x) = f (g • x) + z g) ∧ ∀ g ∈ I, z g = 0 :=
    mem_trivialisedCocycles.mp hp
  show Continuous z ∧ ∀ g k : G, z (g * k) = z g + V.ρ g (z k)
  refine ⟨h_cont, fun g k ↦ ?_⟩
  -- Compute the action of `g * k` on the trivialisation at any point `y` in two ways.
  obtain ⟨y⟩ : Nonempty X := inferInstance
  have h_two_ways : f ((g * k) • y) + z (g * k) = f ((g * k) • y) + (z g + V.ρ g (z k)) := by
    rw [← h_triv, map_mul, Module.End.mul_apply, h_triv, map_add, h_triv, mul_smul, add_assoc]
  exact add_left_cancel h_two_ways

/-- Let the points `x i` represent the orbits of `G` on `X`, and let `z` be a cocycle that vanishes
on `I`. If `m i` trivialises `z` on the stabiliser of `x i` for each `i`, then `z` has a
trivialisation `f` on all of `X` with `f (x i) = m i`. -/
lemma exists_mem_of_orbit_reps {κ : Sort*} {x : κ → X}
    (hx : Bijective (Quotient.mk (orbitRel G X) ∘ x)) {z : G → V} (hz : z ∈ Z1 V.ρ)
    (hI : ∀ g ∈ I, z g = 0) (m : κ → V)
    (h_stab : ∀ (i : κ) (g : G), g • x i = x i → z g = V.ρ g (m i) - m i) :
    ∃ f : X → V, (f, z) ∈ V.trivialisedCocycles X I ∧ ∀ i : κ, f (x i) = m i := by
  -- Write each point as `y = s y • x (i y)` and transport: `f y = s y • m (i y) - z (s y)`.
  obtain ⟨hz_cont, hz_cocycle⟩ : Continuous z ∧ ∀ g h : G, z (g * h) = z g + V.ρ g (z h) := hz
  have index_unique (i j : κ) (g : G) (hg : g • x j = x i) : i = j := hx.injective (sound ⟨g, hg⟩)
  have exists_rep (y : X) : ∃ i : κ, ∃ g : G, g • x i = y :=
    (hx.surjective ⟦y⟧).imp fun i hi ↦ Quotient.exact hi.symm
  -- The value `a • m j - z a` depends only on the point `a • x j`.
  have h_well (j : κ) (a b : G) (hab : a • x j = b • x j) :
      V.ρ a (m j) - z a = V.ρ b (m j) - z b := by
    have h_fixes : (b⁻¹ * a) • x j = x j := by rw [mul_smul, hab, inv_smul_smul]
    have h_cocycle : z a = z b + V.ρ b (z (b⁻¹ * a)) := by rw [← hz_cocycle, mul_inv_cancel_left]
    rw [h_cocycle, h_stab j _ h_fixes, map_sub, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel_left]
    abel
  obtain ⟨i, s, hs⟩ : ∃ (i : X → κ) (s : X → G), ∀ y : X, s y • x (i y) = y := by
    simpa only [Classical.skolem] using exists_rep
  refine ⟨fun y ↦ V.ρ (s y) (m (i y)) - z (s y),
    mem_trivialisedCocycles.mpr ⟨hz_cont, fun g y ↦ ?_, hI⟩, fun j ↦ ?_⟩
  · have h_point : (g * s y) • x (i y) = g • y := by rw [mul_smul, hs]
    have h_index : i (g • y) = i y := index_unique _ _ ((s (g • y))⁻¹ * (g * s y)) <| by
      rw [mul_smul, h_point, inv_smul_eq_iff, hs]
    have h_same_point : s (g • y) • x (i y) = (g * s y) • x (i y) := by rw [h_point, ← h_index, hs]
    have h_value : V.ρ (s (g • y)) (m (i y)) - z (s (g • y)) =
        V.ρ (g * s y) (m (i y)) - z (g * s y) := h_well (i y) _ _ h_same_point
    simp only [h_index, h_value, hz_cocycle, map_mul, map_sub, Module.End.mul_apply]
    abel
  · have h_index : j = i (x j) := index_unique _ _ (s (x j)) (hs _)
    have h_fix : s (x j) • x j = x j := by simpa only [← h_index] using hs (x j)
    simp only [← h_index, h_stab j _ h_fix, sub_sub_cancel]

/-- Corestriction. Let `P` be an open subgroup of finite index that contains `I`, let `I` be
stable under conjugation, and let `(f, c)` be a trivialised cocycle for `P` and `I`.
With `s x = x.out` the chosen representative of the coset `x ∈ G / P`, the pair of
`y ↦ ∑ x, s x • f ((s x)⁻¹ • y)` and `g ↦ ∑ x, s x • c ((s x)⁻¹ * g * s (g⁻¹ • x))`
is a trivialised cocycle for `G` and `I`. -/
lemma corestrict_mem [IsTopologicalGroup G] (P : OpenSubgroup G) [Fintype (G ⧸ P.toSubgroup)]
    (hI : ∀ g ∈ I, g ∈ P ∧ ∀ s : G, s⁻¹ * g * s ∈ I)
    {f : X → V} {c : P.toSubgroup → V}
    (h_mem : (f, c) ∈ (V.restrictTo P).trivialisedCocycles X (Subtype.val ⁻¹' I)) :
    (fun y : X ↦ ∑ x : G ⧸ P.toSubgroup, V.ρ x.out (f (x.out⁻¹ • y)),
      fun g : G ↦ ∑ x : G ⧸ P.toSubgroup, V.ρ x.out
        (c ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩)) ∈
      V.trivialisedCocycles X I := by
  obtain ⟨h_cont, h_triv, h_zero⟩ :
      Continuous c ∧
        (∀ (u : P.toSubgroup) (y : X), (V.restrictTo P).ρ u (f y) = f (u • y) + c u) ∧
        ∀ u ∈ Subtype.val ⁻¹' I, c u = 0 :=
    mem_trivialisedCocycles.mp h_mem
  have hI_le (g : G) (hg : g ∈ I) : g ∈ P := (hI g hg).left
  have hI_conj (g : G) (hg : g ∈ I) (s : G) : s⁻¹ * g * s ∈ I := (hI g hg).right s
  refine mem_trivialisedCocycles.mpr ⟨?_, fun g y ↦ ?_, fun g hg ↦ ?_⟩
  · fun_prop
  · -- Match the term of the coset `g⁻¹ • x` on the left with the term of `x` on the right.
    simp only [map_sum, ← Finset.sum_add_distrib]
    refine (Fintype.sum_equiv (toPerm g⁻¹) _ _ fun x ↦ ?_).symm
    -- The trivialisation of `c` for `u = (s x)⁻¹ * g * s (g⁻¹ • x)` in `P`, moved by `s x`.
    have h_term : V.ρ (x.out⁻¹ * g * (g⁻¹ • x).out) (f ((g⁻¹ • x).out⁻¹ • y)) =
        f (x.out⁻¹ • g • y) +
          c ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩ := by
      have h_point : (x.out⁻¹ * g * (g⁻¹ • x).out) • (g⁻¹ • x).out⁻¹ • y = x.out⁻¹ • g • y := by
        simp [mul_smul]
      rw [← h_point]
      exact h_triv ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩
        ((g⁻¹ • x).out⁻¹ • y)
    rw [← map_add, ← h_term, ← Module.End.mul_apply, ← map_mul, mul_assoc,
      mul_inv_cancel_left, map_mul, Module.End.mul_apply, toPerm_apply]
  · -- All conjugates of `g` lie in `I`, hence in `P`: `g` fixes every coset and each term is `0`.
    have h_fix (x : G ⧸ P.toSubgroup) : g⁻¹ • x = x := by
      induction x using QuotientGroup.induction_on with
      | H s => simpa [QuotientGroup.eq] using hI_le _ (hI_conj g hg s)
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h_mem_I : x.out⁻¹ * g * (g⁻¹ • x).out ∈ I := by
      simpa [h_fix] using hI_conj g hg x.out
    have h_value :
        c ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩ = 0 :=
      h_zero _ h_mem_I
    rw [h_value, map_zero]

end trivialisedCocycles

end New.DiscreteModule

end TrivialisedCocycles

/-!
## Power residue relations among values on inertia at split primes

Fix primes `s.v i` off `N` with places `s.valuationSubring i` of `Ω`, Frobenii `s.φ i` in the open
normal subgroup `U` of `G = Gal(Ω/K)`, and tame generators `γ i` of inertia at
`s.valuationSubring i`. We describe the values `z (γ i)` of cocycles `z` that are trivialised above
`N` and infinity and vanish on the inertia `I` at all other primes off `N`.

`New.DiscreteUnits Ω` is `Ωˣ` written additively (as the discrete module `unitsModule G`;
`(unitsModule G).H0` is its `G`-invariants, and `ofBase` maps the units of the fixed field onto
them), so `m • r = y` means `r ^ m = y`, `unitsRep g r - r` is `g r / r`, and `New.rootPowHom Ω m a`
is `ζ ^ a` for a fixed primitive `m`-th root of unity `ζ`, and `cyclotomicCharMod Ω m g` is the
`c : ZMod m` with `g ζ = ζ ^ c`.
-/

namespace New

variable {G K R : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {m N : ℕ} [NeZero m]
  {ι : Type} {U : OpenNormalSubgroup G} {A : ClosurePlace} {v : FinPlace K}
  {V : DiscreteModule R G} [Module (ZMod m) V]
  {I : Set G} (s : IsLargeLevel.SplitPlaces m N I U ι)

open _root_.NumberField _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.New.DiscreteModule.trivialisedCocycles _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.DiscreteUnits _root_.NeZero _root_.GRHReadable.Subgroup _root_.Subgroup _root_.QuotientGroup _root_.NumberField.InfinitePlace _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.ZModModule

attribute [local instance low] Fintype.ofFinite

omit [IsProGalois G K Ω] in
/-- Let `G` act on `Ω` as the Galois group of `Ω` over a field `L`. An element `g` of `G` that fixes
an infinite place `u` of `Ω` is `1` or a complex conjugation. -/
lemma eq_one_or_isComplexConj {L : Type} [Field L] [Algebra L Ω] [hG : IsProGalois G L Ω]
    {g : G} {u : InfinitePlace Ω} (h_smul : MulSemiringAction.toAlgAut G ℚ Ω g • u = u) :
    g = 1 ∨ IsComplexConj g := by
  -- `g` fixes the embedding that defines `u`, or conjugates it
  have h_stab : MulSemiringAction.toAlgAut G ℚ Ω g ∈
      MulAction.stabilizer Gal(Ω/ℚ) (InfinitePlace.mk u.embedding) := by
    rwa [MulAction.mem_stabilizer_iff, u.mk_embedding]
  obtain h_fix | h_conj := (mem_stabilizer_mk_iff u.embedding _).mp h_stab
  · -- `g` acts trivially on `Ω`, and the action is faithful
    exact .inl (hG.faithful.eq_of_smul_eq_smul (by simpa [AlgEquiv.ext_iff] using h_fix))
  · exact .inr ⟨u.embedding, h_conj.eq⟩

/-- Let `A` lie over a prime `v` not dividing `m`, and let `γ` in the inertia group of `A` move an
`m`-th root of a uniformiser by the primitive root `ζ`. A locally constant map `f` to a group
killed by `m` that is additive on inertia takes there only multiples of `f γ`. -/
lemma IsTameGeneratorFor.exists_apply_eq_nsmul (h : IsPlaceOver A v) (hm : ↑m ∉ v.asIdeal) {γ τ : G}
    (hγ : IsTameGeneratorFor m A γ) (hτ : τ ∈ inertiaGroup G A) {V : Type*} [AddCommGroup V]
    [Module (ZMod m) V] (f : G → V) (hf : IsLocallyConstant f)
    (h_add : ∀ g ∈ inertiaGroup G A, ∀ k ∈ inertiaGroup G A, f (g * k) = f g + f k) :
    ∃ c : ℕ, f τ = c • f γ := by
  obtain ⟨hγ_ine, π, y, hπ, hy, hγy⟩ : γ ∈ inertiaGroup G A ∧ ∃ (π : Kˣ) (y : DiscreteUnits Ω),
      IsUniformiser A π.val ∧ m • y = ↑(DiscreteUnits.ofBase G Ω (Additive.ofMul π)) ∧
        unitsRep γ y - y = (rootPowHom Ω m).val 1 := hγ
  obtain ⟨h_local, -, h_unif⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser G
  let F : inertiaGroup (decompGroup G A) A →* Multiplicative V :=
    .mk' (fun g ↦ .ofAdd (f g)) fun g g' ↦ h_add _ g.prop _ g'.prop
  let γ' : inertiaGroup (decompGroup G A) A := ⟨⟨γ, hγ_ine.1⟩, hγ_ine⟩
  -- `γ` moves the root `y` of the uniformiser by a root of unity of order `m`.
  have h_prim : IsPrimitiveRoot (γ • (y.toMul : Ω) / y.toMul) m := by
    simpa [← hγy, ← IsPrimitiveRoot.coe_units_iff] using isPrimitiveRoot_rootPowHom_one Ω m
  -- So, by the tame theorem, every value of `F` is a power of its value at `γ`.
  obtain ⟨-, tame⟩ := h_local.tame_inertia (h_unif hπ) (h.valuation_natCast_eq_one_iff.2 hm)
    (congrArg Units.val hy) F (hf _).preimage_val.preimage_val fun g ↦ char_nsmul_eq_zero m (f g)
  have h_pow : ∀ g : inertiaGroup (decompGroup G A) A, ∃ c : ℕ, F g = F γ' ^ c :=
    (tame γ').left h_prim
  exact h_pow ⟨⟨τ, hτ.1⟩, hτ⟩

open _root_.Pointwise in
/-- Let `G` be the Galois group of the algebraic closure `Ω` over `K`, and let `V` be killed by `m`
and fixed by `U`. A cocycle that vanishes at a tame generator `γ` at `s.valuationSubring i`
vanishes on the inertia group of every place `A` of `Ω` over the prime `v = s.v i`. -/
lemma IsLargeLevel.SplitPlaces.apply_inertia_eq_zero (hA : IsPlaceOver A v) {i : ι} {γ τ : G}
    (hv : s.v i = v) (hγ : IsTameGeneratorFor m (s.valuationSubring i) γ) (z : Z1 V.ρ)
    (hU : V.TrivialOn U.toOpenSubgroup.toSubgroup) (hz : z.val γ = 0) (hτ : τ ∈ inertiaGroup G A) :
    z.val τ = 0 := by
  -- Move `τ` by conjugation into inertia at `s.valuationSubring i`, where `z` is additive, so that
  -- by tameness its value is a multiple of `z γ = 0`; then conjugate back.
  obtain ⟨hz_cont, hz_cocycle⟩ :
      Continuous z.val ∧ ∀ g k : G, z.val (g * k) = z.val g + V.ρ g (z.val k) := z.prop
  subst hv
  obtain ⟨g, hg⟩ : ∃ g : G, g • A = s.valuationSubring i := hA.exists_smul G (s.isPlaceOver i)
  have h_triv (σ : G) (hσ : σ ∈ inertiaGroup G (s.valuationSubring i)) (a : V.V) : V.ρ σ a = a :=
    hU σ (s.inertiaGroup_le (s.level_notMem i) (s.isPlaceOver i) hσ) a
  have h_conj : g * τ * g⁻¹ ∈ inertiaGroup G (s.valuationSubring i) := by
    rw [← hg]
    exact hτ.conj g
  have h_add (σ : G) (hσ : σ ∈ inertiaGroup G (s.valuationSubring i)) (σ' : G) :
      z.val (σ * σ') = z.val σ + z.val σ' := by rw [hz_cocycle, h_triv σ hσ]
  have hm : ↑m ∉ (s.v i).asIdeal := fun hm_mem ↦
    s.level_notMem i (Ideal.mem_of_dvd _ s.dvd_level.natCast hm_mem)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, z.val (g * τ * g⁻¹) = c • z.val γ :=
    hγ.exists_apply_eq_nsmul (s.isPlaceOver i) hm h_conj _
      (fun S ↦ hz_cont.isOpen_preimage S (isOpen_discrete S)) fun σ hσ σ' _ ↦ h_add σ hσ σ'
  have h_back : z.val (g⁻¹ * (g * τ * g⁻¹) * g⁻¹⁻¹) = V.ρ g⁻¹ (z.val (g * τ * g⁻¹)) :=
    cocycle_conj_eq_smul (a := V.ρ) hz_cocycle (h_triv _ h_conj _)
  simpa [← mul_assoc, hc, hz] using h_back

/-- The Kummer character `κ x` of an element `x` of valuation one vanishes on inertia at a place
that does not divide `m`. -/
lemma kummer_eq_zero_of_mem_inertiaGroup {κ : (unitsModule G).H0 →+ Z1 (Representation.trivial ℤ G
  (ZMod m))}
    (hκ : ∀ (x : ↥(unitsModule G).H0) (r : DiscreteUnits Ω), m • r = ↑x → ∀ g : G,
      (rootPowHom Ω m).val ((κ x).val g) = unitsRep g r - r)
    (h : IsPlaceOver A v) (hm : ↑m ∉ v.asIdeal) (x : ↥(unitsModule G).H0)
    (hx : A x.val.toMul.val = 1) {g : G} (hg : g ∈ inertiaGroup G A) :
    (κ x).val g = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, m • r = x.val := exists_nsmul _ (NeZero.ne m)
  -- `r` is an `m`-th root of `x`, which `g` fixes, so `g` fixes `r`
  have h_fix : unitsRep g r = r :=
    ext (inertia_fixes_root_of_unit hg (h.valuation_natCast_eq_one_iff.mpr hm)
      (congrArg Units.val hr) hx (congrArg Units.val (x.prop g)))
  apply (rootPowHom Ω m).prop.left
  simp [hκ x r hr, h_fix]

open _root_.Pointwise in
/-- Let `γ` move an `m`-th root of a uniformiser at `A` by the fixed root of unity, and let `U`
contain the decomposition group of `g • A`. At `g γ g⁻¹` the Kummer character of an element `x` of
the fixed field of `U` is the order of `x` at the prime `u ∤ m` under `g • A`, times
`cyclotomicCharMod Ω m g`. -/
lemma IsTameGeneratorFor.kummer_apply_conj {γ : G} (hγ : IsTameGeneratorFor m A γ)
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))}
    (hκ : ∀ (x : ↥(unitsModule U.toOpenSubgroup.toSubgroup).H0) (r : DiscreteUnits Ω), m • r = ↑x →
      ∀ q : ↥U.toOpenSubgroup.toSubgroup, (rootPowHom Ω m).val ((κ x).val q) = unitsRep q r - r)
    (h : IsPlaceOver A v) (g : G) {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup)}
    (hu : IsPlaceOver (g • A) u) (hm : ↑m ∉ u.asIdeal)
    (h_dec : decompGroup G (g • A) ≤ U.toOpenSubgroup.toSubgroup)
    (h_mem : g * γ * g⁻¹ ∈ U.toOpenSubgroup.toSubgroup)
    (x : (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ) :
    (κ (DiscreteUnits.ofBase U.toOpenSubgroup.toSubgroup Ω (Additive.ofMul x))).val
        ⟨g * γ * g⁻¹, h_mem⟩ =
      cyclotomicCharMod Ω m g *
        ↑(-(u.valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup) x.val).log) := by
  obtain ⟨h_ine, π, y, hπ, hy, hγy⟩ := hγ
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  set c : ℤ := -(u.valuation (fixedFieldOf Q) x.val).log with hc
  -- The decomposition group lies in `U`, so `π` stays a uniformiser over the fixed field and `x`
  -- is `π ^ c` times a unit.
  have hA : IsPlaceOver (g • A) v := h.smul g
  have h_ord : ordRat (fixedFieldOf Q) (g • A) = ordRat K (g • A) :=
    ((hA.ramification_in_tower Q hu).left h_dec).right
  let z : (unitsModule Q).H0 := ⟨_, fun q ↦ (c • ofBase G Ω (.ofMul π)).prop q⟩
  have h_unit : ordRat K (g • A) (ofBase Q Ω (.ofMul x) - z).val = 0 := by
    have hx_ord : ordRat K (g • A) (ofBase Q Ω (.ofMul x)) = c := by
      rw [← h_ord, hu.ordRat_ofBase]
      simp [hc, Q]
    simp [z, hA.ordRat_ofBase, h.isUniformiser_iff.mp hπ, hx_ord]
  have h_zero : (κ (ofBase Q Ω (.ofMul x) - z)).val ⟨g * γ * g⁻¹, h_mem⟩ = 0 :=
    kummer_eq_zero_of_mem_inertiaGroup hκ hu hm _ (hA.ordRat_eq_zero_iff.mp h_unit) (h_ine.conj g)
  -- So `x` may be replaced by `z = π ^ c`, which has the `m`-th root `(g y) ^ c`.
  have hz_root : m • c • unitsRep g y = z := by
    simp [z, (ofBase G Ω _).prop _, smul_comm m, ← map_nsmul, hy]
  apply (rootPowHom Ω m).prop.left
  calc _ = (rootPowHom Ω m).val ((κ z).val ⟨_, h_mem⟩) :=
        congrArg _ (by simpa [sub_eq_zero] using h_zero)
    _ = unitsRep (g * γ * g⁻¹) (c • unitsRep g y) - c • unitsRep g y := hκ z _ hz_root _
    _ = unitsRep g ((rootPowHom Ω m).val c) := by simp [← zsmul_one, ← hγy, smul_sub, -zsmul_eq_mul]
    _ = _ := (map_cyclotomicCharMod_mul ..).symm

/-- If `K` contains the `m`-th roots of unity, every continuous character `χ : G → ℤ/m` is the
Kummer character of an element `x = r ^ m` of `K`. -/
lemma exists_kummer_root (h_cyc : ∀ g : G, cyclotomicCharMod Ω m g = 1) (χ : G → ZMod m)
    (hχ : Continuous χ) (h_add : ∀ g k : G, χ (g * k) = χ g + χ k) :
    ∃ (r : DiscreteUnits Ω) (x : Additive Kˣ),
      m • r = DiscreteUnits.ofBase G Ω x ∧
      ∀ g : G, (rootPowHom Ω m).val (χ g) = unitsRep g r - r := by
  -- By Hilbert 90, `ζ ^ χ g = g r / r` for some `r`; then `r ^ m` is fixed by `G`.
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, ∀ g : G, (rootPowHom Ω m).val (χ g) = unitsRep g r - r :=
    hilbert90_unitsRep ⟨fun g ↦ (rootPowHom Ω m).val (χ g), by fun_prop,
      by simp [← map_cyclotomicCharMod_mul, h_add, h_cyc]⟩
  have hr_fix (g : G) : unitsRep g (m • r) = m • r := by
    simp [← add_eq_of_eq_sub (hr g), ← map_nsmul, ZMod.natCast_self]
  obtain ⟨x, hx⟩ := (ofBase_bijective G (K := K)).surjective ⟨m • r, hr_fix⟩
  exact ⟨r, x, (congrArg Subtype.val hx).symm, hr⟩

/-- For `θ = (i, g)`, the Kummer character of an element `x` of the field of `U` takes at
`g⁻¹ (γ i) g` the value `cyclotomicCharMod Ω m g⁻¹` times the order of `x` at the prime
`(liftToFixedField s).v θ`. -/
private lemma kummer_conj_liftToFixedField {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))}
    (hκ : IsKummerMap κ) (θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup)
    (h_mem : θ.snd.out⁻¹ * γ θ.fst * θ.snd.out⁻¹⁻¹ ∈ U.toOpenSubgroup.toSubgroup)
    (x : (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ) :
    (κ (ofBase U.toOpenSubgroup.toSubgroup Ω (.ofMul x))).val ⟨_, h_mem⟩ =
      cyclotomicCharMod Ω m θ.snd.out⁻¹ *
        ↑(-(((liftToFixedField s).v θ).valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup)
          x.val).log) := by
  -- `m` divides `N`, which lies in no prime of the family
  have hm : ↑m ∉ ((liftToFixedField s).v θ).asIdeal := fun hm_mem ↦
    (liftToFixedField s).level_notMem θ (Ideal.mem_of_dvd _ s.dvd_level.natCast hm_mem)
  exact (hγ θ.fst).kummer_apply_conj hκ (s.isPlaceOver _) _ ((liftToFixedField s).isPlaceOver θ) hm
    (s.decompGroup_le ((s.isPlaceOver _).smul _)) _ x

/-- For `θ = (i, g)`, the Kummer character of an `N`-unit `x` takes at the Frobenius
`(liftToFixedField s).φ θ` the value `cyclotomicCharMod Ω m g⁻¹` times the symbol `b` of `g x` at
`i`. -/
private lemma IsLargeLevel.SplitPlaces.kummer_frob_liftToFixedField
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    {b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m}
    (hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r)
    (x : ↥(unitsModule U.toOpenSubgroup.toSubgroup).H0) (hx : x.val ∈ sUnits N)
    (θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup) :
    (κ x).val ((liftToFixedField s).φ θ) =
      cyclotomicCharMod Ω m θ.snd.out⁻¹ * b (fixedSUnitsRep N U θ.snd.out ⟨x.val, hx, x.prop⟩)
        θ.fst := by
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, m • r = x.val := exists_nsmul _ (NeZero.ne m)
  have h_smul : m • unitsRep θ.snd.out r = fixedSUnitsRep N U θ.snd.out ⟨x.val, hx, x.prop⟩ :=
    (map_nsmul ..).symm.trans (congrArg _ hr)
  rw [← (rootPowHom Ω m).prop.left.eq_iff, hκ x r hr, map_cyclotomicCharMod_mul, hb _ _ h_smul]
  ext
  simp [liftToFixedField, liftToSubgroup, mul_smul]

/-- A trivialised cocycle `(f, z)` for the places above `N` and infinity vanishes at each
element of `U` that fixes such a place, since `U` acts trivially on `V`. -/
private lemma snd_trivialisedCocycles_eq_zero_of_smul_eq
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (y : PlaceAboveLevel N) (q : U.toOpenSubgroup.toSubgroup) (h_fix : (q : G) • y = y) :
    P.snd q = 0 := by
  obtain ⟨-, hP_triv, -⟩ := mem_trivialisedCocycles.mp hP
  simpa [h_fix, h_triv _ q.prop] using hP_triv q y

/-- A trivialised cocycle `(f, z)` for the places above `N` and infinity vanishes at each complex
conjugation in `U`: it fixes the infinite place of `Ω` that it conjugates. -/
private lemma snd_trivialisedCocycles_eq_zero_of_isComplexConj
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (q : U.toOpenSubgroup.toSubgroup) (h_cc : IsComplexConj q) :
    P.snd q = 0 := by
  obtain ⟨φ, hφ⟩ := h_cc
  have h_stab : MulSemiringAction.toAlgAut G ℚ Ω q ∈
      MulAction.stabilizer Gal(Ω/ℚ) (InfinitePlace.mk φ) :=
    (mem_stabilizer_mk_iff φ _).mpr (.inr (RingHom.ext hφ).symm)
  exact snd_trivialisedCocycles_eq_zero_of_smul_eq h_triv hP (.inr (InfinitePlace.mk φ)) q
    (congrArg _ h_stab)

/-- A trivialised cocycle `(f, z)` for the places above `N` and infinity vanishes on the
decomposition groups in `U` of the primes above `N`. -/
private lemma snd_eq_zero_of_mem_decompGroup (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (u : FinPlace (fixedFieldOf (K := K) U.toOpenSubgroup.toSubgroup)) (hu : ↑N ∈ u.asIdeal)
    (q : U.toOpenSubgroup.toSubgroup)
    (hq : q ∈ decompGroup U.toOpenSubgroup.toSubgroup (placeOver u)) :
    P.snd q = 0 :=
  snd_trivialisedCocycles_eq_zero_of_smul_eq h_triv hP
    (.inl ⟨_, u.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mpr hu⟩) q
    (congrArg Sum.inl (Subtype.ext hq))

/-- Part (b) of `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity`: a trivialised cocycle
`(f, z)` for the places above `N` and infinity, with `z` zero at all `γ i`, vanishes on `U`. -/
private lemma IsLargeLevel.SplitPlaces.snd_eq_zero_of_snd_generators_eq_zero {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (h_zero : ∀ i : ι, P.snd (γ i) = 0) (g : G) (hg : g ∈ U) :
    P.snd g = 0 := by
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  have h_place (u : FinPlace F) : IsPlaceOver (placeOver u) u := u.isPlaceOver_placeOver
  have h_div : (principalIdele (K := F)).range ⊔ idelesUnitOff {u | ↑N ∈ u.asIdeal} = ⊤ :=
    s.principal_sup_idelesUnitOff F le_rfl
  obtain ⟨z_cts, z_mul⟩ : P.snd ∈ Z1 V.ρ := snd_mem_Z1 hP
  obtain ⟨-, -, hP_zero⟩ := mem_trivialisedCocycles.mp hP
  -- The character `z = P.snd` of `U` vanishes at the complex conjugations and on the decomposition
  -- groups above `N`, and is unramified off `N`, hence zero.
  refine eq_zero_of_unramified_off _ h_div
    ⟨fun q : Q ↦ P.snd q, by fun_prop, by simp [z_mul, h_triv _]⟩
    (snd_trivialisedCocycles_eq_zero_of_isComplexConj h_triv hP)
      (snd_eq_zero_of_mem_decompGroup h_triv hP)
    (fun u hu q hq ↦ ?_) ⟨g, hg⟩
  obtain ⟨i, hi⟩ | h_new := em (u.below K ∈ Set.range s.v)
  · exact s.apply_inertia_eq_zero (h_place u).isPlaceOver_below hi (hγ i) ⟨_, z_cts, z_mul⟩
      h_triv (h_zero i) hq
  · exact hP_zero _
      ((s.mem_inertia_iff _).2 ⟨_, by simpa, h_new, _, (h_place u).isPlaceOver_below, hq⟩)

/-- Artin's law for the character `χ = κ y / m` of an `N`-unit `y` of the field `F` of `U` and an
element `x` of `F` with an `m`-th root `r`. Let `r` be fixed by the complex conjugations in `U`, by
the decomposition groups above `N`, and by the elements of `U` in `I`. Then
`∑ θ, ord(x) • χ (S.φ θ) = 0`, where `S = liftToFixedField s` and the order is taken at `S.v θ`. -/
private lemma IsLargeLevel.SplitPlaces.sum_ord_smul_kummer_frob_eq_zero [Fintype ι]
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    (y : DiscreteUnits Ω) (y_unit : y ∈ sUnits N)
    (y_fix : y ∈ (unitsModule U.toOpenSubgroup.toSubgroup).H0) (r : DiscreteUnits Ω)
    (x : Additive (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ)
    (hx : m • r = ofBase U.toOpenSubgroup.toSubgroup Ω x)
    (h_cc : ∀ q : U.toOpenSubgroup.toSubgroup, IsComplexConj q → unitsRep q r = r)
    (h_dec : ∀ u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup), ↑N ∈ u.asIdeal →
      ∀ q ∈ decompGroup U.toOpenSubgroup.toSubgroup (placeOver u), unitsRep q r = r)
    (h_I : ∀ q : U.toOpenSubgroup.toSubgroup, ↑q ∈ I → unitsRep q r = r) :
    ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      -(((liftToFixedField s).v θ).valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup)
        x.toMul.val).log •
        (ofZModCocycle m (κ ⟨y, y_fix⟩)).val ((liftToFixedField s).φ θ) = 0 := by
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  let S := liftToFixedField s
  have h_place (u : FinPlace F) : IsPlaceOver (placeOver u) u := u.isPlaceOver_placeOver
  -- The character `χ = κ y / m`, with values in `ℚ/ℤ`, is killed by `m` and unramified off `N`.
  let χ : QZChar Q := ofZModCocycle m (κ ⟨y, y_fix⟩)
  have χ_tors (q : Q) : m • χ.val q = 0 := by simp [χ, ← map_nsmul, ZMod.natCast_self]
  have χ_ine {B : ClosurePlace} {u : FinPlace F} (hB : IsPlaceOver B u) (hu : ↑N ∉ u.asIdeal)
      (q : Q) (hq : q ∈ inertiaGroup Q B) : χ.val q = 0 := by
    simp [χ, kummer_eq_zero_of_mem_inertiaGroup hκ hB
      (hu ∘ u.asIdeal.mem_of_dvd s.dvd_level.natCast)
      ⟨y, y_fix⟩ (y_unit _ (hB.valuation_natCast_eq_one_iff.mpr hu)) hq]
  -- Artin's law: the symbol `(χ, x)` dies on the stabiliser of `r`, which contains the complex
  -- conjugations.
  have h_artin : abelianLift χ (artinMap Q (principalIdele x.toMul)) = 1 :=
    artin_reciprocity ⟨_, IsProGalois.isOpen_stabilizer r.toMul.1⟩
      (fun q hq ↦ congrArg (fun z : DiscreteUnits Ω ↦ z.toMul.val) (h_cc q hq))
      (resH2_cyclicClass_eq_zero hx fun q ↦ ⟨ext q.2, χ_tors q⟩)
  refine sum_ord_smul_frob_eq_zero (n := m) (Subtype.ext (funext χ_tors)) h_artin S.v_injective
    S.isPlaceOver (fun θ ↦ (S.isFrob θ).left)
    (fun θ ↦ χ_ine (S.isPlaceOver θ) (S.level_notMem θ)) fun u hu ↦ ?_
  by_cases hN : ↑N ∈ u.asIdeal
  · -- above `N` the decomposition group fixes `r`
    exact .inl ((h_place u).abelianLift_artinAt_eq_one_iff.2
      (resH2_cyclicClass_eq_zero hx fun q ↦ ⟨h_dec u hN q q.prop, χ_tors q⟩))
  · -- at a prime off `N` that is no `S.v θ`, inertia lies in `I` and so fixes `r`
    have h_unit :
        placeOver u ((ofBase Q Ω (Additive.ofMul x.toMul)).val - m • r).toMul.val = 1 := by
      simp [hx]
    exact .inr ⟨⟨r, h_unit, fun q hq ↦
      h_I q ((S.mem_inertia_iff q).2 ⟨u, hN, hu, _, h_place u, hq⟩)⟩, χ_ine (h_place u) hN⟩

/-- Part (c) of `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity`: for a trivialised
cocycle `(f, z)` for the places above `N` and infinity, each `N`-unit `y` gives the relation
`∑ b (g y) i • g⁻¹ z (γ i) = 0`, summed over `i` and `g ∈ G / U`. It is Artin's law for the
character `κ y` and the idele of an `x` in the field of `U` whose Kummer character is `l ∘ z`. -/
private lemma IsLargeLevel.SplitPlaces.sum_symbol_smul_snd_generators_eq_zero {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i)) [Fintype ι]
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    {b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m}
    (hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r)
    {P : (PlaceAboveLevel N → V) × (G → V)} (hP : P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I)
    (y : ↥(fixedSUnits N U)) :
    ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      b (fixedSUnitsRep N U θ.snd y) θ.fst • V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst)) = 0 := by
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  let S := liftToFixedField s
  have h_inj : Function.Injective (rootPowHom Ω m).val := (rootPowHom Ω m).prop.left
  have hγ_mem (i : ι) : γ i ∈ Q := by
    obtain ⟨⟨hγ_dec, -⟩, -⟩ := hγ i
    exact s.decompGroup_le (s.isPlaceOver i) hγ_dec
  let γ' (θ : ι × G ⧸ Q) : Q :=
    ⟨θ.snd.out⁻¹ * γ θ.fst * θ.snd.out⁻¹⁻¹, U.isNormal'.conj_mem _ (hγ_mem θ.fst) _⟩
  have κ_φ (x : ↥(unitsModule Q).H0) (hx : x.val ∈ sUnits N) (θ : ι × G ⧸ Q) :
      (κ x).val (S.φ θ) =
        cyclotomicCharMod Ω m θ.snd.out⁻¹ * b (fixedSUnitsRep N U θ.snd.out ⟨_, hx, x.prop⟩)
          θ.fst :=
    kummer_frob_liftToFixedField s hκ hb x hx θ
  obtain ⟨z_cts, z_mul⟩ : P.snd ∈ Z1 V.ρ := snd_mem_Z1 hP
  obtain ⟨-, -, hP_zero⟩ := mem_trivialisedCocycles.mp hP
  obtain ⟨y, y_unit, y_fix⟩ := y
  -- The relation may be tested along additive maps `l : V → ℤ/m`. The character
  -- `l ∘ z` of `U` is `κ x` for some `x = r ^ m` in `F`.
  refine eq_zero_of_forall_hom_eq_zero
    ((bijective_ofZMod_comp (char_nsmul_eq_zero m)).surjective.forall.mpr fun l ↦ ?_)
  -- `l ∘ z` is additive on `U`, which acts trivially on `V`
  obtain ⟨r, x, hx, hr⟩ : ∃ (r : DiscreteUnits Ω) (x : Additive Fˣ), m • r = ofBase Q Ω x ∧
      ∀ q : Q, (rootPowHom Ω m).val (l (P.snd q)) = unitsRep q r - r :=
    exists_kummer_root (fun q ↦ S.cyclotomicCharMod_eq_one q ⟨⟩) _ (by fun_prop)
      fun g k ↦ by simp [z_mul, h_triv _]
  have r_fix (q : Q) (h : P.snd q = 0) : unitsRep q r = r := by simp [← sub_eq_zero, ← hr, h]
  -- `l ∘ z` and `κ x` have the same root of unity at each `γ' θ`
  have l_γ (θ : ι × G ⧸ Q) : l (V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst))) =
      cyclotomicCharMod Ω m θ.snd.out⁻¹ * ↑(-((S.v θ).valuation F x.toMul.val).log) :=
    calc _ = l (P.snd (γ' θ)) :=
        congrArg l (cocycle_conj_eq_smul (a := V.ρ) z_mul (h_triv _ (hγ_mem _) _)).symm
      _ = (κ (ofBase Q Ω x)).val (γ' θ) := h_inj (by rw [hr, hκ _ r hx])
      _ = _ := kummer_conj_liftToFixedField s hγ hκ θ _ x.toMul
  -- The character `χ = κ y / m`, with values in `ℚ/ℤ`, and Artin's law for `(χ, x)`: `r` is fixed
  -- wherever `z` vanishes, in particular at the complex conjugations and on the decomposition
  -- groups above `N`.
  let χ : QZChar Q := ofZModCocycle m (κ ⟨y, y_fix⟩)
  have h_sum : ∑ θ, -((S.v θ).valuation F x.toMul.val).log • χ.val (S.φ θ) = 0 :=
    s.sum_ord_smul_kummer_frob_eq_zero hκ y y_unit y_fix r x hx
      (fun q hq ↦ r_fix q (snd_trivialisedCocycles_eq_zero_of_isComplexConj h_triv hP q hq))
      (fun u hN q hq ↦ r_fix q (snd_eq_zero_of_mem_decompGroup h_triv hP u hN q hq))
      fun q hq ↦ r_fix q (hP_zero q hq)
  suffices h_goal : ∑ θ : ι × G ⧸ Q, b (fixedSUnitsRep N U θ.snd ⟨y, y_unit, y_fix⟩) θ.fst *
      l (V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst))) = 0 by
    simpa [ZMod.map_smul] using congrArg (ofZMod m) h_goal
  apply ofZMod_injective (n := m)
  -- By `l_γ` and `κ_φ` both sums have the terms `cyclotomicCharMod g⁻¹ * b (g y) i * ord x`.
  simpa [← map_zsmul, χ, ZMod.map_smul, l_γ, κ_φ ⟨y, y_fix⟩ y_unit, mul_comm (b _ _),
    mul_left_comm (Int.cast _), mul_assoc] using h_sum

variable [NeZero N]

/-- The cocycle of part (d) of `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity`. Let `x` in
the field of `U` be a local `m`-th power above `N`, a unit at the other primes outside the lifted
family `liftToFixedField s`, and of order `cyclotomicCharMod Ω m g * f (i, g)` at its prime of index
`(i, g)`. Then `z = κ x • a` is trivialised at the places above `N` and infinity, and its
corestriction to `G` has the values `z (γ i) = ∑ g, g (f (i, g) • a)`. -/
private lemma IsLargeLevel.SplitPlaces.exists_mem_trivialisedCocycles_of_valuation {γ : ι → G}
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i)) [Fintype ι]
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    [IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup)]
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    (f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m) (a : V.V)
    (x : (fixedFieldOf U.toOpenSubgroup.toSubgroup)ˣ)
    (hx_pow : ∀ u ∈ {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal},
      ideleAt u (principalIdele x) ∈ (powMonoidHom m).range)
    (hx_unit : ∀ u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup), ↑N ∉ u.asIdeal →
      u ∉ Set.range (liftToFixedField s).v →
        u.valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup) x = 1)
    (hx_ord : ∀ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      (((liftToFixedField s).v θ).valuation (fixedFieldOf U.toOpenSubgroup.toSubgroup) x.val).log =
        -((cyclotomicCharMod Ω m θ.snd.out * f θ).val : ℤ)) :
    ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
      P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a) := by
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  let S := liftToFixedField s
  have h_inj : Function.Injective (rootPowHom Ω m).val := (rootPowHom Ω m).prop.left
  have h_place (u : FinPlace F) : IsPlaceOver (placeOver u) u := u.isPlaceOver_placeOver
  have hγ_mem (i : ι) : γ i ∈ Q := by
    obtain ⟨⟨hγ_dec, -⟩, -⟩ := hγ i
    exact s.decompGroup_le (s.isPlaceOver i) hγ_dec
  choose root h_root using fun x : DiscreteUnits Ω ↦ exists_nsmul x (NeZero.ne m)
  have κ_fix (x : ↥(unitsModule Q).H0) (q : Q) (h : unitsRep q (root x.val) = root x.val) :
      (κ x).val q = 0 :=
    h_inj (by simp [hκ x _ (h_root _), h])
  let γ' (θ : ι × G ⧸ Q) : Q :=
    ⟨θ.snd.out⁻¹ * γ θ.fst * θ.snd.out⁻¹⁻¹, U.isNormal'.conj_mem _ (hγ_mem θ.fst) _⟩
  have κ_γ (θ : ι × G ⧸ Q) : (κ (ofBase Q Ω (.ofMul x))).val (γ' θ) =
      cyclotomicCharMod Ω m θ.snd.out⁻¹ * ↑(-((S.v θ).valuation F x.val).log) :=
    kummer_conj_liftToFixedField s hγ hκ θ _ x

  -- The cocycle `z = κ x • a` of `U` vanishes on `I` and on the stabilisers of the places above
  -- `N` and infinity, so it is trivialised by `0` at representatives of the orbits.
  let xFixed : ↥(unitsModule Q).H0 := ofBase Q Ω (.ofMul x)
  let z (q : Q) : V := (κ xFixed).val q • a
  obtain ⟨hκ_cont, hκ_cocycle⟩ := (κ xFixed).prop
  -- `using!`: the goal and `h_triv` agree only up to unfolding of definitions
  have hz : z ∈ Z1 (V.restrictTo Q).ρ :=
    ⟨(continuous_bot (f := fun c : ZMod m ↦ c • a)).comp hκ_cont,
      fun p q ↦ by simpa [z, hκ_cocycle, add_smul] using! (h_triv _ p.prop _).symm⟩
  have hz_I (q : Q) (hq : ↑q ∈ I) : z q = 0 := by
    obtain ⟨u, hN, h_new, B, hB, h_ine⟩ := (S.mem_inertia_iff q).mp hq
    simp [z, kummer_eq_zero_of_mem_inertiaGroup hκ hB
      (hN ∘ u.asIdeal.mem_of_dvd s.dvd_level.natCast) xFixed
      (hB.valuationVia_eq_one_iff.mpr (hx_unit u hN h_new)) h_ine]
  obtain ⟨trivialisation, h_trivialisation, -⟩ :=
    trivialisedCocycles.exists_mem_of_orbit_reps (I := Subtype.val ⁻¹' I)
        (PlaceAboveLevel.bijective_orbits Q N h_place) hz hz_I 0 <| by
    rintro (⟨u, hu⟩ | u) q hq
    · -- above `N`, `x` is a local `m`-th power, so the decomposition group fixes its roots
      have h_dec : q ∈ decompGroup Q (placeOver u) := congrArg Subtype.val (Sum.inl.inj hq)
      have h_root_val : (m • root xFixed.val).val = xFixed.val.val :=
        congrArg (fun y : DiscreteUnits Ω ↦ y.val) (h_root xFixed)
      have h_fix : unitsRep q (root xFixed.val) = root xFixed.val :=
        ext ((h_place u).smul_root_eq_of_local_pow (hx_pow u hu) h_root_val q
          h_dec (S.cyclotomicCharMod_eq_one q ⟨⟩))
      simp [z, κ_fix xFixed q h_fix]
    · -- `F` is totally complex, so `U` has no complex conjugation
      obtain rfl : q = 1 := (eq_one_or_isComplexConj (Sum.inr.inj hq)).resolve_right
        fun h_cc ↦ h_cc.false_of_isTotallyComplex
      simp [z, κ_fix]
  -- Corestrict to `G`; the value at `γ i` is the sum of the `δ • z (δ⁻¹ γ δ)`.
  refine ⟨_, corestrict_mem U.toOpenSubgroup s.mem_and_conj_mem h_trivialisation,
    fun i ↦ Finset.sum_congr rfl fun δ _ ↦ ?_⟩
  have h_ord : ((S.v (i, δ)).valuation F x.val).log =
      -((cyclotomicCharMod Ω m δ.out * f (i, δ)).val : ℤ) := hx_ord (i, δ)
  have h_value : z (γ' (i, δ)) = f (i, δ) • a := by simp [z, xFixed, κ_γ, h_ord]
  have h_coset : (γ i)⁻¹ • δ = δ := by
    induction δ using QuotientGroup.induction_on with
    | H g => simp [(eq_one_iff (N := Q) _).mpr, hγ_mem]
  simp [← h_value, γ', h_coset]

/-- Part (d) of `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity`: let the field of `U` be
totally complex. A family `f` that satisfies the relations of the symbols `b` gives, for each
`a : V`, a trivialised cocycle with `z (γ i) = ∑ g, g (f (i, g) • a)`. The hypothesis `h_idele` is
the converse half of Kummer theory for `κ` (`New.exists_kummer_chars`) at the primes above `N`: an
idele whose Artin symbol is killed by `κ u` for all `N`-units `u` is principal times an `m`-th power
above `N` that is a unit off `N`. -/
private lemma IsLargeLevel.SplitPlaces.exists_mem_trivialisedCocycles_of_sum_symbol_mul_eq_zero
    {γ : ι → G} (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i)) [Fintype ι]
    (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup)
    [IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup)]
    {κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))} (hκ : IsKummerMap κ)
    (h_idele : ∀ α : (𝔸f (fixedFieldOf U.toOpenSubgroup.toSubgroup))ˣ,
      (∀ u : Set.unit {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal}
          (fixedFieldOf U.toOpenSubgroup.toSubgroup),
        abelianLift (ofZModCocycle m (κ (ofBase U.toOpenSubgroup.toSubgroup Ω (.ofMul u.val))))
          (artinMap U.toOpenSubgroup.toSubgroup α) = 1) →
      α ∈ principalIdele.range ⊔
        idelesPowAt {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal} m ⊓
          idelesUnitOff {u : FinPlace (fixedFieldOf U.toOpenSubgroup.toSubgroup) | ↑N ∈ u.asIdeal})
    {b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m}
    (hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r)
    (f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m)
    (hf : ∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
      b (fixedSUnitsRep N U θ.snd y) θ.fst * f θ = 0)
    (a : V.V) :
    ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
      P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a) := by
  -- Take local elements `ξ θ` of order one with Artin symbol `(S.φ θ)⁻¹`, and the idele
  -- `α` of order `e θ ≡ cyclotomicCharMod g * f θ` at `S.v θ`. The relations `hf` say that the
  -- Kummer characters of the `N`-units kill `α`, so for some `x` in `F` the idele `α / x` is an
  -- `m`-th power above `N` and a unit elsewhere.
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  let S := liftToFixedField s
  have κ_φ (x : ↥(unitsModule Q).H0) (hx : x.val ∈ sUnits N) (θ : ι × G ⧸ Q) :
      (κ x).val (S.φ θ) =
        cyclotomicCharMod Ω m θ.snd.out⁻¹ * b (fixedSUnitsRep N U θ.snd.out ⟨_, hx, x.prop⟩)
          θ.fst :=
    kummer_frob_liftToFixedField s hκ hb x hx θ
  choose ξ hξ_val hξ_art using fun θ : ι × G ⧸ Q ↦
    (S.isPlaceOver θ).exists_localArtin_eq_of_isFrob (Γ := Q) (g := (S.φ θ)⁻¹)
      (by simpa only [inv_inv] using (S.isFrob θ).left)
  let e (θ : ι × G ⧸ Q) : ℕ := (cyclotomicCharMod Ω m θ.snd.out * f θ).val
  let α : (𝔸f F)ˣ := ∏ θ, locIdele (S.v θ) (ξ θ) ^ e θ
  have hα (u : Set.unit {u : FinPlace F | ↑N ∈ u.asIdeal} F) :
      abelianLift (ofZModCocycle m (κ (ofBase Q Ω (.ofMul u.val)))) (artinMap Q α) = 1 := by
    simp [α, e, (S.isPlaceOver _).artinAt_eq_of_localArtin_eq (hξ_art _), ← toAdd_eq_zero,
      ← map_nsmul, ← map_sum,
      mul_comm (f _), mul_assoc, κ_φ (ofBase Q Ω (.ofMul u.val)) (ofBase_mem_sUnits.mpr u.prop), hf]
  obtain ⟨_, ⟨x, rfl⟩, β, ⟨h_pow, h_unit⟩, hβ⟩ := mem_sup.mp (h_idele α hα)
  obtain rfl : β = α / principalIdele x := eq_div_of_mul_eq'' hβ
  -- Off `N`, `x` has the valuations of `α`.
  have h_val : ∀ u : FinPlace F, ↑N ∉ u.asIdeal →
      ∏ θ, Valued.v ((locIdele (S.v θ) (ξ θ)).val u) ^ e θ = u.valuation F x := by
    simpa [α, idelesUnitOff, div_eq_one, Units.ext_iff, ideleAt] using h_unit
  have val_S (θ : ι × G ⧸ Q) : ((S.v θ).valuation F x.val).log = -e θ := by
    rw [← h_val _ (S.level_notMem θ), Fintype.prod_eq_single θ]
    · simp [hξ_val]
    · simp +contextual [S.v_injective.ne, eq_comm]
  -- So `x` is a local `m`-th power above `N` and a unit at the other primes outside the family.
  have hx_pow : ∀ u ∈ {u : FinPlace F | ↑N ∈ u.asIdeal},
      ideleAt u (principalIdele x) ∈ (powMonoidHom m).range :=
    fun u hu ↦ by simpa [α, hu.ne_of_notMem, S.level_notMem] using mem_iInf.1 h_pow ⟨u, hu⟩
  have hx_unit : ∀ u : FinPlace F, ↑N ∉ u.asIdeal → u ∉ Set.range S.v → u.valuation F x = 1 :=
    fun u hN h_new ↦ by simp [← h_val u hN, Ne.symm (h_new ⟨_, ·⟩)]
  exact s.exists_mem_trivialisedCocycles_of_valuation hγ h_triv hκ f a x hx_pow hx_unit val_S

/-- Power residue reciprocity at split primes. Let `U` act trivially on the `ℤ/m`-module `V`, and
let `γ i` be tame generators of inertia at `s.valuationSubring i`. Then some power residue symbols
`b` have the properties of `New.IsLargeLevel.SplitPlaces.PowerResidueSymbols`. Cosets act on `V`
through their representatives `out`. The proof is by Kummer theory (`New.exists_kummer_chars`) and
Artin's law.

The Greenberg–Wiles bounds on cocycle counts in this development use this statement in place of
Poitou–Tate duality. -/
theorem IsLargeLevel.SplitPlaces.exists_powerResidueSymbols (γ : ι → G)
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    [Fintype ι] (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup) :
    ∃ b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m, s.PowerResidueSymbols (V := V) γ b := by
  -- Work over the fixed field `F` of `U`, which contains the `m`-th roots of unity, with the Kummer
  -- characters `κ x` of `U`. The relations are Artin's law for a symbol `(κ y, x)`
  -- (`sum_ord_smul_kummer_frob_eq_zero`); conversely a family `f` that satisfies them gives the
  -- orders of an idele that is principal up to powers and units.
  let Q : Subgroup G := U.toOpenSubgroup.toSubgroup
  let F : IntermediateField K Ω := fixedFieldOf Q
  -- `hκ`: `ζ ^ κ x q = q r / r` whenever `r ^ m = x`. `h_idele`: for `F` totally complex and a
  -- large set `T` of primes, an idele whose Artin symbol is killed by the `κ u` of all `T`-units
  -- `u` is principal times an idele that is an `m`-th power at `T` and a unit elsewhere.
  have h_cyc (q : Q) : cyclotomicCharMod Ω m q = 1 :=
    (liftToFixedField s).cyclotomicCharMod_eq_one q ⟨⟩
  obtain ⟨κ, hκ, h_idele⟩ := exists_kummer_chars (K := F) h_cyc
  -- The symbol `b y i` is the value of `κ y` at the Frobenius `s.φ i`.
  have h_fix (y : ↥(fixedSUnits N U)) : y.val ∈ (unitsModule Q).H0 :=
    (Submodule.mem_inf.mp y.prop).right
  let b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m :=
    .mk' (fun y i ↦ (κ ⟨y, h_fix y⟩).val ⟨s.φ i, (s.isFrob i).right⟩) fun y y' ↦ funext fun i ↦
      congrArg (fun c ↦ c.val ⟨s.φ i, (s.isFrob i).right⟩)
        (κ.map_add ⟨y, h_fix y⟩ ⟨y', h_fix y'⟩)
  have hb : ∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
      (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r :=
    fun y r hr i ↦ hκ _ r hr _
  refine ⟨b, hb, fun P hP ↦ snd_eq_zero_of_snd_generators_eq_zero s hγ h_triv hP,
    fun P hP ↦ sum_symbol_smul_snd_generators_eq_zero s hγ h_triv hκ hb hP, fun h_complex ↦ ?_⟩
  exact exists_mem_trivialisedCocycles_of_sum_symbol_mul_eq_zero s hγ h_triv hκ
    (fun α hα ↦ h_idele (finite_natCast_mem _) (s.principal_sup_idelesUnitOff F le_rfl)
      (fun u ↦ u.asIdeal.mem_of_dvd s.dvd_level.natCast) α hα) hb

/-- `New.IsLargeLevel.SplitPlaces.exists_powerResidueSymbols` as one conjunction: its clauses
(a)–(d) are the four fields of `New.IsLargeLevel.SplitPlaces.PowerResidueSymbols`, in order. Here
`s.φ i` is a Frobenius element in `U` at a place over the `i`-th split prime. A pair `P` is a map
`f` on the places of `Ω` above `N` and infinity together with a continuous `z = P.snd` vanishing on
`I`, with `g f(x) = f(g x) + z g`.

Clauses (c) and (d) are an explicit substitute for the Poitou–Tate duality behind the
Greenberg–Wiles formula, for modules fixed by `U` at auxiliary split primes, pairing trivialised
cocycles with `N`-units by power residue symbols. -/
lemma IsLargeLevel.SplitPlaces.power_residue_reciprocity (γ : ι → G)
    (hγ : ∀ i : ι, IsTameGeneratorFor m (s.valuationSubring i) (γ i))
    [Fintype ι] (h_triv : V.TrivialOn U.toOpenSubgroup.toSubgroup) :
    ∃ b : IsLargeLevel.fixedSUnits N U →+ ι → ZMod m,
      -- (a) `b y i` is the `m`-th power residue symbol of the `N`-unit `y` at the `i`-th prime
      (∀ (y : ↥(fixedSUnits N U)) (r : DiscreteUnits Ω), m • r = ↑y → ∀ i : ι,
        (rootPowHom Ω m).val (b y i) = unitsRep (s.φ i) r - r) ∧
      (∀ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I,
        -- (b) on `U`, a trivialised cocycle that vanishes at all `γ i` is zero
        ((∀ i : ι, P.snd (γ i) = 0) → ∀ g ∈ U, P.snd g = 0) ∧
        -- (c) each `N`-unit `y` gives a relation between the values at the `γ i`
        ∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
          b (fixedSUnitsRep N U θ.snd y) θ.fst • V.ρ θ.snd.out⁻¹ (P.snd (γ θ.fst)) = 0) ∧
      -- (d) over a totally complex field, a family `f` with these relations comes from a cocycle
      (IsTotallyComplex (fixedFieldOf U.toOpenSubgroup.toSubgroup) →
        ∀ f : ι × G ⧸ U.toOpenSubgroup.toSubgroup → ZMod m,
          (∀ y : ↥(fixedSUnits N U), ∑ θ : ι × G ⧸ U.toOpenSubgroup.toSubgroup,
            b (fixedSUnitsRep N U θ.snd y) θ.fst * f θ = 0) →
          ∀ a : V.V, ∃ P ∈ V.trivialisedCocycles (PlaceAboveLevel N) I, ∀ i : ι,
            P.snd (γ i) = ∑ δ : G ⧸ (U.toOpenSubgroup : Subgroup G), V.ρ δ.out (f (i, δ) • a)) := by
  obtain ⟨b, h_symbols⟩ := s.exists_powerResidueSymbols γ hγ h_triv
  exact ⟨b, h_symbols.rootPowHom_apply,
    fun P hP ↦ ⟨h_symbols.snd_eq_zero_of_forall_snd_eq_zero P hP, h_symbols.sum_smul_eq_zero P hP⟩,
    fun h_complex f hf a ↦ h_symbols.exists_mem_trivialisedCocycles h_complex f hf a⟩

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerRelations
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.IsLargeLevel end GRHReadable.New.IsLargeLevel
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations at split primes and their number (Greenberg–Wiles)

Relations are families of additive maps `n i` on `M` such that `∑ i, n i (x (γ i)) = 0` for all
Selmer cocycles `x`, with `γ i` elements at auxiliary split primes. They take the place of the dual
Selmer group.

* `New.selmerZ1.card_mul_pow_le`: a bound for trivialised cocycles gives a bound for Selmer
  cocycles.
* `New.selmerZ1.exists_splitPlaces_frob_mem_coset`, `New.selmerZ1.exists_three_values`: split primes
  with Frobenius elements in given cosets, and trivialised cocycles with given values at them.
* `New.selmerZ1.card_relations_ge`: a lower bound for the number of relations.

Notions from other files:
* `New.DiscreteUnits`: The multiplicative group Ω^×, written additively. Here Ω is an algebraic
  closure of ℚ that contains each `EmbeddedNumberField` K, and a `ClosurePlace` is a finite place of
  Ω.
* `New.unitsRep`: the ℤ-linear representation of `G` on Ω^× (written additively) coming from the
  action of `G` on the field Ω by ring automorphisms.
* `New.DiscreteModule`: A discrete Γ-module over R: an R-module with the discrete topology and a
  continuous R-linear action of the topological group Γ.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U: the N-units of Ω that are
  fixed by U.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`: distinct primes `s.v i` not dividing `N`,
  each with a Frobenius element `s.φ i` in `U`, where `U` fixes the `m`-th roots of unity and
  `m ∣ N`. The set `I` is the union of the inertia groups over the other primes not dividing `N`.
* `New.DiscreteModule.trivialisedCocycles`: pairs of f : X → V and continuous z : G → V vanishing on
  I, with g f(g⁻¹x) = f(x) + z(g) for all g, x. Here X is `New.PlaceAboveLevel q`, the places of Ω
  above q and infinity.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

namespace New.selmerZ1

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.QuotientGroup _root_.NumberField.InfinitePlace _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.GRHReadable.New.IsLargeLevel _root_.Submodule _root_.Filter _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Pi _root_.Finset.Pi _root_.NeZero
variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {S : Finset (FinPlace K)} {A : FinPlace K → ClosurePlace}

/-- A prime does not divide two coprime integers. -/
lemma _root_.GRHReadable.New.natCast_notMem_of_coprime {F : Type} [Field F] [NumberField F] {v : FinPlace F}
    {p q : ℕ} (hqp : q.Coprime p) (hq : ↑q ∈ v.1) : ↑p ∉ v.1 := fun hp ↦ by
  obtain ⟨c, d, h_one⟩ : IsCoprime (q : 𝓞 F) p := hqp.cast
  refine (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top ?_
  simpa [h_one] using add_mem (v.1.mul_mem_left c hq) (v.1.mul_mem_left d hp)

/-- Let `p ≠ 0` be prime to `m` and lie in no prime of `S`, and let the primes dividing `p` be
unramified in the field of `U`. There is a multiple `q ≠ 0` of `m`, prime to `p`, that lies in all
primes of `S` and in all primes ramified in the field of `U`, and such that the primes dividing `q`
generate the class group of every number field between `K` and the field of `U`. -/
lemma exists_dvd_coprime_sup_idelesUnitOff_eq_top (U : OpenNormalSubgroup Gal(Ω/K))
    (S : Finset (FinPlace K)) (m : ℕ)
    [NeZero m] {p : ℕ} [NeZero p] (hm : m.Coprime p) (hS : ∀ v ∈ S, ↑p ∉ v.1)
    (hU : ∀ v : FinPlace K, ↑p ∈ v.1 → ∀ B : ClosurePlace, IsPlaceOver B v →
      inertiaGroup Gal(Ω/K) B ≤ U) :
    ∃ q : ℕ, NeZero q ∧ m ∣ q ∧ q.Coprime p ∧ (∀ v ∈ S, ↑q ∈ v.1) ∧
      (∀ {v : FinPlace K} {B : ClosurePlace}, ↑q ∉ v.1 → IsPlaceOver B v →
        inertiaGroup Gal(Ω/K) B ≤ U) ∧
      ∀ (F : IntermediateField K Ω) [NumberField F], F ≤ fixedFieldOf U.1.1 →
        (principalIdele (K := F)).range ⊔ idelesUnitOff {w : FinPlace F | ↑q ∈ w.1} = ⊤ := by
  -- Take the product `Q k` of the integers in `[1, k]` that are prime to `p`, with `k` large: it
  -- lies in any finite set of primes, of any number field, that do not divide `p`.
  let Q (k : ℕ) : ℕ := ∏ n ∈ Finset.Icc 1 k with n.Coprime p, n
  have dvd_large {n : ℕ} (hn : n ≠ 0) (hnp : n.Coprime p) : ∀ᶠ k : ℕ in atTop, n ∣ Q k :=
    (eventually_ge_atTop n).mono fun k hk ↦
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hn.pos, hk⟩, hnp⟩)
  have mem_large {F : Type} [Field F] [NumberField F] {T : Set (FinPlace F)} (hT : T.Finite)
      (hTp : ∀ v ∈ T, ↑p ∉ v.1) : ∀ᶠ k : ℕ in atTop, ∀ v ∈ T, ↑(Q k) ∈ v.1 := by
    refine hT.eventually_all.2 fun v hv ↦ ?_
    obtain ⟨r, -, -, hr_mem, hr, -⟩ := v.1.exists_prime_and_absNorm_eq_pow
    have hrp : r.Coprime p :=
      hr.coprime_iff_not_dvd.2 fun h ↦ hTp v hv (v.1.mem_of_dvd h.natCast hr_mem)
    exact (dvd_large hr.ne_zero hrp).mono fun k hk ↦ v.1.mem_of_dvd hk.natCast hr_mem
  -- Only finitely many fields lie between `K` and the field of `U`,
  let E : IntermediateField K Ω := fixedFieldOf U.1.1
  have : Finite (IntermediateField K E) :=
    .of_equiv _ IsGalois.intermediateFieldEquivSubgroup.toEquiv.symm
  -- and the class group of each is generated by finitely many primes that do not divide `p`.
  have class_large : ∀ᶠ k : ℕ in atTop, ∀ F ∈ range E.lift, ∀ _ : NumberField F,
      (principalIdele (K := F)).range ⊔ idelesUnitOff {w | ↑(Q k) ∈ w.1} = ⊤ := by
    refine (finite_range _).eventually_all.2 fun F _ ↦ Filter.eventually_all.2 fun _ ↦ ?_
    obtain ⟨T, hT, -, h_off, h_top⟩ :=
      exists_sup_idelesUnitOff_eq_top (K := F) finite_empty _ (finite_natCast_mem p)
    filter_upwards [mem_large hT fun v hv hp ↦ h_off v hp hv] with k hk
    exact eq_top_mono (sup_le_sup_left (idelesUnitOff_mono hk) _) h_top
  -- The finitely many primes with an inertia group outside `U` do not divide `p`.
  let bad : Set (FinPlace K) :=
    {v | ¬ ∀ B : ClosurePlace, IsPlaceOver B v → inertiaGroup Gal(Ω/K) B ≤ U}
  have h_bad : bad.Finite := finite_ramified U.1.2
  have h_bad_p : ∀ v ∈ bad, ↑p ∉ v.1 := fun v hv hp ↦ hv (hU v hp)
  obtain ⟨k, hQ_S, hQ_m, h_ram, h_class⟩ := ((mem_large S.finite_toSet hS).and
    ((dvd_large (NeZero.ne m) hm).and ((mem_large h_bad h_bad_p).and class_large))).exists
  have hQ_ne : Q k ≠ 0 := by grind [Finset.prod_ne_zero_iff]
  have hQ_coprime : (Q k).Coprime p :=
    Nat.Coprime.prod_left fun n hn ↦ (Finset.mem_filter.1 hn).2
  refine ⟨Q k, ⟨hQ_ne⟩, hQ_m, hQ_coprime, hQ_S, ?_, ?_⟩
  · intro v B hv hB
    have h_good : v ∉ bad := fun h ↦ hv (h_ram v h)
    exact not_not.mp h_good B hB
  · exact fun F hF h_le ↦ h_class F ⟨IntermediateField.restrict h_le, F.lift_restrict h_le⟩ hF

/-- There is an open normal subgroup `O` such that the action of `g` on the `m`-th roots of the
`q`-units of the fixed field of `U` (the `y` with `m • y ∈ fixedSUnits q U`) depends only on the
coset of `g` modulo `O`. -/
lemma exists_fix_roots_of_units {m : ℕ} [NeZero m] (U : OpenNormalSubgroup Gal(Ω/K)) (q : ℕ)
    [NeZero q] :
    ∃ O : OpenNormalSubgroup Gal(Ω/K), ∀ g h : Gal(Ω/K),
      (g : Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q U → unitsRep h y = unitsRep g y := by
  -- The roots form a finitely generated group: multiplication by `m` maps it into the finitely
  -- generated group of units, with kernel the `m`-th roots of unity.
  let mul : DiscreteUnits Ω →ₗ[ℤ] DiscreteUnits Ω := m • .id
  let roots : Submodule ℤ (DiscreteUnits Ω) := (fixedSUnits q U).comap mul
  have h_ker : (roots ⊓ LinearMap.ker mul).FG :=
    .of_le (fg_range (rootPowHom Ω m).val.toIntLinearMap) fun y hy ↦
      ((rootPowHom Ω m).prop.2 y).mpr hy.2
  have h_units : (fixedSUnits q U).FG :=
    Module.Finite.iff_fg.mp (dirichlet_fixedSUnits _ q U).1
  have h_image : (roots.map mul).FG := .of_le h_units (map_comap_le mul _)
  obtain ⟨t, ht⟩ : roots.FG := fg_of_fg_map_of_fg_inf_ker mul h_image h_ker
  -- An open normal subgroup `O` fixes the finitely many generators.
  have h_cont : Continuous fun p : Gal(Ω/K) × t ↦ (unitsModule Gal(Ω/K)).ρ p.1 p.2.1 :=
    (unitsModule Gal(Ω/K)).continuous.comp (continuous_id.prodMap continuous_subtype_val)
  obtain ⟨O, hO⟩ := exists_openNormalSubgroup_apply_eq h_cont
  refine ⟨O, fun g h hgh y hy ↦ LinearMap.eqOn_span (fun x hx ↦ ?_) (ht.ge hy)⟩
  have h_fix : unitsRep (g⁻¹ * h) x = x := by
    simpa using hO (g⁻¹ * h) (QuotientGroup.eq.mp hgh : g⁻¹ * h ∈ O) ⟨x, hx⟩
  -- Apply `g` to `(g⁻¹ h) x = x`.
  simpa using congrArg (unitsRep g) h_fix

/-- Let `U` fix the `m`-th roots of unity, that is, the cyclotomic character modulo `m` is trivial
on `U`, and let `p ≠ 0` be prime to `m`, lie in no prime of `S`, and have its primes unramified in
the field of `U`. There is a `q ≠ 0`, prime to `p` and in all primes of `S`, such that for every
open normal subgroup `O` there is a family of split places (`SplitPlaces`: primes of `K` not
dividing `q` with Frobenius elements `s.φ` in `U`) indexed by the cosets of `O`, none dividing
`p`, such that the Frobenius element at the coset of `g ∈ U` lies in that coset. -/
lemma exists_splitPlaces_frob_mem_coset {m : ℕ} [NeZero m] {U : OpenNormalSubgroup Gal(Ω/K)}
    (hU : ∀ g ∈ U, cyclotomicCharMod Ω m g = 1)
    (S : Finset (FinPlace K)) {p : ℕ} [NeZero p] (hmp : m.Coprime p) (hSp : ∀ v ∈ S, ↑p ∉ v.1)
    (hUp : ∀ v : FinPlace K, ↑p ∈ v.1 → ∀ B : ClosurePlace, IsPlaceOver B v →
      inertiaGroup Gal(Ω/K) B ≤ U) :
    ∃ q : ℕ, ∃ _ : NeZero q, q.Coprime p ∧
      (∀ v ∈ S, ↑q ∈ v.asIdeal) ∧
      ∀ O : OpenNormalSubgroup Gal(Ω/K), ∃ I : Set Gal(Ω/K),
        ∃ s : SplitPlaces m q I U (Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup),
        (∀ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ↑p ∉ (s.v i).1) ∧
        ∀ g ∈ U, (s.φ g : Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup) = g := by
  -- Take a large multiple `q` of `m`. Chebotarev gives, outside any finite set, a prime for each
  -- coset; repeating this makes the primes of different cosets distinct.
  obtain ⟨q, hq, hm, hqp, hS, h_unr, h_class⟩ :=
    exists_dvd_coprime_sup_idelesUnitOff_eq_top U S m hmp hSp hUp
  refine ⟨q, hq, hqp, hS, fun O ↦ ?_⟩
  let ι := Gal(Ω/K) ⧸ O.toOpenSubgroup.toSubgroup
  -- `r c ∈ U` represents the coset `c` whenever `c` meets `U`.
  let r : ι → U := invFun fun g : U ↦ ((g : Gal(Ω/K)) : ι)
  have hr (g : U) : (r g : ι) = g := apply_invFun_apply (f := fun g : U ↦ (g : ι)) (a := g)
  -- Chebotarev gives primes outside any finite set with a Frobenius element in `U` and the coset.
  have cheb (c : ι) {T : Set (FinPlace K)} (hT : T.Finite) :
      ∃ v : FinPlace K,
        ((↑q ∉ v.asIdeal ∧ ↑p ∉ v.asIdeal) ∧ v ∉ T) ∧
        ∃ (B : ClosurePlace) (φ : Gal(Ω/K)),
          IsPlaceOver B v ∧ (IsFrob B v.q φ ∧ φ ∈ U) ∧ (φ : ι) = (r c).val := by
    have h_open : IsOpen ((U : Set Gal(Ω/K)) ∩ (↑) ⁻¹' {((r c).val : ι)}) :=
      U.toOpenSubgroup.isOpen'.inter (isOpen_discrete {((r c).val : ι)})
    obtain ⟨v, hv, -, B, hB, φ, ⟨φ_mem, φ_coset⟩, hφ, -⟩ :=
      chebotarev h_open ⟨r c, (r c).prop, rfl⟩
        (((finite_natCast_mem q).union (finite_natCast_mem p)).union hT)
    exact ⟨v, (not_or.mp hv).imp_left not_or.mp, B, φ, hB, ⟨hφ, φ_mem⟩, φ_coset⟩
  -- To get distinct primes, choose a sequence `u n` of families, each avoiding the earlier ones,
  -- and take the prime for `c` from the family number `e c`.
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ι → FinPlace K, ∀ n c,
      ((↑q ∉ (u n c).asIdeal ∧ ↑p ∉ (u n c).asIdeal) ∧ u n c ∉ (u '' Set.Iio n).seq Set.univ) ∧
        ∃ (B : ClosurePlace) (φ : Gal(Ω/K)),
          IsPlaceOver B (u n c) ∧ (IsFrob B (u n c).q φ ∧ φ ∈ U) ∧ (φ : ι) = (r c).val :=
    seq_of_forall_finite_exists fun (t : Set (ι → FinPlace K)) ht ↦
      Classical.skolem.mp fun c ↦ cheb c (ht.seq finite_univ)
  choose hv B φ hB hφ φ_coset using fun c : ι ↦ hu (e c) c
  -- By the choice of `u`, the prime of `c` differs from those of all families with number below
  -- `e c`, so distinct cosets get distinct primes.
  have avoid (c : ι) : ∀ n < e c, ∀ c' : ι, u n c' ≠ u (e c) c := by
    simpa [Set.mem_seq_iff] using (hv c).2
  have u_inj : Injective fun c : ι ↦ u (e c) c := by grind [Injective]
  have hv_off (c : ι) : ↑q ∉ (u (e c) c).asIdeal ∧ ↑p ∉ (u (e c) c).asIdeal := (hv c).1
  let I : Set Gal(Ω/K) := {g | ∃ w : FinPlace K, ↑q ∉ w.asIdeal ∧
    w ∉ Set.range (fun c ↦ u (e c) c) ∧
    ∃ B : ClosurePlace, IsPlaceOver B w ∧ g ∈ inertiaGroup Gal(Ω/K) B}
  let s : SplitPlaces m q I U ι :=
    { cyclotomicCharMod_eq_one := hU
      dvd_level := hm
      v := fun c ↦ u (e c) c
      v_injective := u_inj
      level_notMem := fun c ↦ (hv_off c).left
      valuationSubring := B
      isPlaceOver := hB
      φ := φ
      isFrob := hφ
      mem_inertia_iff := fun _ ↦ Iff.rfl
      inertiaGroup_le := h_unr
      principal_sup_idelesUnitOff := h_class }
  exact ⟨I, s, fun c ↦ (hv_off c).right, fun g hg ↦ (φ_coset g).trans (hr ⟨g, hg⟩)⟩

/-- Let `M` be a `ZMod m`-module fixed by `U`, let `U` contain no complex conjugation, and let `s`
be split places for `U` (`SplitPlaces`) with Frobenius elements `s.φ`; `I` is the union of the
inertia groups above the other primes not dividing `q`. Let each `γ i` be a tame inertia generator
at level `m` (`IsTameGeneratorFor m`) at `s.valuationSubring i`, and let `s.φ j * (g * s.φ k * g⁻¹)`
act like `s.φ i` on the `m`-th roots of `fixedSUnits q U` (the `q`-units fixed by `U`). Then some
trivialised cocycle `P` exists, i.e. a continuous cocycle `P.2` vanishing on `I` and a map `P.1` on
places above `q` and infinity with `g • P.1 x = P.1 (g x) + P.2 g`, such that `P.2` has the values
`a`, `-a`, `-χ(g) g⁻¹ a` at `γ i`, `γ j`, `γ k` (added where these indices agree) and `0` at the
other `γ n`; here `χ` is the cyclotomic character modulo `m`. -/
lemma exists_three_values {m : ℕ} [NeZero m] [Module (ZMod m) M] {q : ℕ}
    {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)} {J : Type} [NeZero q] [Fintype J]
    [DecidableEq J] (s : SplitPlaces m q I U J)
    {γ : J → Gal(Ω/K)} (hγ : ∀ i : J, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    (hU : M.TrivialOn U.1.1) (hc : ∀ {c : Gal(Ω/K)}, IsComplexConj c → c ∉ U) {i j k : J}
    {g : Gal(Ω/K)} (hφ : ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q U →
      unitsRep (s.φ j * (g * s.φ k * g⁻¹)) y = unitsRep (s.φ i) y) (a : M) :
    ∃ P ∈ M.trivialisedCocycles (PlaceAboveLevel q) I, ∀ n : J, P.2 (γ n) =
      (if n = i then a else 0) - (if n = j then a else 0) -
        if n = k then (cyclotomicCharMod Ω m g).1 • M.ρ g⁻¹ a else 0 := by
  classical
  -- `b y i` is the power residue symbol: by `hb`, the root of unity with exponent `b y i` is
  -- `φ i x - x` whenever `m • x = y`. A linear relation `f` among the symbols of all units gives a
  -- cocycle with values read off from `f`.
  obtain ⟨b, hb, -, exists_cocycle⟩ := s.power_residue_reciprocity γ hγ hU
  -- A real place of the field of `U` would give a complex conjugation in `U`.
  have h_complex : IsTotallyComplex (fixedFieldOf (K := K) U.1.1) :=
    ⟨fun w ↦ not_isReal_iff_isComplex.1 fun hw ↦
      have ⟨⟨_, hc_mem⟩, hc_conj⟩ := exists_isComplexConj U.1.1 hw
      hc hc_conj hc_mem⟩
  -- With `m • x = y`: `φ i x - x = (φ j x - x) + φ j g (φ k g⁻¹ x - g⁻¹ x)`, and `φ j * g` acts on
  -- roots of unity by `cyclotomicCharMod Ω m (φ j * g) = cyclotomicCharMod Ω m g`.
  have symbol (y : fixedSUnits q U) :
      b y i = b y j + cyclotomicCharMod Ω m g * b (fixedSUnitsRep q U (↑g)⁻¹ y) k := by
    obtain ⟨x, hx⟩ : ∃ x : DiscreteUnits Ω, m • x = y := y.1.exists_nsmul (ne m)
    have hgx : m • unitsRep g⁻¹ x = fixedSUnitsRep q U (↑g)⁻¹ y := by rw [← map_nsmul, hx]; rfl
    have h_char : cyclotomicCharMod Ω m (s.φ j * g) = cyclotomicCharMod Ω m g := by
      rw [map_mul, s.cyclotomicCharMod_eq_one (s.φ j) (s.isFrob j).2, one_mul]
    apply (rootPowHom Ω m).2.1
    rw [← h_char, map_add, map_cyclotomicCharMod_mul, hb y x hx, hb y x hx, hb _ _ hgx,
      ← hφ x (by simp [hx])]
    simp
  let χ : ZMod m := cyclotomicCharMod Ω m g
  let f : J × (Gal(Ω/K) ⧸ U.1.1) → ZMod m :=
    Pi.single (i, 1) 1 - Pi.single (j, 1) 1 - Pi.single (k, (g : Gal(Ω/K) ⧸ U.1.1)⁻¹) χ
  -- By `symbol`, `f` is a relation; so `P.2 (γ n) = ∑ δ, δ (f (n, δ) • a)` for some cocycle `P`.
  -- (The finite sum over `J × (Gal(Ω/K) ⧸ U)` in the relation is evaluated by `simp`.)
  obtain ⟨P, hP, P_val⟩ := exists_cocycle h_complex f
    (fun y ↦ by simp [f, χ, mul_comm (b _ _), sub_mul, symbol y, single_apply]) a
  refine ⟨P, hP, fun n ↦ ?_⟩
  -- The representative of the coset of `x` acts on `M` as `x` does.
  have out_act (x : Gal(Ω/K)) (b : M) : M.ρ (x : Gal(Ω/K) ⧸ U.1.1).out b = M.ρ x b := by
    obtain ⟨u, hu⟩ := mk_out_eq_mul U.1.1 x
    simp [hu, hU u u.2]
  -- In the sum over cosets only the coset of `1` and, for `k`, that of `g⁻¹` contribute.
  simp [P_val, f, χ, Pi.single_apply, apply_ite (M.ρ _), ite_and, ← mk_inv, ← mk_one, out_act,
    ZMod.map_smul, sub_smul]

/-- Let `M` be unramified outside `S`, let complex conjugations act trivially on `M`, let `A v` lie
over `v`, and let `L v` contain the local coboundaries for `v ∈ S`. If `q` lies in every prime of
`S`, the part `P.2` of a cocycle `P` trivialised above `q` and infinity and zero on the inertia set
`I` of `s` is a Selmer cocycle (in `L v` at each `v ∈ S`, zero at complex conjugations) that may
ramify at the split primes of `s`. -/
lemma trivialised_mem_selmer (hu : ∀ g ∈ inertiaAbove (S : Set (FinPlace K))ᶜ, M.ρ g = 1)
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
    (hL : ∀ v ∈ S, (coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ).range ≤ L v)
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m] {q : ℕ}
    {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
    {J : Type} (s : SplitPlaces m q I U J) (hS : ∀ v ∈ S, ↑q ∈ v.1)
    {P : (PlaceAboveLevel q → M) × (Gal(Ω/K) → M)}
    (hP : P ∈ M.trivialisedCocycles (PlaceAboveLevel q) I) :
      P.2 ∈ selmerZ1 M S A L (range s.v) := by
  -- On the stabiliser of a place `x` the cocycle is the coboundary of `P.1 x`.
  have ⟨_, h_triv, h_inertia⟩ := hP
  have cob (x : PlaceAboveLevel q) (g : Gal(Ω/K)) (hg : g • x = x) :
      M.ρ g (P.1 x) - P.1 x = P.2 g := by rw [h_triv g x, hg, add_sub_cancel_left]
  refine ⟨⟨trivialisedCocycles.snd_mem_Z1 hP, fun g ⟨v, hv, B, hB, hg⟩ ↦ ?_⟩, fun v hv ↦ ?_,
    fun c ⟨j, hj⟩ ↦ ?_⟩
  · by_cases hq : ↑q ∈ v.1
    · -- Above `q` and outside `S`, inertia acts trivially, so the coboundary vanishes.
      have h_fix : M.ρ g = 1 := hu g ⟨v, fun h ↦ hv (.inl h), B, hB, hg⟩
      simp [← cob (.inl ⟨B, hB.valuation_natCast_lt_one_iff.2 hq⟩) g
        (congrArg Sum.inl (Subtype.ext hg.1)), h_fix]
    · exact h_inertia g ((s.mem_inertia_iff g).2 ⟨v, hq, fun h ↦ hv (.inr h), B, hB, hg⟩)
  · -- At `v ∈ S` it is a coboundary.
    exact hL v hv ⟨P.1 (.inl ⟨A v, (hA v).valuation_natCast_lt_one_iff.2 (hS v hv)⟩),
      funext fun ⟨g, hg⟩ ↦ cob _ g (congrArg Sum.inl (Subtype.ext hg))⟩
  · -- A complex conjugation fixes an infinite place and acts trivially.
    have c_fix : c • InfinitePlace.mk j = .mk j :=
      (mem_stabilizer_mk_iff ..).2 (.inr (RingHom.ext hj).symm)
    simp [← cob (.inr (.mk j)) c (congrArg Sum.inr c_fix), hcM ⟨j, hj⟩]

end New.selmerZ1
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.Relations
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.IsLargeLevel end GRHReadable.New.IsLargeLevel
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations at split primes

Let `M` be a discrete Galois module with local conditions at a finite set `S` of primes; `Z(P)`
(`cocycles P`) is the group of cocycles allowed at each prime of `S`, zero at complex conjugations,
unramified outside `S ∪ P`. A relation is a function on an open normal subgroup `U` with values in
the dual of `M` that has the properties of the restriction of a dual cocycle, among them the
reciprocity law at primes that are split for `U`. The module of relations takes the place of the
dual Selmer group: at a split prime where the relation `y` is unramified, `y(φ)(z(γ))` is the local
pairing of `y` with a cocycle `z`.

* `New.SplitPrime`, `New.RelationSetting`: split primes, and the module with its local conditions.
* `New.RelationSetting.relations`: the relations off a finite set `T`; there are finitely many if
  `M` is finite.
* `New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations`: one family of split primes
  gives relations at all split primes.
* `New.RelationSetting.exists_card_cocycles_le`: a lower bound for the number of relations.

Notions from other files:
* `New.IsLargeLevel.SplitPlaces`: a family `s` of distinct primes `s.v i` prime to a level `q`, with
  Frobenius elements `s.φ i` in `U` at places `s.valuationSubring i` above `s.v i`; inertia at the
  primes prime to `q` lies in `U`, and `I` is the union of the inertia groups above those primes not
  in the family. Its property `FrobeniiDetectRoots` says that an `m`-th root of a `q`-unit of the
  field of `U` that all `s.φ i` fix is fixed by `U`.
* `New.IsLargeLevel.fixedSUnits q U`: the `q`-units of the field of `U`; `New.unitsRep` is the
  Galois action on `Ωˣ`, written additively.
* `New.cyclotomicCharMod`: the cyclotomic character modulo `m`.

## Relation to the literature

Part of a known result: Greenberg–Wiles formula, as a lower bound for the dual side. See
`Lib.ClassField.GreenbergWiles.CocycleCounts`. Source: Darmon, Diamond, Taylor, Fermat's Last
Theorem, Theorem 2.19; the case that is used is proved here.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.commutatorElement

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]

namespace RelationSetting

variable {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

lemma cocycles_mono : Monotone D.cocycles := fun _ _ hP _ ⟨⟨hz_cocycle, hz_unram⟩, hz_local⟩ ↦
  ⟨⟨hz_cocycle, fun τ ⟨v, hv, hτ⟩ ↦
    hz_unram τ ⟨v, fun h ↦ hv (Set.union_subset_union_right _ hP h), hτ⟩⟩, hz_local⟩

include D in
lemma val_one_nsmul (a : M) : (1 : ZMod m).val • a = a := by
  let : Module (ZMod m) M := AddCommGroup.zmodModule D.nsmul_eq_zero
  simp [← Nat.cast_smul_eq_nsmul (ZMod m)]

section Family

open _root_.GRHReadable.New.IsLargeLevel _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- Let the primes of `S` divide `q`. A cocycle in `Z(P)` vanishes at a tame generator at the split
prime `s.v i` when `s.v i ∉ P`, since it is unramified there. -/
lemma apply_eq_zero_of_notMem (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) {I : Set Gal(Ω/K)}
    {J : Type} (s : SplitPlaces m q I D.subgroup J) {i : J} {γ : Gal(Ω/K)}
    (hγ : IsTameGeneratorFor (K := K) m (s.valuationSubring i) γ) {P : Set (FinPlace K)}
    {z : Gal(Ω/K) → M} (hz : z ∈ D.cocycles P) (hi : s.v i ∉ P) : z γ = 0 := by
  obtain ⟨⟨-, hz_unram⟩, -⟩ := hz
  obtain ⟨hγ_inertia, -⟩ := hγ
  have hi_notMem_S : s.v i ∉ D.localPrimes := fun h ↦ s.level_notMem i (hS _ h)
  exact hz_unram γ
    ⟨s.v i, not_or_intro hi_notMem_S hi, s.valuationSubring i, s.isPlaceOver i, hγ_inertia⟩

/-- Let the primes of `S` divide `q`, let the split primes `s` have tame generators `γ n`, and let
`s.φ j * (g * s.φ k * g⁻¹)` act like `s.φ i` on the `m`-th roots of the `q`-units fixed by `U`.
Then some cocycle in `Z(range s.v)` has the values `a`, `-a`, `-cyc(g) g⁻¹ a` at `γ i`, `γ j`,
`γ k` (added where indices coincide) and `0` at the other `γ n`. -/
lemma exists_cocycle_three_values (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) {I : Set Gal(Ω/K)}
    {J : Type} [Fintype J] [DecidableEq J] (s : SplitPlaces m q I D.subgroup J) {γ : J → Gal(Ω/K)}
    (hγ : ∀ i : J, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i)) {i j k : J}
    {g : Gal(Ω/K)}
    (hφ : ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup →
      unitsRep (s.φ j * (g * s.φ k * g⁻¹)) y = unitsRep (s.φ i) y) (a : M) :
    ∃ z ∈ D.cocycles (range s.v), ∀ n : J, z (γ n) =
      (if n = i then a else 0) - (if n = j then a else 0) -
        if n = k then (cyclotomicCharMod Ω m g : ZMod m).val • M.ρ g⁻¹ a else 0 := by
  let : Module (ZMod m) M := AddCommGroup.zmodModule D.nsmul_eq_zero
  obtain ⟨⟨P₀, z⟩, hP, z_val⟩ := selmerZ1.exists_three_values s hγ D.apply_eq_of_mem
    D.notMem_of_isComplexConj hφ a
  refine ⟨z, selmerZ1.trivialised_mem_selmer D.unramified D.isPlaceOver D.allowed D.coboundary_le
    D.ρ_eq_one_of_isComplexConj s hS hP, fun n ↦ ?_⟩
  simpa [← Nat.cast_smul_eq_nsmul (ZMod m)] using z_val n

/-- Let the primes of `S` divide `q`, let the split primes `s` be indexed by the cosets of `O`, and
let `ν`, a character of `M` for each coset of `O`, kill the values at their tame generators `γ i` of
the cocycles in `Z(range s.v)`. If `s.φ j * (g * s.φ k * g⁻¹)` acts like `s.φ i` on the `m`-th roots
of the `q`-units fixed by `U`, then `ν i = ν j + cyc(g) · (ν k ∘ g⁻¹)`. -/
lemma form_eq_add (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    {i j k : Gal(Ω/K) ⧸ O.toSubgroup} {g : Gal(Ω/K)}
    (hφ : ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup →
      unitsRep (s.φ j * (g * s.φ k * g⁻¹)) y = unitsRep (s.φ i) y) (a : M) :
    ν i a = ν j a + (cyclotomicCharMod Ω m g : ZMod m).val • ν k (M.ρ g⁻¹ a) := by
  classical
  obtain ⟨z, hz, z_val⟩ := D.exists_cocycle_three_values hS s hγ hφ a
  -- Substitute the values of `z` into `∑ n, ν n (z (γ n)) = 0`.
  simpa [z_val, apply_ite (ν _), sub_eq_iff_eq_add'] using hν z hz

/-- Let the primes of `S` divide `q`, let elements in one coset of `O` act alike on the `m`-th roots
of the `q`-units fixed by `U`, let the split primes `s` be indexed by the cosets of `O`, let the
Frobenius element at the coset of `g ∈ U` lie in that coset, and let `ν` kill the values at the tame
generators `γ i` of the cocycles in `Z(range s.v)`. Then the coefficient of `ν` at the trivial coset
is zero. -/
lemma form_one_eq_zero (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    (a : M) : ν 1 a = 0 := by
  have h_coset : (s.φ 1 : Gal(Ω/K) ⧸ O.toSubgroup) = ↑(s.φ 1 * (1 * s.φ 1 * 1⁻¹)) := by
    simpa using φ_coset 1
  have h_add : ν 1 a = ν 1 a + ν 1 a := by
    simpa [← map_nsmul, D.val_one_nsmul] using D.form_eq_add hS hγ hν (hO _ _ h_coset) a
  exact left_eq_add.1 h_add

/-- Let the primes of `S` divide `q`, let elements in one coset of `O` act alike on the `m`-th roots
of the `q`-units fixed by `U`, let the split primes `s` be indexed by the cosets of `O` with
`s.φ g ∈ g O` for `g ∈ U`, and let `ν` kill the values at the tame generators `γ i` of the cocycles
in `Z(range s.v)`. Then the coefficient of `ν` at the coset of an element `τ` of the inertia group
at a place `A` above a prime `v` that does not divide `q` is zero. -/
lemma form_eq_zero_of_mem_inertiaGroup (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    {v : FinPlace K} (hv : ↑q ∉ v.asIdeal) {A : ClosurePlace} (hA : IsPlaceOver A v)
    {τ : Gal(Ω/K)} (hτ : τ ∈ inertiaGroup Gal(Ω/K) A) (a : M) : ν τ a = 0 := by
  -- `τ` lies in `U` and fixes the `m`-th roots of the `q`-units, as `s.φ 1` does.
  have φ_one : s.φ 1 ∈ O.toSubgroup := by simpa using φ_coset 1
  have hτU : τ ∈ D.subgroup := s.inertiaGroup_le hv hA hτ
  have hm_notMem : ↑m ∉ v.asIdeal := hv ∘ v.asIdeal.mem_of_dvd s.dvd_level.natCast
  have τ_fix (y : DiscreteUnits Ω) (hy : m • y ∈ fixedSUnits q D.subgroup) : unitsRep τ y = y := by
    obtain ⟨hy_units, hy_fixed⟩ := hy
    have hy_fix : τ • ((m • y).toMul : Ω) = (m • y).toMul :=
      congrArg (fun x : DiscreteUnits Ω ↦ (x.toMul : Ω)) (hy_fixed ⟨τ, hτU⟩)
    exact DiscreteUnits.ext <| Cohomology.inertia_fixes_root_of_unit hτ
      (hA.valuation_natCast_eq_one_iff.2 hm_notMem) (by simp)
      (hy_units A (hA.valuation_natCast_eq_one_iff.2 hv)) hy_fix
  have hφ (y : DiscreteUnits Ω) (hy : m • y ∈ fixedSUnits q D.subgroup) :
      unitsRep (s.φ 1 * (1 * s.φ 1 * 1⁻¹)) y = unitsRep (s.φ τ) y := by
    have h_coset : ((s.φ 1 * (1 * s.φ 1 * 1⁻¹) : Gal(Ω/K)) : Gal(Ω/K) ⧸ O.toSubgroup) =
        ↑(1 : Gal(Ω/K)) := by simp [φ_one]
    rw [← hO _ _ (φ_coset τ hτU) y hy, τ_fix y hy, ← hO _ _ h_coset y hy]
    simp
  simpa [D.form_one_eq_zero hS hO φ_coset hγ hν] using D.form_eq_add hS hγ hν hφ a

/-- In the relation setting `D` (with `M` killed by `m`, the subgroup `U`, and local conditions at
the finite set `S`), write `Z(P)` for the cocycles that are allowed at each prime of `S`, vanish at
complex conjugations and are unramified outside `S ∪ P`. Let the primes of `S` divide `q`, let
elements in one coset of `O` act alike on the `m`-th roots of the `q`-units fixed by `U`, let the
split primes `s` be indexed by the cosets of `O` with `s.φ g ∈ g O` for `g ∈ U`, and let `ν` kill
the values at the tame generators `γ i` of the cocycles in `Z(range s.v)`. Then for any family `p`
of distinct split primes, prime to `q` and different from those of `s`, and any cocycle `x` in `Z`
of the primes of `p`, we have `∑ j, ν (p j).frob (x (p j).tameGenerator) = 0` (`ν` taken at the
coset of `(p j).frob` modulo `O`). -/
lemma form_sum_eq_zero (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    {J : Type} [Fintype J] (p : J → SplitPrime m D.subgroup)
    (p_inj : Injective fun j : J ↦ (p j).prime) (p_notMem : ∀ j : J, ↑q ∉ (p j).prime.asIdeal)
    (p_ne : ∀ (i : Gal(Ω/K) ⧸ O.toSubgroup) (j : J), s.v i ≠ (p j).prime) {x : Gal(Ω/K) → M}
    (hx : x ∈ D.cocycles (range fun j : J ↦ (p j).prime)) : ∑ j : J,
      ν (p j).frob (x (p j).tameGenerator) = 0 := by
  classical
  -- Join the primes `p j` to the family `s` and move the ramification of `x` from `p j` to the
  -- primes of `s` at the coset of its Frobenius element and at `1`, where `ν` is zero.
  have φ_one : s.φ 1 ∈ O.toSubgroup := by simpa using φ_coset 1
  let s' : SplitPlaces m q _ D.subgroup ((Gal(Ω/K) ⧸ O.toSubgroup) ⊕ J) :=
    { s with
      v := Sum.elim s.v fun j ↦ (p j).prime
      v_injective := s.v_injective.sumElim p_inj p_ne
      level_notMem := Sum.forall.2 ⟨s.level_notMem, p_notMem⟩
      valuationSubring := Sum.elim s.valuationSubring fun j ↦ (p j).place
      isPlaceOver := Sum.forall.2 ⟨s.isPlaceOver, fun j ↦ (p j).isPlaceOver⟩
      φ := Sum.elim s.φ fun j ↦ (p j).frob
      isFrob := Sum.forall.2 ⟨s.isFrob, fun j ↦ ⟨(p j).isFrob, (p j).frob_mem⟩⟩
      mem_inertia_iff _ := Iff.rfl }
  have hγ' : ∀ n : (Gal(Ω/K) ⧸ O.toSubgroup) ⊕ J,
      IsTameGeneratorFor (K := K) m (s'.valuationSubring n)
        (Sum.elim γ (fun j ↦ (p j).tameGenerator) n) :=
    Sum.forall.2 ⟨hγ, fun j ↦ (p j).isTameGeneratorFor⟩
  have move (j : J) : ∃ z ∈ D.cocycles (range s'.v),
      (∀ b : J, z (p b).tameGenerator = if b = j then x (p j).tameGenerator else 0) ∧
        ∑ i, ν i (z (γ i)) = -ν (p j).frob (x (p j).tameGenerator) := by
    have h_coset : (s'.φ (.inr j) : Gal(Ω/K) ⧸ O.toSubgroup) =
        ↑(s'.φ (.inl (p j).frob) * (1 * s'.φ (.inl 1) * 1⁻¹)) := by
      simp [s', φ_coset, (p j).frob_mem, φ_one]
    obtain ⟨z, hz, z_val⟩ := D.exists_cocycle_three_values hS s' hγ' (hO _ _ h_coset)
      (x (p j).tameGenerator)
    have z_γ (i : Gal(Ω/K) ⧸ O.toSubgroup) : z (γ i) =
        -(if i = (p j).frob then x (p j).tameGenerator else 0) -
          if i = 1 then (1 : ZMod m).val • x (p j).tameGenerator else 0 := by
      simpa using z_val (.inl i)
    exact ⟨z, hz, fun b ↦ by simpa using z_val (.inr b),
      by simp [z_γ, apply_ite (ν _), D.form_one_eq_zero hS hO φ_coset hγ hν]⟩
  choose z z_mem z_at_p ν_sum_z using move
  -- `x - ∑ j, z j` vanishes at the tame generators of the `p j`, so it is unramified there.
  have diff_mem : x - ∑ j, z j ∈ D.cocycles (range s.v) := by
    obtain ⟨⟨cocycle, unram⟩, rest⟩ : x - ∑ j, z j ∈ D.cocycles (range s'.v) :=
      sub_mem (D.cocycles_mono (by simp [s']) hx) (sum_mem fun j _ ↦ z_mem j)
    refine ⟨⟨cocycle, fun τ ⟨w, hw, B, hB, hτ⟩ ↦ ?_⟩, rest⟩
    by_cases hwp : w ∈ range fun j ↦ (p j).prime
    · obtain ⟨j, hj⟩ := hwp
      let : Module (ZMod m) M := AddCommGroup.zmodModule D.nsmul_eq_zero
      exact s'.apply_inertia_eq_zero (V := M) hB (i := .inr j) hj (p j).isTameGeneratorFor
        ⟨x - ∑ b, z b, cocycle⟩ D.apply_eq_of_mem (by simp [z_at_p]) hτ
    · exact unram τ ⟨w, by simpa [s', hwp] using hw, B, hB, hτ⟩
  have x_γ (i : Gal(Ω/K) ⧸ O.toSubgroup) : x (γ i) = 0 :=
    D.apply_eq_zero_of_notMem hS s (hγ i) hx fun ⟨j, hj⟩ ↦ p_ne i j hj.symm
  calc ∑ j, ν (p j).frob (x (p j).tameGenerator) = -∑ j, ∑ i, ν i (z j (γ i)) := by simp [ν_sum_z]
    _ = ∑ i, ν i ((x - ∑ j, z j) (γ i)) := by
      rw [sum_comm]
      simp [x_γ]
    _ = 0 := hν _ diff_mem

/-- Let the primes of `S` (of `D`) divide `q`, let elements in one coset of `O` act alike on the
`m`-th roots of the `q`-units fixed by `U`, and let the split primes `s` be indexed by the cosets of
`O` with `s.φ g ∈ g O` for `g ∈ U`. Let `ν` kill the values at the tame generators `γ i` of the
cocycles in `Z(range s.v)`, which are allowed on `S`, zero at complex conjugations, and unramified
off `S` and the `s.v i`. Then `g ↦ ν (g O)` on `U`, zero off `U`, is a relation off any finite `T`
containing the primes dividing `q` and those of `s`: a continuous equivariant map to `Hom(M, ℚ/ℤ)`,
unramified off `T`, whose Frobenius values give linear relations among cocycle values at tame
generators. -/
lemma isRelation_ite_form (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    [DecidablePred (· ∈ D.subgroup)] {T : Finset (FinPlace K)}
    (hqT : ∀ v : FinPlace K, ↑q ∈ v.asIdeal → v ∈ T)
    (hsT : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, s.v i ∈ T) :
    D.IsRelation T fun g : Gal(Ω/K) ↦ if g ∈ D.subgroup then ν g else 0 := by
  have ν_conj (g : Gal(Ω/K)) {a b : Gal(Ω/K)} (ha : a ∈ D.subgroup) (hb : b ∈ D.subgroup) (x : M) :
      ν ↑(a * (g * b * g⁻¹)) x = ν a x + (cyclotomicCharMod Ω m g : ZMod m).val • ν b
        (M.ρ g⁻¹ x) := by
    refine D.form_eq_add hS hγ hν (hO _ _ ?_) x
    rw [φ_coset _ (mul_mem ha (D.subgroup.isNormal'.conj_mem b hb g))]
    simp [φ_coset, ha, hb]
  refine
    { isLocallyConstant := ?_
      eq_zero_of_notMem := fun g hg ↦ ite_eq_right hg
      map_mul := fun a ha b hb ↦ ?_
      map_conj := fun g u hu a ↦ ?_
      unramified := fun τ ⟨v, hv, A, hA, hτ⟩ ↦ ?_
      sum_eq_zero := fun p p_inj hp x hx ↦ ?_ }
  · -- The function depends only on the cosets of `g` modulo `U` and `O`.
    let f (c : (Gal(Ω/K) ⧸ D.subgroup.toSubgroup) × (Gal(Ω/K) ⧸ O.toSubgroup)) :
      CharacterModule M :=
      if c.1 = 1 then ν c.2 else 0
    have h_eq (g : Gal(Ω/K)) : (if g ∈ D.subgroup then ν g else 0) = f (g, g) :=
      if_congr (QuotientGroup.eq_one_iff g).symm rfl rfl
    rw [funext h_eq]
    exact .comp ((IsLocallyConstant.iff_continuous _).2 (by fun_prop)) f
  · ext x
    simp only [ha, hb, mul_mem ha hb, ite_true]
    change ν ↑(a * b) x = ν a x + ν b x
    simpa [← map_nsmul, D.val_one_nsmul] using ν_conj 1 ha hb x
  · have h_conj : g * u * g⁻¹ ∈ D.subgroup := D.subgroup.isNormal'.conj_mem u hu g
    simpa [hu, h_conj, D.form_one_eq_zero hS hO φ_coset hγ hν] using ν_conj g D.subgroup.one_mem hu
      a
  · have ν_τ : ν τ = 0 :=
      DFunLike.ext _ _ (D.form_eq_zero_of_mem_inertiaGroup hS hO φ_coset hγ hν
        (fun h ↦ hv (hqT v h)) hA hτ)
    simp [ν_τ]
  · simp only [(p _).frob_mem, ite_true]
    exact D.form_sum_eq_zero hS hO φ_coset hγ hν p p_inj (fun j h ↦ hp j (hqT _ h))
      (fun i j h ↦ hp j (by simpa [← h] using hsT i)) hx

/-- Let the primes of `S` divide `q`, let elements in one coset of `O` act alike on the `m`-th roots
of the `q`-units fixed by `U`, let the split primes `s` be indexed by the cosets of `O` with
`s.φ g ∈ g O` for `g ∈ U`, and let `ν` kill the values at the tame generators `γ i` of the cocycles
in `Z(range s.v)`. Then the coefficient of `ν` at the coset of the Frobenius element `s.φ i` is the
coefficient at `i`. -/
lemma form_frobenius_eq (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal)
    {O : OpenNormalSubgroup Gal(Ω/K)} [Fintype (Gal(Ω/K) ⧸ O.toSubgroup)]
    (hO : ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
      ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y)
    {I : Set Gal(Ω/K)} {s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)}
    (φ_coset : ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g)
    {γ : Gal(Ω/K) ⧸ O.toSubgroup → Gal(Ω/K)}
    (hγ : ∀ i : Gal(Ω/K) ⧸ O.toSubgroup, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i))
    {ν : Gal(Ω/K) ⧸ O.toSubgroup → CharacterModule M}
    (hν : ∀ z ∈ D.cocycles (range s.v),
      ∑ i : Gal(Ω/K) ⧸ (O.toOpenSubgroup : Subgroup Gal(Ω/K)), ν i (z (γ i)) = 0)
    (i : Gal(Ω/K) ⧸ O.toSubgroup) : ν (s.φ i) = ν i := by
  -- Compare the coefficients at `i`, at the coset of `s.φ i` and at `1`.
  have φ_one : s.φ 1 ∈ O.toSubgroup := by simpa using φ_coset 1
  obtain ⟨-, hi_mem⟩ := s.isFrob i
  have hi : (s.φ i : Gal(Ω/K) ⧸ O.toSubgroup) = ↑(s.φ (s.φ i) * (1 * s.φ 1 * 1⁻¹)) := by
    simp [φ_coset, hi_mem, φ_one]
  ext a
  simp [D.form_eq_add hS hγ hν (hO _ _ hi), D.form_one_eq_zero hS hO φ_coset hγ hν]

end Family

open _root_.GRHReadable.New.IsLargeLevel in
/-- One family of split primes gives relations at all split primes. Let `p` be a natural number
that can be avoided. There are a level `q`, a finite family `s` of split primes with Frobenius
elements `s.φ i` and tame generators `γ i`, and a finite set `T ⊇ S` of primes not dividing `p`,
such that every linear form `ν` that kills the values at the `γ i` of the cocycles in
`Z(range s.v)` consists of the values of a relation off `T` at the `s.φ i`. Moreover the primes of
`S` divide `q`, and an `m`-th root of a `q`-unit of the field of `U` that all `s.φ i` fix is fixed
by `U`. The set `I` is the union of the inertia groups above the primes that are prime to `q` and
not in the family. The proof rests on Artin's reciprocity law for Kummer characters of units, in
place of the reciprocity law for local pairings. -/
theorem exists_splitPlaces_forall_exists_mem_relations_oai {p : ℕ} [NeZero p] (hp : D.Avoids p) :
    ∃ (q : ℕ) (_ : NeZero q) (ι : Type) (_ : Fintype ι) (I : Set Gal(Ω/K))
      (s : SplitPlaces m q I D.subgroup ι) (γ : ι → Gal(Ω/K)) (T : Finset (FinPlace K)),
      -- (a) the primes of `S` divide `q`
      (∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) ∧
      -- (b) `T` contains `S`
      D.localPrimes ⊆ T ∧
      -- (c) no prime of `T` divides `p`
      (∀ v ∈ T, ↑p ∉ v.asIdeal) ∧
      -- (d) `U` fixes the `m`-th roots of `q`-units of its field that all `s.φ i` fix
      s.FrobeniiDetectRoots ∧
      -- (e) `γ i` is a tame generator of inertia at the `i`-th prime
      (∀ i : ι, IsTameGeneratorFor (K := K) m (s.valuationSubring i) (γ i)) ∧
      -- (f) a form that kills the values of the cocycles at the `γ i` comes from a relation off `T`
      ∀ ν : ι → CharacterModule M,
        (∀ z ∈ D.cocycles (Set.range s.v), ∑ i : ι, ν i (z (γ i)) = 0) →
        ∃ y ∈ D.relations T, ∀ i : ι, y (s.φ i) = ν i := by
  classical
  -- Take `q` large, `O` open normal fixing the `m`-th roots of the `q`-units fixed by `U`, and one
  -- split prime for each coset of `O`, with Frobenius element in that coset if it meets `U`.
  obtain ⟨q, hq, hqp, hS, exists_spl⟩ := selmerZ1.exists_splitPlaces_frob_mem_coset
    D.cyclotomicCharMod_eq_one D.localPrimes
    hp.coprime hp.notMem hp.inertiaGroup_le
  obtain ⟨O, hO⟩ : ∃ O : OpenNormalSubgroup Gal(Ω/K),
      ∀ g h : Gal(Ω/K), (g : Gal(Ω/K) ⧸ O.toSubgroup) = h →
        ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits q D.subgroup → unitsRep h y = unitsRep g y :=
    selmerZ1.exists_fix_roots_of_units D.subgroup q
  let : Fintype (Gal(Ω/K) ⧸ O.toSubgroup) := ofFinite _
  obtain ⟨I, s, hsp, φ_coset⟩ : ∃ (I : Set Gal(Ω/K))
      (s : SplitPlaces m q I D.subgroup (Gal(Ω/K) ⧸ O.toSubgroup)),
      (∀ i : Gal(Ω/K) ⧸ O.toSubgroup, ↑p ∉ (s.v i).asIdeal) ∧
      ∀ g ∈ D.subgroup, (s.φ g : Gal(Ω/K) ⧸ O.toSubgroup) = g := exists_spl O
  have exists_tame (i : Gal(Ω/K) ⧸ O.toSubgroup) :
      ∃ γ : Gal(Ω/K), IsTameGeneratorFor (K := K) m (s.valuationSubring i) γ :=
    exists_isTameGeneratorFor Gal(Ω/K) m (s.isPlaceOver i)
  choose γ hγ using exists_tame
  -- `T` consists of the primes dividing `q` and the primes of the family.
  let T : Finset (FinPlace K) :=
    ((finite_natCast_mem (K := K) q).union (Set.finite_range s.v)).toFinset
  have hqT (v : FinPlace K) (hv : ↑q ∈ v.asIdeal) : v ∈ T := by simp [T, hv]
  have hsT (i : Gal(Ω/K) ⧸ O.toSubgroup) : s.v i ∈ T := by simp [T]
  have hTp (v : FinPlace K) (hv : v ∈ T) : ↑p ∉ v.asIdeal := by
    obtain hqv | ⟨i, rfl⟩ : ↑q ∈ v.asIdeal ∨ v ∈ Set.range s.v := by simpa [T] using hv
    · exact natCast_notMem_of_coprime hqp hqv
    · exact hsp i
  have h_detect : s.FrobeniiDetectRoots := fun y hy h_fix g hg ↦ by
    -- `g ∈ U` acts on `y` as the Frobenius element in its coset.
    rw [hO _ _ (φ_coset g hg) y hy, h_fix]
  refine ⟨q, hq, _, inferInstance, I, s, γ, T, hS, fun v hv ↦ hqT v (hS v hv), hTp, h_detect, hγ,
    fun ν hν ↦ ?_⟩
  -- The relation is `g ↦ ν (g O)` on `U`; its value at each Frobenius element is the one of `ν`.
  refine ⟨_, D.isRelation_ite_form hS hO φ_coset hγ hν hqT hsT, fun i ↦ ?_⟩
  obtain ⟨-, hi_mem⟩ := s.isFrob i
  simp only [ite_eq_left hi_mem, D.form_frobenius_eq hS hO φ_coset hγ hν i]

end RelationSetting

end New

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations_oai := @GRHReadable.New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations_oai
