-- Prove2me | solution 1 for GRHReadable.New.Lift.KummerChart.PairingSide.killsCokernel_zero_zero_of_small_jumps
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:49:16.744095+00:00
-- url     : https://prove2.me/submissions/1e93ff8d-e29a-4329-8274-954676f79cf1

import Mathlib
import Definitions.hex_b8.hex_b8.Def_GRHReadableT124
import Theorems.hex_79.hex_b0.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_exists_z_pow_mem_liftIdeal

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CupProductBound
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- Nakayama at one letter: if `p ^ κ` lies in `S.liftIdeal (p ^ (κ + 1)) 0 i`, then `p ^ κ` kills
the cokernel at `i`. -/
lemma killsCokernel_of_p_pow_mem_liftIdeal {S : PairingSide O} {κ : ℕ} {i : Letter}
    (h_mem : (p : Ainf) ^ κ ∈ S.liftIdeal (p ^ (κ + 1)) 0 i) : S.KillsCokernel i κ 0 := by
  simpa [KillsCokernel] using liftIdeal_le_of_p_pow_mem h_mem h_mem

/-! ### Frobenius and the ideals -/

/-! ### Monomials in p, z and E that lie in the ideals -/

/-- Let `S` be a pairing side. Let every element of `S.jumpSet i` be at most `ω`, for every letter
`i`, and let `e * ω ≤ p - 2`, where `e = k.e` is the ramification index of the Kummer chart `k`.
Then `S.KillsCokernel i 0 0` holds at each letter `i`. That is, `1 = p ^ 0 * E ^ 0`, with `E = k.E`
the generator of the kernel of θ, multiplies the letter-`i` part of `Ainf ⊗ C` (C the parameter
lattice of `S`) into the image of the extension's module of standard exponents of level `0`. So the
cokernel vanishes. -/
lemma killsCokernel_zero_zero_of_small_jumps_oai {S : PairingSide O} {ω : ℕ}
    (h_wt : ∀ i : Letter, ∀ u ∈ S.jumpSet i, u ≤ ω) (h_small : k.e * ω ≤ p - 2) (i : Letter) :
    S.KillsCokernel i 0 0 := by
  -- Some `z ^ a` with `(p - 1) a ≤ e ω` lies in the ideals modulo `p`; here this forces `a = 0`.
  obtain ⟨a, h_mem, h_le : (p - 1) * a ≤ k.e * ω⟩ := exists_z_pow_mem_liftIdeal h_wt 0
  have h_two : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain rfl : a = 0 := Nat.lt_one_iff.1 (Nat.lt_of_mul_lt_mul_left (a := p - 1) (by omega))
  -- Nakayama's lemma drops the modulus `p`.
  exact killsCokernel_of_p_pow_mem_liftIdeal (by simpa using h_mem i)

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Lift.KummerChart.PairingSide.killsCokernel_zero_zero_of_small_jumps_oai := @GRHReadable.New.Lift.KummerChart.PairingSide.killsCokernel_zero_zero_of_small_jumps_oai
