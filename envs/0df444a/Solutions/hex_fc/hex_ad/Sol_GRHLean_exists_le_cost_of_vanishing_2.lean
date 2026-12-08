-- Prove2me | solution 2 for GRHLean.exists_le_cost_of_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-08T09:11:32.894012+00:00
-- url     : https://prove2.me/submissions/89f75344-f30e-4813-9007-7f6a8bad90da

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Set.Operations
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.Peel
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UnitInterval
import Definitions.hex_1e.hex_21.Def_GRHLeanT097
import Definitions.hex_e4.hex_77.Def_GRHLeanT339
import Definitions.hex_6b.hex_a0.Def_GRHLeanT366
import Definitions.hex_48.hex_a3.Def_GRHLeanT370
import Definitions.hex_e7.hex_df.Def_GRHLeanT377

-- Compact edition of the Lean proof of GRH for Dirichlet L-functions (lsernau/grh-lean @72fead1, grh-compact;
-- Anthropic, Apache-2.0; the proof is Levent Alpöge's, with Claude), as ported to Prove2Me by @dbenbenn.
-- https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/NOTICE
-- Readable route: this declaration is copied unchanged from an accepted proof, where it was a hidden local lemma.

section
-- module Solutions.GRHLean.Lib.General.Algebra.ZerosCostDegree
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Combinatorial Nullstellensatz with multiplicity. Over any field, the grid is
replaced by a set of at least ∏κ(u) points at which each u^κ(u) agrees with a polynomial of lower
weighted degree, where u has weight 1/κ(u). A nonzero polynomial vanishing to order d at all the
points then has a monomial of weighted degree at least d. Source: Alon, Combinatorial
Nullstellensatz (1999); Ball–Serra, Punctured combinatorial Nullstellensätze (2009).

Part of: Standard basis theorem for Schur (dual Weyl) modules over any ring, with character (known
result; see Lib.GLn.SchurModule.MinorBasis).

This file: Schur modules, Weyl lattices, Fischer product, kernel, Gram form, symmetric powers:
definitions. High-order vanishing at all points of a complete intersection forces large weighted
degree. -/

noncomputable section

open _root_.Classical _root_.MvPolynomial _root_.Module _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.Matrix _root_.Matrix _root_.Nat _root_.Finset.Nat _root_.Sigma _root_.Finsupp _root_.Fintype _root_.Function _root_.Submodule _root_.Ideal
variable {σ Φ m R : Type} [CommRing R] [Fintype Φ] (n n' : Φ → Type) [∀ τ, Fintype
  (n τ)] [∀ τ, Fintype (n' τ)] (c : m → Φ) (N e : Φ → ℕ) (κ : Φ → ℕ → ℕ) (τ) (z : ∀ _, Matrix _ _ R)

variable (m R)

variable {m} {h N : ℕ} {k}

variable {R n n'} (y : (Σ τ, n τ) × ℕ → R) (α a) (f g : MvPolynomial σ R) (i F)

variable (n) [Fintype m] (z : Matrix m σ R) {R'} [CommRing R'] [Fintype σ]

variable {n} (a : ℕ) (ψ : R →+* R') (A B : Matrix σ σ R)

attribute [local simp ←] ext_iff toMvPolynomial_mul C_mul' degree_eq_sum

variable {a f} {S} [Fintype S] (α : Monomials σ a)

attribute [local simp] _root_.GRHLean.fockPairing
/-- Give the variable u the cost 1/κ_u. Take at least ∏κ_u distinct points at which each u^{κ_u}
agrees with a polynomial whose monomials cost less than 1. Then every f ≠ 0 vanishing to
order d at these points has a monomial of cost at least d.

Known result: Combinatorial Nullstellensatz with multiplicity. -/
lemma exists_le_cost_of_vanishing_lifted {K ι S : Type} [Field K] [Fintype ι] [Fintype S] (κ : ι → ℕ)
    (κ0 : ∀ u, 0 < κ u) (z : S → _) (inj : z.Injective) (card : ∏ u, κ u ≤ Fintype.card S)
    (hz : ∀ u, ∃ g : MvPolynomial ι K, (∀ α ∈ g.support, weight (κ · : ι → ℝ)⁻¹ α < 1) ∧
      ∀ t, MvPolynomial.eval (z t) g = z t u ^ κ u) (d : ℕ) f (f0 : f ≠ 0) (hf : ∀ t,
    f ∈ vanishingIdeal K {z t} ^ d) : ∃ α ∈ f.support, d ≤ weight (κ · : ι → ℝ)⁻¹ α := by
  choose g hg h0 using hz
  have ⟨Γ, hΓ⟩ := (@finite_of_degree_lt ι _ d).exists_finset_coe
  -- the jets of order below `d` at the points
  let T (w : ι → K) := bind₁ (X + C ∘ w)
  let J := LinearMap.pi fun y : S × Γ ↦ lcoeff K y.2 ∘ₗ (T (z y.1)).toLinearMap
  have hJ {p} y h : J p y = 0 := (mem_pow_idealOfVars_iff' ..).1 (le_comap_pow (T _) d
    (pow_right_mono (fun p ↦ by simpa [T, degree_eq_zero_iff, hom_bind₁, ← constantCoeff_eq] using
    (mem_pow_idealOfVars_iff' 1 (T _ p)).2) (I := vanishingIdeal K {z y.1}) d h)) _ (hΓ.le y.2.2)
  -- the products `b α γ` = x^α ∏_u (x_u^κ_u − g_u)^γ_u
  let b α γ := monomial α 1 * bind₁ (fun u ↦ X u ^ κ u - g u) (monomial γ 1)
  let v (x : univ.finsupp (range ∘ κ) × Γ) := b x.1 x.2
  have lin {N p} h : p ∈ N := span_le.2 (Set.forall_mem_image.2 h)
    ((basisMonomials ι K).mem_span_image.2 (le_refl ↑p.support))
  -- those with `α < κ` span, triangularly for the cost; they vanish to order `|γ|`
  have div M : ∀ α γ, (d ≤ γ.degree + weight (κ · : ι → ℝ)⁻¹ α → J.ker ≤ M) → b α γ ∈ span K (.range
      v) ⊔ M := (wellQuasiOrdered_le.of_surjective (s := weight (κ · : ι → ℝ)⁻¹ ⁻¹'o LE.le) ⟨id, fun
      e ↦ by simp [weight_eq_sum]; grw [e _]⟩ (⟨·, rfl⟩)).wellFounded.fix fun α ih γ hγ ↦ by
    by_cases! e : ∀ u, α u < κ u
    exact (lt_or_ge _ d).elim (mem_sup_left <| subset_span ⟨⟨⟨_, by simpa [mem_finsupp_iff]⟩,
      γ, hΓ.ge ·⟩, rfl⟩) fun o ↦ mem_sup_right (hγ (by grw [o, weight_eq_sum]; simp; positivity)
      (funext (hJ · (mul_mem_left _ _ (le_comap_pow _ d (pow_right_mono (by simp [Ideal.span_le,
      h0]) d ((mem_pow_idealOfVars_iff ..).2 (by simpa))))))))
    obtain ⟨u, β, rfl⟩ := e.imp fun _ ↦ exists_add_of_le ∘ single_le_iff.2
    simp [weight, κ0, ne_of_gt] at *
    convert add_mem (ih β ?_ ?_ (Finsupp.single u 1 + γ) ?_)
      (@lin (.comap (.mulRight K (b β γ)) (_ ⊔ M))
      (g u) fun δ e ↦ by simp [b]; apply ih <;> grind) <;> simp [b, monomial_single_add] <;> grind
  -- those with `|γ| < d` are as many as the jets, so they are independent modulo the kernel
  refine f0.imp_symm fun H ↦ (range_ker_disjoint (v := v)
    (linearIndependent_of_top_le_span_of_card_le_finrank (fun y _ ↦ ?_) (by simp; bound))).le_bot
    ⟨lin fun α e ↦ by simpa [b, mt (⟨α, e, ·⟩) H] using div ⊥ α 0, funext (hJ · (hf _))⟩
  -- Chinese remainders: the jets at the points are arbitrary
  have ⟨p, h⟩ := exists_forall_sub_mem_ideal (I := (vanishingIdeal K {z ·} ^ d)) (fun t t' ↦
    .pow ∘ isCoprime_of_isMaximal ∘ mt fun h ↦ inj (by ext u; simpa using h.ge (by simp :
    X u - C (z t' u) ∈ _))) fun t ↦ T (-z t) (∑ γ, monomial γ.1 (y (t, γ)))
  rw [Set.range_comp, span_image, ← show J p = y by
    ext x; simpa [J, T, bind₁_bind₁, coeff_sum] using hJ x (h _)]
  exact (comap_map_eq ..).ge (lin fun α _ ↦ by simpa [b] using div J.ker α 0)

end
end GRHLean
end

theorem solution : type_of% @GRHLean.exists_le_cost_of_vanishing_lifted := @GRHLean.exists_le_cost_of_vanishing_lifted
