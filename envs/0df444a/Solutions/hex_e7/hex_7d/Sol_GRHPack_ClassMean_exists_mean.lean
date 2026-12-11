-- Prove2me | solution 1 for GRHPack.ClassMean.exists_mean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T20:27:12.926408+00:00
-- url     : https://prove2.me/submissions/df82e02b-c617-43f8-bd30-83b5aeb1b3db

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
import Mathlib.Algebra.MvPolynomial.Coeff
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
import Mathlib.LinearAlgebra.Matrix.Vec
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
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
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
import Definitions.hex_a5.hex_68.Def_GRHPackT077

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.New.TwistedHecke.ClassMeans
attribute [-instance] _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCharZeroLocField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroMeasureQms _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNontrivial𝔸f _root_.GRHPack.instNormedSpaceComplexSubmoduleElem _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.DiscreteUnits.val_ofBase _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QZChar.abelianLift_mk _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.expU_zero _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of commutative and general algebra (textbook or folklore).

Part of: An approximate projector from averages over generic matrices (see
New.TwistedHecke.ElementaryDivisors).

This file: Integral conjugation-invariant means on generic Levi matrices splitting evaluation at 1
by weight. -/

open _root_.IsLocalRing _root_.Module _root_.Nat _root_.GRHPack.Finset _root_.Finset _root_.Finsupp _root_.GRHPack.LinearMap _root_.LinearMap _root_.GRHPack.Matrix _root_.Matrix _root_.MvPolynomial _root_.Submodule

attribute [-simp] coe_units_inv mulVec_single

attribute [local simp] Finset.mul_sum Fintype.sum_prod_type LinearMap.ext_iff restrict_apply mulVec
  Matrix.mul_apply Matrix.trace coeff_sum eval_monomial map_eval RingHom.map_det _root_.funext_iff

variable {k D : ℕ} {W O σ : Type} [CommRing W] [IsLocalRing W] [CommRing O] (τ : Fin k → ℕ)
  (ι : W →+* O) [Fintype σ]

attribute [local simp ←] ClassMean.map_C_mul_mul_C Matrix.map_map Matrix.map_mul monomial_sum_prod
  cast_prod cast_sum kroneckerPi_map kroneckerPi_mul mul_assoc

/-- Zariski density: if n + e ≤ #(residue field of W) (0 if infinite) and a form d of degree e
takes a unit value, the vectors (ι(b^γ)) over monomials γ of degree n, for b with d(b) a
unit, span everything over O. -/
lemma ClassMean.eq_top_of_eval_monomial n {e d} (hd : d.IsHomogeneous e) (hW : n + e ≤ .card
    (ResidueField W)) {b} (hb : IsUnit (eval b d)) {p : Submodule O (Monomials σ n → O)}
    (hp : ∀ b, IsUnit (eval b d) → (ι <| eval b <| monomial ·.1 1) ∈ p) : p = ⊤ := by
  let q := p.comap (σ₁₂ := ι) ⟨⟨(ι ∘ ·), by simp⟩, by simp⟩
  simpa [q, Pi.single, Function.comp_update, eq_top_iff_forall_basis_mem (Pi.basisFun ..)] using
    subsingleton_tensorProduct.1
    ((subsingleton_dual_iff _).1 ((liftBaseChangeEquiv _).subsingleton_congr.1
    (subsingleton_of_forall_eq 0 fun e ↦ (by ext γ; simpa using congrArg (·.coeff γ) ·)
    ((mul_eq_zero_iff_right (by simpa [·] using hb.map (residue W))).1 (((IsHomogeneous.sum univ _ _
    fun γ _ ↦ isHomogeneous_monomial (e (q.mkQ (Pi.single γ 1))) γ.degree_eq).mul (hd.map
    (residue W))).eq_zero_of_forall_eval_eq_zero_of_le_card (by
    simpa [residue_surjective.comp_left.forall, mul_comm (e _),
      Algebra.smul_def _ (e _), or_iff_not_imp_right, ← residue_ne_zero_iff_isUnit] using
      fun b h ↦ congr(e $(q.ker_mkQ.ge ((pi_eq_sum_univ' _).subst (hp b h)))))
    ((Cardinal.natCast_toNat_le _).trans' (mod_cast hW)))))))

variable (σ) [IsDomain O] [CharZero O] [ValuationRing O]

/-- Let k be a prime, non-unit in a valuation domain O of characteristic zero. There are q_γ in O
with multinomial(γ)·q_γ = k^{|σ|f} when deg γ < k^f, and coeff_α(A·x^β)q_α = q_β·coeff_β(Aᵀ·x^α) for
all square matrices A acting by `linSubst`. -/
lemma ClassMean.exists_invariant_diagonal_form (pp : k.Prime) (hp : ¬IsUnit (k : O)) f : ∃ q :
    _ → O, (∀ γ : σ →₀ ℕ, γ.degree < k ^ f → k ^ (Fintype.card σ * f) = γ.multinomial * q γ) ∧ ∀ A α
    β, (linSubst A (monomial β 1)).coeff α * q α = q β * (linSubst Aᵀ (monomial α 1)).coeff β := by
  have M s α (h : s.sum α < k ^ f) : (@multinomial σ s α : O) ∣ k ^ (#s * f) := by
    induction s using cons_induction <;> simp_all [multinomial_insert, pow_mul', _root_.pow_succ']
    gcongr
    grw [← (Nat.choose ..).ordProj_mul_ordCompl_eq_self, cast_mul, cast_pow, (notMem_maximalIdeal.1
      (Ideal.IsPrime.notMem_of_isCoprime_of_mem (coprime_ordCompl pp (choose_ne_zero
      le_self_add)).cast hp)).mul_right_dvd, factorization_choose_le_log, h, log_pow pp.one_lt]; lia
  choose q hq using fun γ ↦ iteInduction (M univ γ) fun _ ↦ dvd_zero _
  use (q ·), by grind [multinomial_eq_of_support_subset, degree_eq_sum], fun A α β ↦
    nsmul_right_injective α.degree.factorial_ne_zero
    (by grind [degree_eq_sum, by simpa [fockPairing, jet_eq_sum, prod_fintype, -coe_monomial] using
    (fockPairing_linSubst A (monomial α 1) (monomial β 1)), !congr(($(multinomial_spec ..) : O)),
    (Monomials.isHomogeneous_linSubst _ ⟨α, by aesop⟩).coeff_eq_zero])

/-- Let O be a valuation domain of characteristic 0, the prime p a non-unit, W local, D < p^f,
D + k < #residue field of W. For any property P of x-weights, some Levi-conjugation invariant linear
form κ on polynomials in a generic matrix kills monomials with row weight ≠ column weight, sends
monomials with row weight in P to p^{k²f}·(value at 1) (0 in degree > D), and is a combination of
Levi conjugates of forms killing the monomials with row weight outside P.

An approximate projector from averages over generic matrices. -/
lemma ClassMean.exists_mean_oai {p : ℕ} (pp : p.Prime) (hp : ¬IsUnit (p : O)) f (hD : D < p ^ f)
    (hW : D + k < .card (ResidueField W)) (x : _ → ℝ) (P : ℝ → _) : ∃ κ : Dual O _,
  (∀ a ∈ levi W τ, ∀ g, κ (conjSubst ι a g) = κ g) ∧ (∀ α, weight (x ·.1) α ≠ weight (x ·.2) α
  → κ (monomial α 1) = 0) ∧ (∀ α, P (weight (x ·.1) α) → κ (monomial α 1) = if degree α ≤ D then p ^
  (k ^ 2 * f) • eval (vec 1) (monomial α 1) else 0) ∧ κ ∈ span O {l ∘ₗ (conjSubst ι u).toLinearMap |
  (u ∈ levi W τ) (l : Dual O _) (_ : ∀ α, ¬P (weight (x ·.1) α) → l (monomial α 1) = 0)} := by
  simp_rw [le_iff_lt_add_one]
  refine Fin.val_last (D + 1) ▸ (Fin.last _).induction ⟨0, by simp⟩ fun d ⟨κ, _, _, u, w⟩ ↦ ?_
  let Y := of fun i j ↦ C (@ite W (τ i = τ j) _ 1 0) * X (j, i)
  let g := kroneckerPi fun _ : Fin d ↦ Y.map (·.map ι)
  have H m t α w : (g m t).coeff α ≠ 0 → α.weight w = ∑ l, (w (t l, m l) : ℝ) := by simp +contextual
    [g, Y, kroneckerPi, ↓C_mul_X_eq_monomial, weight, eq_comm]
  let S := (Pi.basisFun O (Monomials _ d)).constr O fun γ ↦ g.map (·.coeff γ.1)
  have E (l : Dual ..) : S (l <| monomial · 1) = g.map l := ext fun m t ↦ by simp [Matrix.sum_apply,
    S, mul_comm,
    ← congr(l $(sum_monomials_eq_of_isHomogeneous (by simpa [weight_eq_sum] using H m t · 1)))]
  have hv b : _ = kroneckerPi fun _ ↦ (Y.map (eval b)).map ι :=
    (E (aeval (ι ∘ b)).toLinearMap).trans (ext (by simp [g, kroneckerPi]))
  have L (a : levi W τ) : Y.map (eval (vec a.1)) = a.1 :=
    ext (by simp_all [Y, apply_ite, ite_apply, a.2 _])
  choose ev he using (mem_range.2 ⟨_, L · ▸ hv _⟩)
  have sp p (hp' : ∀ {c} a, S c = S (ev a) → c ∈ p) := eq_top_of_eval_monomial ι d (Y.det_apply' ▸
    IsHomogeneous.sum _ _ _ fun _ _ ↦ .C_mul
      (.prod _ _ 1 (by solve_by_elim [isHomogeneous_C_mul_X]))
    _) (by simp; lia) (by simpa using L 1 ▸ isUnits_det_units 1) (by simpa using! fun b h ↦ (hp' _
    ((hv b).trans (he ⟨.mk'' _ h, by clear * -; simp_all [Y, levi]⟩).symm)))
  let N := ⨆ t, (toLin'.1.flip (Pi.single t (ite (P (∑ l, x (t l))) 1 0)) ∘ₗ S).range
  obtain ⟨m, _, q, _, hq'⟩ := iSup_le_iff.1 (le_refl N), @free_of_flat_of_isLocalRing O N _ _ _ _ _
    (Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (isTorsionFree_iff_torsion_eq_bot.1 inferInstance)),
    exists_invariant_diagonal_form (Fin k × Fin k) pp hp f
  let K := pi fun γ : Monomials _ d ↦ (lcoeff O γ.1).smulRight (q γ.1)
  have hK α : S (K (monomial α 1)) = _ := congr(S $(by simp [K]; lia)).trans (E (q α • lcoeff O α))
  have adj := by simpa using fun a ↦ (linearMap_ext fun α ↦ ext_ring (by
    erw [congrArg S (funext (hq' _ · α)), E ((q α • lcoeff O α) ∘ₗ (linSubst _).toLinearMap)]
    simp [*, g, -LinearMap.coe_smul]; congr!
    simp [← ext_iff, -prod_mul_distrib, univ.sum_mul, Y, linSubst, ← C_mul', kroneckerPi, -ite_mul]
    congr! 3; grind [a.2 _, inv_mem a.2 _]) :
    S ∘ₗ K ∘ₗ conjSubst ι a.1 = mulLeftRight O (S (ev a), S (ev a⁻¹)) ∘ₗ S ∘ₗ K)
  let ρ : _ →ₗ[O] End O N := ⟨⟨(S · |>.toLin'.restrict (id ((sp ((N.compatibleMaps N).comap
    (toLin'.1 ∘ₗ S)) fun a _ ↦ iSup_le fun v ↦ range_le_iff_comap.2 (sp _ fun b _ ↦
    m v ⟨ev (a * b), by simp [*]⟩)).ge ⟨⟩))), by simp⟩, by simp⟩
  let b := finBasis O N
  use κ + trace O N ∘ₗ ρ ∘ₗ K, fun a h f ↦ by simp [*]; convert ((ρ (ev ⟨a, h⟩)).trace_mul_cycle O
    (ρ (K f)) (ρ (ev ⟨a, h⟩⁻¹))) <;> simp [*, ρ], fun α h ↦ by simpa [*, ρ] using
    (LinearMap.isNilpotent_trace_of_isNilpotent (End.isNilpotent.restrict _ (.map ⟨2, (sq _).trans
    (ext fun _ _ ↦ sum_eq_zero (by simp; grind))⟩ toLinAlgEquiv'))).eq_zero, fun α h ↦
    congr($(u α h) + $((trace_comp_comm' _ (codRestrict N _ ((range_toLin' _).trans_le (span_le.2
    (Set.range_subset_iff.2 (m · ⟨K (monomial α 1), by simp [*]; grind⟩))) ⟨·, rfl⟩))).trans
      (.trans (by simp [*, g, Y, kroneckerPi, sum_pow']; congr!) congr(_ *
    $(coeff_linearCombination_X_pow_of_fintype
    (vec 1) α d))))).trans (by simp [sum] at *; grind [degree_apply])
  convert add_mem w (sum_mem (t := univ) fun j ↦ by
    simpa using (iSup_le fun v ↦ range_le_iff_comap.2 (sp _ fun {c} a _ ↦ by
      exists ⟨_, m v ⟨c, rfl⟩⟩, subset_span ⟨_, a⁻¹.2, (b.coord j ∘ₗ ρ c) ∘ₗ codRestrict N _
      (m v ⟨·, rfl⟩) ∘ₗ K, fun α h ↦ ker_le_ker_comp _ _ (by simp [*]; grind), by simp [ρ, *]⟩) :
      N ≤ (comap ((ρ ∘ₗ K).flip.compr₂ (b.coord j)) _).map N.subtype) (b j).2)
  simp [trace_eq_matrix_trace O b, toMatrix_apply]

end GRHPack
theorem solution : type_of% @GRHPack.ClassMean.exists_mean_oai := @GRHPack.ClassMean.exists_mean_oai
