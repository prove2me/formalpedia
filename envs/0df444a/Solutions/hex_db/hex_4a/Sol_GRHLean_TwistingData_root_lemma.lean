-- Prove2me | solution 1 for GRHLean.TwistingData.root_lemma
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-28T23:08:09.130298+00:00
-- url     : https://prove2.me/submissions/6ae298cf-0e30-4860-8edb-299ac9301828

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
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
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Semireal.Defs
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
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Cast.OfScientific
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
import Definitions.hex_13.hex_69.Def_GRHLeanT116

section
-- module Solutions.GRHLean.New.TwistedHecke.TwistingData
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.not_isUnit_p _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: A Frobenius-twisted Hecke operator has small elementary divisors (see
New.Columns.TwistedHeckeType).

This file: Frobenius-twisted circle of letters: action, depth, excess, weight conditions, basic
properties. -/

noncomputable section


open _root_.Fintype _root_.GRHLean.Finset _root_.Finset _root_.MvPolynomial _root_.GRHLean.Matrix _root_.Matrix _root_.IsLocalRing _root_.Ideal
variable (k N) (W R R' : Type) [CommRing W] [IsLocalRing W] [CommRing R] [CommRing R']
  (φ : R →+* R')
attribute [local simp ←] prod_pow_eq_pow_sum add_assoc coeff_map Quotient.eq_zero_iff_dvd
attribute [local simp] polyOfCoeffs exponentOf Finsupp.weight_eq_sum prod_prod_type_right
  Fintype.prod_ite_zero prod_univ_sum sum_prod_type_right diagonal_apply linSubst_mul map_bind₁
  AlgHom.ext_iff smul_eq_C_mul

namespace TwistingData

variable {k N W R R'} [NeZero N] (T : TwistingData N W R) (n r : ℕ) (i) (a a' :
  Fin k) {τ} (g : GL (Fin k) W) (s : ZMod N) (x : Fin k × _)

attribute [local simp] symPowMatrix linSubst polyAction kroneckerPi letterRep pow_mul' excessWeight
  depth blockDiagonal mulVec_eq_sum
attribute [local grind!] TwistingData le_self_pow NeZero

lemma one_lt_q : (1 : ℝ) < T.q := mod_cast by grind

omit [NeZero N] in
lemma frobenius_pow_congr x : ↑T.p ∣ T.ι (s + n) x - T.ι s x ^ T.P ^ n := have := T.frobenius_congr
             by induction n <;> simp_all [pow_succ']

variable {n r i a a' g x}

/-- An element g of GL_k(W) sends the variable x = x_{cs} to ∑_b (g_s)_{bc} x_{bs}, where g_s =
`TwistingData.letterMatrix` s g. -/
lemma polyAction_X : T.polyAction g (X x) = ∑ b,
  C (T.letterMatrix x.2 g b x.1) * X (b, x.2) := by simp

lemma five_mul_P_pow_le_q : 5 * T.P ^ s.val ≤
  T.q := by grw [T.five_le_P, ← pow_succ', q]; gcongr <;> grind

end TwistingData
end

end GRHLean
end

section
-- module Solutions.GRHLean.New.TwistedHecke.RootLemma
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instGradedMonoidFinsuppProdNatMatrixPolySubmoduleNabla _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.not_isUnit_p _root_.GRHLean.smulSubgroupSelf _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! A term least in all frames obeys Frobenius inequalities. When a Levi group acts on polynomials
in a circle of variable sets by Frobenius twists and inverse transposes in turn, a term least for
valuation plus a suitable weight among all translates has exponents obeying linear inequalities
(Stepanov's count of zeros against degree), which are used to bound the Hecke operator's divisors.
Twisted Dickson forms on Frobenius twists of symmetric powers, weight inequalities via the Lang map
and counts of zeros against degree are known. Related work: Ghate–Jana, Modular representations of
GL2(F_q) using calculus, 2025; Imai–Koskivirta, Automorphic vector bundles on the stack of G-zips,
2021; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973.

General lemmas of commutative and general algebra (textbook or folklore).

This file: Root lemma: a term least in all frames obeys Frobenius inequalities; Gauss
filtrations. -/

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal


variable {σ R A N k W} [CommRing R] [CommRing A] [Algebra R A] (F : ℝ → AddSubgroup R) (c : σ → ℝ)
  (w : R) (t : ℝ) (χ : MvPolynomial σ R →ₐ[R] A) [NeZero N] [CommRing W] [IsLocalRing W]
  (T : TwistingData N W R)

open _root_.Polynomial _root_.IsLocalRing _root_.Function in
/-- Stepanov's count. Let W be local with q residue classes and ι: W → R a ring map. If a
non-zero polynomial Φ over R is divisible by (X − ι(x))^E for every x in W, then Eq ≤ deg Φ. -/
lemma stepanov_count (ι : W →+* R) {Φ} E (h0 : Φ ≠ 0) (h : ∀ x, X ^ E ∣ taylor (ι x) Φ) :
    E * .card (ResidueField W) ≤ Φ.natDegree := by
  cases fintypeOrInfinite (ResidueField W) <;> simp [Nat.card]
  simpa [Nontrivial.of_polynomial_ne h0, Monic.natDegree_pow, monic_prod_X_sub_C, Finset.prod_pow,
    Monic.pow] using (Monic.not_dvd_of_natDegree_lt · h0 · (Fintype.prod_dvd_of_coprime
    (fun x y h ↦ .pow (isCoprime_X_sub_C_of_isUnit_sub (map_sub ι .. ▸ .map ι (by simpa
    [← residue_ne_zero_iff_isUnit, surjInv_eq]))))
    (X_sub_C_pow_dvd_iff.2 <| h <| surjInv residue_surjective ·)))

open _root_.MvPolynomial _root_.GRHLean.Matrix _root_.Matrix _root_.Finsupp _root_.SetLike _root_.Nat _root_.Ideal.Quotient _root_.GRHLean.IsRealFiltration _root_.AddSubgroup

variable {c t F w} {a a' : Fin k}

lemma mem_adicFiltration_of_nonpos {x} (h : x ≠ 0 → t ≤ 0) : x ∈ adicFiltration w t := by
  by_cases x = 0 <;> simp_all [ceil_eq_zero.2]

lemma aeval_sub_mem_of_gaussFiltration G [IsRealFiltration G] {f} (h :
  f ∈ gaussFiltration F c t) (u : ∀ i, χ (X i) ∈ G (c i)) (ψ := χ) (v :
  ∀ i, ψ (X i) - χ (X i) ∈ G (c i + 20⁻¹) := by simp) (y : ∀ {t x}, x ∈ F t → algebraMap R A x ∈ G
  t := by intros; (repeat apply monomial_mem_gaussFiltration); simpa) : ψ f ∈ G t ∧
  ψ f - χ f ∈ G (t + 20⁻¹) := by
  induction' f using induction_on'' with _ α x f e _ _ _ p i I generalizing t
  simpa using y (h 0)
  simp_all [add_sub_add_comm, add_mem_cancel_left,
    monomial_mem_gaussFiltration (by simpa [f.notMem_support_iff.1 e] using h α)]
  have ⟨a, b⟩ := @I (t - c i) (by grind [weight_single, coeff_mul_X, h <| · + single i 1])
  grind [mul_mem_graded a (add_mem (u i) (antitone (by simp) (v i))),
    add_mem (mul_mem_graded b (u i)) (antitone (by grind) (mul_mem_graded a (v i)))]

/-- Root lemma. Let a ≠ a', τ(a) = τ(a'), and c(u_s) − c(ū_s) ∈ [2/5, 8/5] for all s, with u_s, ū_s
as in `TwistingData.excessWeight`. If all terms of all τ-Levi translates of f have w-order plus
c-weight ≥ l + c·α and w^{l+1} ∤ f_α, then α has excess ≤ 0 at letter i.

A term least in all frames obeys Frobenius inequalities. -/
lemma TwistingData.root_lemma_oai i (ha : a ≠ a') τ c {f α} (l : ℕ) (h : ∀ g ∈ levi W τ,
  T.polyAction g⁻¹ f ∈ gaussFiltration (adicFiltration T.w)
  c (l + weight c α)) (h0 : ¬T.w ^ (l + 1) ∣ f.coeff α) (hτ : τ a = τ a') (hc : ∀ s, c (T.rootVar a
  a' s) - c (T.rootVar a' a s) ∈ Set.Icc 0.4 1.6) : weight (T.excessWeight i a a') α ≤ 0 := by
  set y := T.rootVar a _; set x := T.rootVar _ a; let π z := ite (z = y i) (x i) z
  have hm β : mapDomain π β + single (y i) (β (y i) : ℕ) = β + single (x i) (β (y i)) := by
    induction β using induction_linear <;> simp [mapDomain_add] <;> grind
  let g r := .swap W a a' * transvectionGL ha (ite (T.isEven i) (-r) r)
  let σ z := Equiv.swap (x z.2) (y z.2) z
  obtain ⟨_, f1, _, hs, ω, _⟩ := T.one_lt_q, h 1, hc i, T.five_mul_P_pow_le_q,
    mul_left_surjective₀ (one_pos.trans T.one_lt_q).ne' (c (y i) - c (x i))
  simp at *; have : 0 < ω := by nlinarith
  have _ s t : y s ≠ x t ∧ x s ≠ y t := by grind [rootVar]
  let ε z := ite (z = y z.2) (ite (T.isEven z.2 = T.isEven i) (-1) 1) 0
  have cs z : ∃ s, (s = i ∨ s ≠ i ∧ y s ≠ y i ∧ 5 ≤ T.P ^ (s - i).val) ∧ (z = y s ∨ z = x s ∨
    ∀ t, z ≠ y t ∧ z ≠ x t) := by grind [TwistingData, le_pow, ZMod.val_pos, rootVar]
  rify at cs hs
  let m z := ite (z = x z.2) (T.P ^ (z.2 - i).val) 0 * T.q
  let e z := ite (z = y z.2) (T.P ^ (1 + (z.2 - 1 - i).val)) 0
  let χ z := monomial (single (π z) 1) (monomial (single () (m z)) (1 : R))
  let η z := monomial (single (σ z) 1)
    (monomial (single () (e (σ z))) (ite (z.2 = i) 0 (ε z + ε (σ z)) : R))
  let d u (v : _ → ℕ) z := c z - v z * u
  let G u v := gaussFiltration (gaussFiltration (adicFiltration T.w) fun () ↦ u) (d u v)
  have ag r z : T.polyAction (g r) (X z) = X (σ z) + C (ε z * T.ι z.2 r) * X z := by
    simp +zetaDelta [polyAction_X, letterMatrix_apply, transvectionGL, swap,
      GeneralLinearGroup.swap, Equiv.swap_apply_eq_iff]
    split <;> simp [transvection, Matrix.single, add_mul, ite_and,
      apply_ite (DFunLike.coe _)] <;> grind [rootVar]
  have ⟨A, D⟩ :=
    aeval_sub_mem_of_gaussFiltration (aeval χ) (G (-ω) m) f1 ?_ (aeval (χ - η)) ?_ <;> intros
  have l2 z r (m : ℕ) : monomial (single z 1) (C (T.ι (i + m) r) + X () ^ T.P ^ m - (X () + C (T.ι i
      r)) ^ T.P ^ m) ∈ G ω e (d ω e z + 2) := monomial_mem_gaussFiltration
    (.trans (pow_dvd_pow _ (by simp [↓weight_single, weight_eq_sum, *])) <|
    (C_dvd_iff_dvd_coeff (_ ^ 2) _).1 (by simpa [w_sq, prime, ← pow_mul, add_pow_prime_pow_eq',
    ← sub_sub, dvd_sub_left] using (map_dvd C (T.frobenius_pow_congr ..))) ·)
  let u := uniqueAlgEquiv R Unit
  have S {r} := aeval_sub_mem_of_gaussFiltration ((mapAlgHom ((u.arrowCongr u).symm
    (Polynomial.taylorAlgHom (T.ι i r)))).comp (.comp (aeval (χ - η)) (T.polyAction (g r)))) _
    (h (g r) (by apply mul_mem <;> simp [levi, swap, transvection] <;> grind)) fun z ↦
    Eq.subst ?_ (sub_mem (?_ : (χ - η) (σ z) ∈ _) (sub_mem (antitone ?_ (l2 (σ z) (|ε z| * r)
    (N + (z.2 - i).val))) (zsmul_mem (antitone ?_ (l2 z r (z.2 - i).val)) (ε z))))
  any_goals simp [*]
  any_goals apply_rules only [sub_mem, monomial_mem_gaussFiltration, mem_adicFiltration_of_nonpos]
  any_goals obtain ⟨s, _ | _, rfl | rfl | _⟩ := cs ‹_› <;> simp +zetaDelta [*, ↓weight_single,
    monomial_eq, Equiv.swap_apply_def] <;> (try split <;> simp) <;> intros <;>
    first | ring1 | nlinarith [hc s, hs (s - i)]
  have V {t v s g} (j : ℕ) (h : g ∈ G t v s) (K : ∀ z, d t v (π z) = d t v z := by simp +zetaDelta
    [↓apply_ite (d _ _), *]) (hj : l < s - (weight c α - weight v α * t) - j * t := by
    rify at *; nlinarith) := ((u _).coeff_map _ j).trans ((eq_zero_iff_dvd ..).2 (trans
    ((pow_dvd_pow _ (by simpa [lt_ceil, weight_apply, ↓sum_mapDomain_index, add_smul, ↓K, d,
    mul_sub, sum_mul, mul_assoc] using hj : l < _)).trans (h (mapDomain π α) _))
    (coeff_uniqueAlgEquiv ..).symm))
  have : _ ≤ weight m α := (stepanov_count (.comp ..) (weight e α) (fun H ↦ h0 ?_) fun r ↦
    Polynomial.X_pow_dvd_iff.2 fun _ _ ↦ by simpa [← AlgHom.mul_apply, ← map_mul, -map_aeval,
    coeff_map] using (V _ S.1)).trans (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ _ ↦ V _ A)
  simpa +zetaDelta [weight_eq_sum, excessWeight, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul,
    mul_sub, field, T.card_residueField, ← @cast_le ℝ, -ite_mul]
  convert by simpa [H, eq_zero_iff_dvd] using V (weight m α) D
  exact f.induction_on' (fun β r ↦ by
    simp [χ, aeval_monomial, monomial_pow, u, Finsupp.prod, ← monomial_sum_prod, ← single_finsetSum,
      ↓coeff_uniqueAlgEquiv, apply_ite (MvPolynomial.coeff _),
      DFunLike.ite_apply, ← ite_and, -single_mul]; congr!
    use by bound, fun _ : mapDomain .. = _ ∧ weight m β = _ ↦ by
      simpa +zetaDelta [*, by
        simpa +zetaDelta [*, add_comm, weight_single, T.prime.ne_zero,
        -ite_mul] using congr(($(hm α) + $((hm β).symm)).weight m)] using (hm β).symm) (by simp_all)

end GRHLean
end

theorem solution : type_of% @GRHLean.TwistingData.root_lemma_oai := @GRHLean.TwistingData.root_lemma_oai
