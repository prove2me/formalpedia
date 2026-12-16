-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.digits_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:23:16.434921+00:00
-- url     : https://prove2.me/submissions/33dac2ec-cbe2-4379-8972-272998be927c

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.WithTop
import Definitions.hex_20.hex_e2.Def_OAIQ846ER022
import Definitions.hex_3c.hex_a3.Def_OAIQ846ER023
import Definitions.hex_9b.hex_67.Def_OAIQ846ER030
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_2b.hex_ac.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Momentum_clockHoriz_of_q846
import Theorems.hex_e9.hex_b9.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Momentum_stable_clockHoriz_q846
import Theorems.hex_7f.hex_3d.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Extract_pass_q846
import Theorems.hex_2f.hex_f7.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Params_Bin_Retain_toClock_q846
import Theorems.hex_1c.hex_9a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Realization_priced_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_SpectralAlgebra
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working with virtual spectral algebras

Basic API for the algebra axioms (`SpectralAlgebra`, r:axioms).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra

open Set

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
  {x y : A} {i j : ℕ} {P : Momentum}

lemma pass_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ u ∈ s, A.Pass i (f u) P) : A.Pass i (∑ u ∈ s, f u) P :=
  Finset.sum_induction f (A.Pass i · P)
    (fun a b ha hb hp => (A.spec_add i a b hp).elim ha hb)
    (A.pass_zero _ _) h

variable {A}

lemma Pass.neg (hx : A.Pass i x P) : A.Pass i (-x) P := by
  simpa only [Pass, spec_neg] using hx

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two measures on the momentum plane

`angular` (μ) is supported on the unit circle; `radial` (Λ) uses in addition
the distance `r > 0` from the origin with measure `dr/r²`.
Both definitions use the Euclidean `Plane` itself as carrier, to ease writing
integrals and comparing piecewise linear profiles there.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

lemma angular_def :
    angular = (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val := by
  unfold angular
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of angular measure

`angular` is the measure on the unit circle assigning to an arc
the volume of its sector in the unit disk. We provide

* `ae_norm_angular`, `Continuous.integrable_angular`;
* `angular_univ`, `angular_real_univ`;
* `angular_pos` (positivity on opens meeting the circle);
* `measurePreserving_angular` (symmetry);
* `angular_real_strip_le` (a linear bound near each direction).
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma ae_norm_angular : ∀ᵐ x ∂angular, ‖x‖ = 1 := by
  rw [angular_def]
  apply Measure.ae_smul_measure
  rw [ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact .of_forall fun x => mem_sphere_zero_iff_norm.mp x.property

lemma _root_.Continuous.integrable_angular {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) : Integrable f angular := by
  have h : ∀ᵐ x ∂angular, x ∈ Metric.sphere (0 : Plane) 1 :=
    ae_norm_angular.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Polar
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polar integration on Plane

This is a convenience wrapper around the spherical-coordinate change of
variables from Mathlib's `HaarToSphere`, in our carrier and normalization.
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma lintegral_polar {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ θ, ∫⁻ r in Set.Ioi (0 : ℝ),
      2 * ENNReal.ofReal r * f (r • θ) ∂volume ∂angular := by
  let e := homeomorphUnitSphereProd Plane
  let F := fun z => f (e.symm z).val
  have he := (volume : Measure Plane).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp [Plane]] at he
  have hF : Measurable F := by unfold F; fun_prop
  have H := he.lintegral_comp hF
  simp only [F, e, Homeomorph.symm_apply_apply] at H
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    at H
  rw [H, lintegral_prod _ hF.aemeasurable, angular_def, lintegral_smul_measure,
    lintegral_map (by fun_prop) measurable_subtype_coe, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun θ => ?_
  change ∫⁻ r : Set.Ioi (0 : ℝ), f (r.val • θ.val) ∂Measure.volumeIoiPow 1 = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, pow_one]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal r * f (r • θ.val)),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- Volume with a radial density, expressed in terms of the corresponding
density `h` in polar coordinates. -/
lemma polar_density {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hrel : ∀ r : ℝ, 0 < r → 2 * r * g r = h r) :
    (volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (g ‖x‖)) =
      (angular.prod ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (h r)))).map (fun x => x.2 • x.1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_polar (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_angular] with θ hθ
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [← hrel _ hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ← mul_assoc]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Gaussian
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instIsAddHaarMeasureDx _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instLocallyCompactSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

open MeasureTheory ProbabilityTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
open Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

private lemma gaussian_density :
    stdGaussian Plane =
      volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π))) := by
  let ν : Measure Plane :=
    volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π)))
  have key (t : Plane) : charFun ν t = Complex.exp (- (‖t‖ : ℂ) ^ 2 / 2) := by
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (fun x => ENNReal.ofReal_lt_top))]
    calc
      _ = ∫ x : Plane, Complex.exp (-(1 / 2) * (‖x‖ : ℂ) ^ 2 + Complex.I * ⟪t, x⟫) / (2 * π) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, real_inner_comm t,
          Complex.exp_add, mul_comm Complex.I]
        push_cast
        ring
      _ = _ := by
        rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num)]
        norm_num [Plane]
        field_simp
  have : IsFiniteMeasure ν := by
    constructor
    by_contra! h
    have : ν Set.univ = ⊤ := top_unique h
    simpa [charFun_apply, Measure.real, this] using key 0
  exact Measure.ext_of_charFun (ν := ν) (funext fun t => by rw [key, charFun_stdGaussian])

private lemma gamma_integral :
    (∫ x : ℝ in Set.Ioi 0, x ^ 2 * exp (-(1 / 2) * x ^ 2)) = √(2 * π) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [neg_div, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    rpow_neg (by norm_num), rpow_add (by norm_num), rpow_one,
    ← sqrt_eq_rpow, sqrt_div (by norm_num), sqrt_one, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at h
  norm_num only [rpow_ofNat] at h
  rw [h, sqrt_mul (by norm_num)]
  field_simp

lemma gaussian_mul_integral_eq_angular {f : Plane → ℝ} (hf : Measurable f)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t * f x) :
    √(2 * π) * ∫ x, f x ∂stdGaussian Plane = ∫ x, f x ∂angular := by
  let h (r : ℝ) := r * exp (-(1 / 2) * r ^ 2) / π
  let ν := (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal (h r))
  have hν : ∀ᵐ r ∂ν, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [gaussian_density, polar_density (g := fun r => exp (-(1 / 2) * r ^ 2) / (2 * π))
    (h := h) (by fun_prop) (by unfold h; fun_prop)
    (by intro r _; unfold h; ring),
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  have aep : ∀ᵐ x ∂angular.prod ν, f (x.2 • x.1) = f x.1 * x.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hν).mono fun x hx => (hom _ hx _).trans (mul_comm ..)
  have hrad : ∫ r, r ∂ν = √(2 * π) / 2 / π := by
    rw [integral_withDensity_eq_integral_toReal_smul (by unfold h; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← gamma_integral, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    dsimp [h]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [integral_congr_ae aep, integral_prod_mul f (fun x => x), hrad]
  field_simp
  rw [sq_sqrt (by positivity)]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Angular_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instBorelSpace _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width formula and normalization
-/

section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Spherical formula for the Gaussian width. -/
lemma width_eq_angular {s : Finset Plane} (hs : s.Nonempty) :
    Flat.width s = ∫ x, s.sup' hs (fun v => ⟪v, x⟫) ∂angular := by
  rw [Flat.Cap.width_eq]
  simp only [Flat.Cap.support, dite_eq_left hs]
  refine gaussian_mul_integral_eq_angular
    (Continuous.finset_sup'_apply hs (fun _ _ => continuous_const.inner continuous_id)).measurable
    fun t ht x => ?_
  simp only [real_inner_smul_right]
  exact (Finset.apply_sup'_eq_sup'_comp hs (t * ·) (fun a b => mul_max_of_nonneg _ _ ht.le)
    (f := fun v => ⟪v, x⟫)).symm

lemma integral_posPart_inner_angular (v : Plane) :
    ∫ x, max ⟪v, x⟫ 0 ∂angular = ‖v‖ := by
  classical
  have h := width_eq_angular (s := {v, 0}) (Finset.insert_nonempty _ _)
  rw [Flat.Cap.width_pair] at h
  simpa [Finset.sup'_insert (Finset.singleton_nonempty _)] using h.symm

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Rigid
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of finite geometry to compactified momenta

The rigid approximation filter `P.rigid` on the plane remembers about a momentum `P` not
just each finite tuple of linear coordinates approximately, but all its comparisons with
real numbers (including equalities). In `RigidBase`, finite-dimensionality implies this
filter is nontrivial. Moreover when `P + Q = R` in the closed-relation sense, they admit
joint rigid realizations as well (`SumsTo.realize`).
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open RigidApprox

namespace Stable

variable {p q : Momentum → Prop}

theorem not (h : Stable p) : Stable (fun P ↦ ¬ p P) :=
  fun P ↦ (h P).mono fun _ hx ↦ _root_.not_congr hx

theorem and (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P ∧ q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.and_congr h.1 h.2

end Stable

namespace StableObs

variable {f g : Momentum → EReal}

theorem lt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ f P < ↑x) :=
  (h.ge x).not.congr (fun _ ↦ not_le)

theorem gt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ ↑x < f P) :=
  (h.le x).not.congr (fun _ ↦ not_le)

end StableObs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Label_Holds
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View
variable {E : Type}

variable {E' X Y Z : Type}

variable {V W : View Plane E} {s : Plane} {x : E → X} {y : E → Y}

lemma holds_const (V : View Plane E) (s : Plane) (x : X) : V.Holds s (fun _ => x) :=
  .actual fun _ _ _ => rfl

lemma holds_zero (V : View Plane E) (x : E → X) : V.center.Holds 0 x :=
  .actual fun _ _ h => congrArg x (h.2 rfl)

lemma convex_holds (V : View Plane E) (x : E → X) :
    Convex ℝ {s | V.Holds s x} :=
  fun _ hs _ ht _ _ => Holds.segment hs ht

namespace HoldsOn
variable {S : Set Plane}

lemma convexHull (hx : V.HoldsOn S x) : V.HoldsOn (convexHull ℝ S) x :=
  fun _ hs => convexHull_min (fun {_} h => hx _ h) (V.convex_holds x) hs

lemma pull_center {f : E' → E} {W : View Plane E'}
    (hx : V.center.HoldsOn S x) (h : V.comap f ≤ W.center) :
    W.center.HoldsOn S (fun e => x (f e)) :=
  fun _ hs => (hx _ hs).pull_center h

lemma insert_zero (hx : V.center.HoldsOn S x) :
    V.center.HoldsOn (insert 0 S) x := by
  rintro s (rfl | hs)
  · exact V.holds_zero _
  · exact hx s hs

end HoldsOn

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Pair
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sites with intercepts

`Pair` is also an affine functional on the momentum plane:
`p P = ⟪p.site, P⟫ + p.b`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Pair

variable (p q : Pair) (r : ℝ) (P : Plane)

variable {ι : Type*}

lemma lipschitz : LipschitzWith ‖p.site‖₊ p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [apply_def, add_sub_add_right_eq_sub, ← inner_sub_right,
    dist_eq_norm]
  exact abs_real_inner_le_norm ..

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Piecewise affine functions

`PL` functions on the momentum plane are by definition built from affine pairs by finite
lattice operations. Here we develop the basic pointwise vector lattice API on `PL`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace IsPL

variable {f g : Plane → ℝ}

lemma exists_lipschitz (hf : IsPL f) : ∃ K, LipschitzWith K f := by
  induction hf with
  | pair p => exact ⟨_, p.lipschitz⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.max k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.min k.choose_spec⟩

end IsPL

namespace PL
variable (f g : PL) (c : ℝ) (P : Plane)

lemma exists_lipschitz : ∃ K, LipschitzWith K f := f.isPL.exists_lipschitz

lemma continuous : Continuous f := f.exists_lipschitz.choose_spec.continuous

instance instContinuousMapClassPlaneReal : ContinuousMapClass PL Plane ℝ where
  map_continuous := continuous

end PL

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Axis
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa [real_inner_self_eq_norm_sq, ← sq] using plane_inner x x

@[simp] lemma norm_axis : ‖axis‖ = 1 := by
  have h : ‖axis‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp
  nlinarith [norm_nonneg axis]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Base
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Centered polytopes

Instance and API patterns after Mathlib (notably Analysis/Convex/Body.lean,
Paul A. Reichert 2022, Apache 2.0).

A `Cell` is a plane polytope containing 0; ordered by inclusion.
`Cell.hull s` always includes zero; `Cell.vertices` is a canonical generating
set (all extreme points, not necessarily including zero).

Addition is Minkowski sum, supremum is convex hull of union,
and scalar multiplication (all real scalars) is scaling from 0.
Intersection will be provided separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise NNReal Classical

namespace Cell

variable (K L : Cell)

/-! ### Vertices -/

/-! ### Radius -/

/-! ### Supremum and bottom -/

lemma coe_sup : ((K ⊔ L : Cell) : Set Plane) = convexHull ℝ ((K : Set Plane) ∪ L) := rfl

/-! ### Cells generated by finite sets -/

lemma hull_le {s : Finset Plane} {K : Cell} : hull s ≤ K ↔ ∀ x ∈ s, x ∈ K :=
  ⟨fun h _ hx => h (mem_hull hx),
   fun h => convexHull_min (Set.insert_subset K.zero_mem fun _ => h _) K.convex⟩

@[simp] lemma hull_vertices : hull K.vertices = K :=
  le_antisymm (hull_le.mpr fun _ hx => K.vertices_subset hx)
    ((K.vertices_subset_iff (hull _).convex).mp (fun _ hx => mem_hull hx))

@[simp] lemma seg_le {x : Plane} {K : Cell} : seg x ≤ K ↔ x ∈ K := by
  show hull {x} ≤ K ↔ x ∈ K
  rw [hull_le]; simp

lemma hull_eq_sup (s : Finset Plane) : hull s = s.sup seg :=
  eq_of_forall_ge_iff fun _ => by simp [hull_le]

@[simp] lemma hull_insert (x : Plane) (s : Finset Plane) : hull (insert x s) = seg x ⊔ hull s := by
  rw [hull_eq_sup, Finset.sup_insert, hull_eq_sup]

@[simp] lemma hull_empty : hull ∅ = 0 := by simp [hull_eq_sup]

@[simp] lemma seg_zero : seg 0 = 0 := le_antisymm (by simp) (Cell.zero_le _)

/-! ### Minkowski sum and dilation -/

end Cell

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Cell
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supports and widths

`K.support` bundles the support function of a cell as a piecewise linear function.
Dual identity for intersections (inf-convolution) comes later.

`K.width` is defined from the Gaussian width of its vertices; in a later
module we express it via angular integration against half arc length.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace Classical

variable (K L : Cell)

lemma support_mono : Monotone support :=
  fun _ L h _ => (support_le _).mpr fun _ hx => L.inner_le_support (h hx) _

@[simp] lemma support_le_support : K.support ≤ L.support ↔ K ≤ L :=
  ⟨fun h _ hx => L.mem_iff.mpr fun P => (K.inner_le_support hx P).trans (h P),
   fun h => support_mono h⟩

@[simp] lemma support_sup : (K ⊔ L).support = K.support ⊔ L.support := by
  apply le_antisymm _ (sup_le (support_mono le_sup_left) (support_mono le_sup_right))
  intro P
  rw [support_le]
  change (((K ⊔ L : Cell) : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ max (K.support P) (L.support P)})
  rw [coe_sup]
  refine convexHull_min (Set.union_subset ?_ ?_) (convex_half ..)
  · exact K.support_le.mp (le_max_left ..)
  · exact L.support_le.mp (le_max_right ..)

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_LowSignal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low signals of the finite comparison

* `Low Q E`: one low signal and its data (apart from the centered label tensor).
* `V.withLows lows`: add residue copies (`V` and such extensions are used as
  **centered** labels, as in `p.center`).
* `charge lows`: the nominal price increase.
* `LowOK V n lows M B`: holdings, angular budget per lane ≤ M, size bounds B.

Relative to "Height and angular budgets":

* We ask for polynomial (rather than QP) bounds, but only on the
  quantities needed.
* We use a weighted angular budget (twice destination depth, normalized
  here by the undoubled depth). This also suffices: on the set where
  the unweighted angular integral at e.g. factor 1.5 is charged,
  this weight dominates half the horizontal coordinate.
* We allow holding in the convex-deterministic closure.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes MeasureTheory

variable {K : Type} [Field K] [NumberField K]

variable {Q : DigitPrime K} {E ι : Type}

namespace LowOK
variable [Fintype ι] {lows : ι → Low Q E} {V : View Plane E} {M B : ℝ} {n : ℕ}

/-- Extend the estimates after pulling back low signals to any extended label context. -/
lemma pull (h : LowOK V n lows M B) {E' : Type} {f : E' → E} {W : View Plane E'}
    (hw : V.comap f ≤ W.center) :
    LowOK W n (fun i => (lows i).comap f) M B where
  holds i := (h.holds i).pull_center hw
  budget := h.budget
  card := h.card
  v_le := h.v_le
  inv_s_le := h.inv_s_le
  card_S_le := h.card_S_le

end LowOK

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Width of cells

Express the Gaussian width as the angular integral of support.
It is thus intrinsic, independent of the finite generating set,
and inherits support's positivity, additivity, and homogeneity.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Real Classical RealInnerProductSpace

variable (K L : Cell)

/-- Angular formula with angular measure normalized as half arc length. -/
lemma width_eq_angular : K.width = ∫ P, K.support P ∂angular := by
  rw [width, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular K.vertices_nonempty]
  simp_rw [support_eq]

lemma integrable_support : Integrable K.support angular :=
  K.support.continuous.integrable_angular

@[simp] lemma width_zero : width 0 = 0 := by simp [width_eq_angular]

@[simp] lemma width_add : (K + L).width = K.width + L.width := by
  simp only [width_eq_angular, support_add, PL.add_apply]
  exact integral_add K.integrable_support L.integrable_support

@[simp] lemma width_seg (x : Plane) : (seg x).width = ‖x‖ := by
  simp only [width_eq_angular, support_seg]
  exact integral_posPart_inner_angular x

lemma width_sup_sub :
    (K ⊔ L).width - K.width = ∫ P, max (L.support P - K.support P) 0 ∂angular := by
  rw [width_eq_angular, width_eq_angular,
    ← integral_sub (integrable_support _) K.integrable_support]
  congr 1
  funext P
  rw [support_sup, PL.sup_apply, ← max_sub_sub_right, sub_self, max_comm]

/-- Width increment on adjoining a point; this integral appears in the low cost
`B_low` of equation (r:normalized). -/
lemma width_sup_seg_sub (x : Plane) :
    (K ⊔ seg x).width - K.width = ∫ P, max (⟪x, P⟫ - K.support P) 0 ∂angular := by
  rw [width_sup_sub]
  congr 1
  funext P
  rw [support_seg, ← max_sub_sub_right, max_assoc,
    max_eq_right (sub_nonpos.mpr (K.support_nonneg_apply _))]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_Charge
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Low charge via width increase -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Low

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E : Type}

/-- Per low signal the charge is the log alphabet size times
the increase in width, from adjoining the destination. -/
lemma charge_eq (a : Low Q E) :
    a.charge = Real.log Q.q * ((a.cell ⊔ Cell.seg a.dest).width - a.cell.width) := by
  rw [Cell.width_sup_seg_sub]
  simp only [charge, dest, real_inner_smul_left, axis_inner]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Low
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Scale
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular scales

Data and asymptotic parameter in the finite comparison, following Definition a:regular
with some harmless adjustments:

* Use integer powers rather than repeatedly handling floors and real powers. Our `J`
  is large (`≥100000`), fixed. `b` is the *integer* quantity corresponding to `m^ξ` (not
  the variable for log-period in Theorem a:oneinterval). We take `m=b^J`, `X=m^2 b^100`.
  Thus we are tuning the exponents to `δ=25/(J+50)` and `ξ=1/J` rather than `ξ=δ/1000`.
  There is still plenty of slack: e.g. `m^(2+60ξ) / X = b^(-40)`.
* Drop some unused regularity conditions on the bands (such as lower bounds on lengths
  of gaps). Allow the intervals making up bands to touch. Fix the buffer and interval
  count exponents to 100.
* Use a filter for the asymptotics rather than passing everywhere to sequences.

This file also defines `BandExcess` for arbitrary prime weights; for the weights from
an inverse Frobenius, see `Scale.Excess`.
-/

section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Scale

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

lemma m_ge : 2 ≤ s.m := s.b_ge.trans s.b_le_m

lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m

lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap

lemma tendsto_m : Tendsto m (large q P) atTop :=
  tendsto_atTop_mono b_le_m tendsto_b

lemma tendsto_b_real : Tendsto (fun s ↦ (s.b : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_b

lemma tendsto_m_real : Tendsto (fun s ↦ (s.m : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_m

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_DigitIndex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit index and precision

Scales use the integer parameter `b` in place of `m^ξ`, so no rounding
is needed for `N`. Precision and test depth as in a:digitprecision.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

variable {q : ℕ} {sa : ScaleParams}

lemma Primes.Scale.N_le (s : Scale q sa) : (s.N : ℝ) ≤ (s.m : ℝ) ^ 3 := by
  rw [Scale.N, Nat.cast_mul, Nat.cast_pow, pow_succ' _ 2]
  gcongr
  exact s.b_le_m

namespace Digit

variable {s : Scale q sa}

variable (d : Digit s)

lemma r_low (h : d.low) : d.r = (s.m : ℝ) ^ 5 :=
  ite_eq_left h

lemma R_low (h : d.low) : d.R = (s.m : ℝ) ^ 100 := by
  rw [R, d.r_low h, ← pow_mul]

lemma r_high (h : ¬ d.low) : d.r = s.N - (d.j : ℝ) + Real.log s.m :=
  ite_eq_right h

lemma r_lower : 1 + Real.log s.m ≤ d.r := by
  by_cases h : d.low
  · rw [d.r_low h]
    have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
    calc
      _ ≤ (s.m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
      _ ≤ _ := le_self_pow₀ hm (by decide)
  · rw [d.r_high h]
    exact add_le_add_left
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact_mod_cast d.lt))
      _

lemma r_upper : d.r ≤ (s.m : ℝ) ^ 5 := by
  by_cases h : d.low
  · exact (d.r_low h).le
  rw [d.r_high h]
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  calc
    _ ≤ (s.N : ℝ) := by
      have : (s.m : ℝ) ≤ d.j := by exact_mod_cast d.ge
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
    _ ≤ (s.m : ℝ) ^ 3 := s.N_le
    _ ≤ _ := pow_le_pow_right₀ hm (by decide)

lemma one_le_r : 1 ≤ d.r := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact (le_add_of_nonneg_right (Real.log_nonneg hm)).trans d.r_lower

lemma r_pos : 0 < d.r := zero_lt_one.trans_le d.one_le_r

lemma R_upper : d.R ≤ (s.m : ℝ) ^ 100 := by
  rw [R, show (100 : ℕ) = 5 * 20 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.r_pos.le d.r_upper _

lemma one_le_R : 1 ≤ d.R := one_le_pow₀ d.one_le_r

lemma R_pos : 0 < d.R := zero_lt_one.trans_le d.one_le_R

lemma one_le_log_R : 1 ≤ Real.log d.R := by
  -- `r ≥ 3/2`; already `r^3 > e`.
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have hlo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hr : (3 : ℝ) / 2 ≤ d.r := by
    linarith [Real.log_le_log (by norm_num) hm, d.r_lower]
  have hr' := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3/2 by norm_num)
  rw [R, Real.log_pow]
  norm_num
  linarith [Real.log_le_log (by norm_num) hr]

open Filter in
/-- Precision tends to infinity uniformly in the digit. -/
lemma eventually_R_ge (x : ℝ) : ∀ᶠ s in Scale.large q sa, ∀ d : Digit s, x ≤ d.R := by
  filter_upwards [(Real.tendsto_log_atTop.comp Scale.tendsto_m_real).eventually
    (eventually_ge_atTop x)] with s hs d
  calc
    _ ≤ Real.log s.m := hs
    _ ≤ d.r := (le_add_of_nonneg_left zero_le_one).trans d.r_lower
    _ ≤ d.R := le_self_pow₀ d.one_le_r (by decide : (20 : ℕ) ≠ 0)

end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_LowBudget
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Idele.instMeasurableSpace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.equiv_mk _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.red_β _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_repOne _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.res_α _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low angular budget from pointwise overlap

An upper bound on the non-angular coefficients and a packing bound on the
directions in which each low signal can cost anything give a bound for the sum
of budgets. In particular each individual budget is controlled.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Low

open NumberField OAI.NumberTheory.Transcendence.Tensor MeasureTheory

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E : Type}

private lemma budget_eq (a : Low Q E) : a.budget = ∫ P, integrand a P ∂angular := by
  rw [budget]
  unfold integrand
  rw [integral_const_mul, integral_div]

private lemma integrand_le (a : Low Q E) (P : Plane) {C : ℝ} (hC : 0 ≤ C)
    (ha : (1 + a.h) / a.s ≤ C) :
    integrand a P ≤ C * (2 * (P 0)⁺) := by
  refine mul_le_mul ha ?_ (div_nonneg (le_max_right ..) a.v_pos.le) hC
  rw [div_le_iff₀ a.v_pos, mul_right_comm _ _ a.v]
  exact max_le
    ((sub_le_self _ (a.cell.support_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_posPart _) (mul_nonneg zero_le_two a.v_pos.le)))
    (mul_nonneg (mul_nonneg zero_le_two a.v_pos.le) (posPart_nonneg _))

private lemma integrand_zero (a : Low Q E) (P : Plane)
    (h : 2 * a.v * ‖P‖ ≤ a.cell.support P) :
    integrand a P = 0 := by
  have hs : P 0 ≤ ‖P‖ := by simpa using real_inner_le_norm axis P
  have hs' := mul_le_mul_of_nonneg_left hs (mul_nonneg zero_le_two a.v_pos.le)
  rw [integrand, max_eq_right (sub_nonpos.mpr <| hs'.trans h), zero_div, mul_zero]

/-- Angular budget bound if in each direction at most `n` low signals can cost. -/
lemma sum_budget_le {ι : Type} [Fintype ι] (L : ι → Low Q E)
    {n : ℕ} {C : ℝ}
    (hwall : ∀ P : Plane, ∃ t : Finset ι, t.card ≤ n ∧
      ∀ i ∉ t, 2 * (L i).v * ‖P‖ ≤ (L i).cell.support P)
    (hC : 0 ≤ C)
    (hle : ∀ i, (1 + (L i).h) / (L i).s ≤ C) :
    ∑ i, (L i).budget ≤ n * (C * 2) := by
  have hsum (P : Plane) :
      ∑ i, integrand (L i) P ≤ n * (C * (2 * (P 0)⁺)) := by
    obtain ⟨t, ht, hw⟩ := hwall P
    rw [← Finset.sum_subset (Finset.subset_univ t)
      (fun i _ hi => integrand_zero _ P (hw i hi))]
    refine (Finset.sum_le_card_nsmul _ _ _
      (fun i _ => integrand_le (L i) P hC (hle i))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
      (mul_nonneg hC (mul_nonneg zero_le_two <| posPart_nonneg _))
  have hi (i : ι) : Integrable (integrand (L i)) angular :=
    Continuous.integrable_angular (by unfold integrand; fun_prop)
  simp_rw [budget_eq]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    (Continuous.integrable_angular (by fun_prop)) hsum).trans ?_
  have h : ∫ P : Plane, (P 0)⁺ ∂angular = 1 := by
    simpa [posPart_def] using integral_posPart_inner_angular axis
  rw [integral_const_mul, integral_const_mul, integral_const_mul, h, mul_one]

lemma budget_le (a : Low Q E) :
    a.budget ≤ (1 + a.h) / a.s * 2 := by
  have hc : 0 ≤ (1 + a.h) / a.s :=
    div_nonneg (add_nonneg zero_le_one a.h_nonneg) a.s_pos.le
  simpa using sum_budget_le (n := 1) (fun _ : Unit => a)
    (fun _ => ⟨Finset.univ, by simp⟩) hc (fun _ => le_rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Low
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Width
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width API

The second argument of `WidthLE` is the *log* width. As in the manuscript's
“Widths and representatives”, bounds concern all the embeddings. We allow
negative log width in this predicate alone; when using a nonnegative budget,
impose nonnegativity separately.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WidthLE

section Semiring

variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}

lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le

end Semiring

section Ring

variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}

lemma neg (hx : WidthLE x h) : WidthLE (-x) h := by
  intro σ
  rw [map_neg, norm_neg]
  exact hx σ

end Ring

end WidthLE

open NumberField

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generator and representative estimates for the digit prime

If `i*t ≤ j`, `P.quotPow j i t` is the integral quotient
`β_j / β_i ^ t`. This covers, for example, quotients by powers of `α`.
We give its log-width bound with error term `(t+1)*P.C`.
For the case `t = 1`, see `P.quot j i`.

We also include `P.div j x` (exact division by `β_j` for divisible inputs).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma β_lower (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp (j * P.c - P.C) ≤ ‖σ (P.β j)‖ :=
  P.β_lower' j σ

lemma β_pow_dvd_β {i j t : ℕ} (h : i * t ≤ j) : P.β i ^ t ∣ P.β j := by
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.span_singleton_pow,
    P.span_β, P.span_β, ← pow_mul]
  exact Ideal.pow_le_pow_right h

/-! ### Exact division by generator powers -/

lemma mul_divPow {i t} {x} (h : P.β i ^ t ∣ x) :
    P.β i ^ t * P.divPow i t x = x := by
  rw [divPow, dite_eq_left h]
  exact (Classical.choose_spec h).symm

/-- A width bound after division by a generator power.
If division wasn't exact, the result holds trivially since the function returned zero. -/
lemma width_divPow (i t) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.divPow i t x) (h - t * (i * P.c - P.C)) := by
  by_cases hd : P.β i ^ t ∣ x
  · intro σ
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (P.β_lower i σ) _) (norm_nonneg _)).trans ?_
    rw [← norm_pow, ← map_pow, ← norm_mul, ← map_mul, P.mul_divPow hd]
    exact hx σ
  · rw [divPow, dite_eq_right hd]
    exact WidthLE.zero

lemma mul_quotPow {i j t} (h : i * t ≤ j) :
    P.β i ^ t * P.quotPow j i t = P.β j :=
  P.mul_divPow (P.β_pow_dvd_β h)

lemma quotPow_mul {i j t} (h : i * t ≤ j) :
    P.quotPow j i t * P.β i ^ t = P.β j := by rw [mul_comm, P.mul_quotPow h]

lemma width_quotPow (j i t) :
    WidthLE (P.quotPow j i t) (j * P.c - t * (i * P.c) + (t + 1) * P.C) :=
  (P.width_divPow i t (P.width_β j)).mono (le_of_eq (by ring))

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Mask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The profile of a mask

A finite family of cells represents the minimum of their supports. A family
of finite site sets can also be used: each gives a cell by taking convex hull
with the origin.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Cell

variable (K L : Cell)

@[simp] lemma profile_le_profile : K.profile ≤ L.profile ↔ K ≤ L := K.support_le_support L

@[simp] lemma profile_sup : (K ⊔ L).profile = K.profile ⊔ L.profile :=
  Profile.toPL_injective (support_sup ..)

end Cell

namespace Profile

@[simp] theorem span_empty : span ∅ = 0 := by simp [span]

@[simp] theorem span_vertices (K : Cell) : span K.vertices = K.profile := by simp [span]

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Tree
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_insert _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Half-space decision trees

Sectors, their sides, and a logarithmic-depth binary search tree that sorts
points into bins. Branches may be taken on the boundaries arbitrarily.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

variable {n : ℕ} (f : Fan n)

lemma mem_inside_iff {i : Bin n} {P : Plane} :
    P ∈ f.inside i ↔ ∀ v ∈ f.sides i, 0 < ⟪v, P⟫ := by
  cases i <;>
    simp [inside, sides, normal, inner_sub_left, real_inner_smul_left]

lemma mem_cover_iff {i : Bin n} {P : Plane} :
    P ∈ f.cover i ↔ ∀ v ∈ f.sides i, 0 ≤ ⟪v, P⟫ := by
  cases i <;>
    simp [cover, sides, normal, inner_sub_left, real_inner_smul_left]

lemma inside_subset_cover (i : Bin n) : f.inside i ⊆ f.cover i :=
  fun _ hi => f.mem_cover_iff.mpr fun v hv => (f.mem_inside_iff.mp hi v hv).le

lemma unique {P : Plane} {i j : Bin n} (hi : P ∈ f.inside i) (hj : P ∈ f.cover j) :
    i = j := by
  by_cases bi : i = .back
  · subst i
    have hz : ⟪f.x, P⟫ < 0 := hi
    cases j
    · rfl
    all_goals simp only [cover, Set.mem_ofPred_eq] at hj
    all_goals exact (not_lt_of_ge hj.1 hz).elim
  have hz : 0 < ⟪f.x, P⟫ := by
    cases i
    · exact (bi rfl).elim
    all_goals simp only [inside, Set.mem_ofPred_eq] at hi
    all_goals exact hi.1
  have bj : j ≠ .back := by
    rintro rfl
    exact not_lt_of_ge (show ⟪f.x, P⟫ ≤ 0 from hj) hz
  -- Both in front. Compare the relevant endpoints via monotonicity.
  have m {a b : Fin (n + 1)} (h : a ≤ b) :
      f.cut a * ⟪f.x, P⟫ ≤ f.cut b * ⟪f.x, P⟫ :=
    mul_le_mul_of_nonneg_right (f.mono h) hz.le
  cases i
  · contradiction
  all_goals cases j
  all_goals try exact (bj rfl).elim
  all_goals simp only [inside, cover, Set.mem_ofPred_eq] at hi hj
  · rfl
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2.1)).elim
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2)).elim
  · exact (hi.2.1.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · rename_i i j
    rcases lt_trichotomy i j with h | h | h
    · exact (hi.2.2.not_ge ((m (a := i.succ) (b := j.castSucc) h).trans hj.2.1)).elim
    · rw [h]
    · exact (hi.2.1.not_ge (hj.2.2.trans (m (b := i.castSucc) (a := j.succ) h))).elim
  · exact (hi.2.2.not_ge ((m (Fin.le_last _)).trans hj.2)).elim
  · exact (hi.2.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · exact (hi.2.not_ge (hj.2.2.trans (m (Fin.le_last _)))).elim
  · rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_le_profile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_vertices _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holding geometry of a pulse

Common geometry for the pulse circuit syntax, construction, propagation,
and tangent calculation. See "The circuit" in t:unary.

Some cells are also needed as explicit configurations of sites:
`K0sites` for comparison in the mirror bound, `Kin` for input labels, and
`S` for the controller.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params

open scoped Classical

variable {q : ℕ} (p : Params q)

/-! ### Elementary inclusions -/

theorem smul_axis_mem_S : (1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])

theorem neg_smul_axis_mem_S : (-1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Sig
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vectors and the controller operation

The pulse starts from one vector of independent lane signals and uses a
controlled permutation of the lanes at every multiplication stage.
`scramble` acts on the actual signals; `permEntry` gives its decomposition
into sums and products. After extending scalars (for the symbolic splits in
the tangent argument) it acts as the ring automorphism `scrambleOver`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {n : ℕ} {E R S : Type}

theorem scramble_apply (π : E → Equiv.Perm (Fin n)) (x : Sig n E R)
    (i : Fin n) (e : E) :
    scramble π x i e = x ((π e).symm i) e := rfl

variable [CommRing R] [CommRing S]

variable (π : E → Equiv.Perm (Fin n))

theorem sigMap_scramble (f : R →+* S) (x : Sig n E R) :
    sigMap f (scramble π x) = scramble π (sigMap f x) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_CircuitOps
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holdings of pulse vectors
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable {U : Cell} {x y : Sig n E R}

theorem Held.mono (hx : Held V U x) {W : Cell} (h : W ≤ U) :
    Held V W x :=
  fun i z hz ↦ hx i z (h hz)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_CircuitMap
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Changing signal ring

A ring homomorphism can be applied pointwise to a pulse certificate.
Simultaneously we allow passing to a more informative view. This is
used when passing from an integer pulse to the leading signals in a
residue field after low residue copies.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {S : Type} [CommRing S] {V' : View Plane E}
variable (φ : R →+* S) (hv : V.center ≤ V'.center)

theorem Branch.map_out (g : Branch p n E R) (d : ℕ) :
    (g.map φ).out d = sigMap φ (g.out d) := by
  simp [out, map]

theorem Fork.map_raw (f : Fork p n E R) (ctrl) (d : ℕ) :
    (f.map φ).raw ctrl d = sigMap φ (f.raw ctrl d) := by
  simp [raw, map, Branch.map_out, sigMap_scramble]

include hv

theorem Branch.Valid.map {g : Branch p n E R} {W U X Y} (hg : g.Valid V W U X Y) :
    (g.map φ).Valid V' W U (sigMap φ X) (sigMap φ Y) where
  sum_x := by rw [← hg.sum_x, map_sum]; rfl
  sum_y := by rw [← hg.sum_y, map_sum]; rfl
  sum_w i j := by
    change (∑ l, sigMap φ (g.w i j l)) = sigMap φ (g.x i) * sigMap φ (g.y j)
    rw [← map_sum, hg.sum_w, map_mul]
  held_x i := ((hg.held_x i).sigMap φ).mono_view hv
  held_y j := ((hg.held_y j).sigMap φ).mono_view hv
  held_w i j l := ((hg.held_w i j l).sigMap φ).mono_view hv

variable {s : Setup p V n R} {f : Fork p n E R} {x u a v : Sig n E R}

theorem Fork.Valid.map (hf : f.Valid s a v) :
    (f.map φ).Valid (s.map φ hv) (sigMap φ a) (sigMap φ v) :=
  ⟨hf.fst.map φ hv, hf.snd.map φ hv⟩

theorem Gap.map (sp : Gap p V x u a) :
    Gap p V' (sigMap φ x) (sigMap φ u) (sigMap φ a) where
  add_eq := by rw [← sp.add_eq, map_add]
  held_up := (sp.held_up.sigMap φ).mono_view hv
  held_down := (sp.held_down.sigMap φ).mono_view hv

theorem Run.map {d : ℕ} (hr : Run s u a d v) :
    Run (s.map φ hv) (sigMap φ u) (sigMap φ a) d (sigMap φ v) := by
  induction hr with
  | start sp => exact .start (sp.map φ hv)
  | @step d v v' a' f _ hf sp ih =>
    refine .step (a' := sigMap φ a') ih (hf.map φ hv) ?_
    rw [Fork.map_raw]
    exact sp.map φ hv

theorem Fork.Final.map (hf : f.Final s) : (f.map φ).Final (s.map φ hv) := by
  obtain ⟨_, _, _, hr, hf⟩ := hf
  exact ⟨_, _, _, hr.map φ hv, hf.map φ hv⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

section Natural
variable (m n : ℕ)

theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..

theorem nat_ceil (x : ℝ) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < (max x 0) +ₗ 1 ∧
    (x ≤ 0 → (⌈x⌉₊ : ℝ) = 0) := by
  refine ⟨Nat.le_ceil _, ?_, fun h => by simp [Nat.ceil_eq_zero.mpr h]⟩
  rcases le_total x 0 with h|h
  · simp [Nat.ceil_eq_zero.mpr h, max_eq_right h, RealTerm.add]
  · rw [max_eq_left h]; exact Nat.ceil_lt_add_one h
end Natural

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_insert _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the regular bins

* Bin count and width bounds.
* Open sector characterization.
* Negative and positive input bins.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

theorem card_bin : Fintype.card p.Bin = p.count + 3 := Fan.Bin.card

private theorem ec5220_1133_1_20 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec5220_1133_1_33 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (@LT.lt Real Real.instLT (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec5220_1133_1_14 q p)

private theorem ec5220_1133_1_61 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec5220_1133_1_14 q p)

private theorem ec5220_1133_1_154 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec5220_1133_1_165 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s ec5220_1133_1_113 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_166 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 212628) ec5220_1133_1_107 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_171 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_182 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_186 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s ec5220_1133_1_107 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_190 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_191 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_193 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_194 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1956) ec5220_1133_1_105 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_200 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_202 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec5220_1133_1_105), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 s ec5220_1133_1_105 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1956) ec5220_1133_1_105

private theorem ec5220_1133_1_209 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec5220_1133_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 212628) ec5220_1133_1_107

private theorem ec5220_1133_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec5220_1133_1_113) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec5220_1133_1_113

private theorem ec5220_1133_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_33 q p ec5220_1133_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 65))).1

private theorem ec5220_1133_1_298 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec5220_1133_1_306 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec5220_1133_1_345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_61 q p ec5220_1133_1_55 (@Eq.refl Bool Bool.true)

private theorem ec5220_1133_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_61 q p ec5220_1133_1_39 (@Eq.refl Bool Bool.true)).2

private theorem ec5220_1133_1_350 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_345 q p).2

private theorem ec5220_1133_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_14 q p) → @LE.le Real Real.instLE (ec5220_1133_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_61 q p ec5220_1133_1_44 (@Eq.refl Bool Bool.true)).2

private theorem ec5220_1133_1_355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_351 q p).2.1

private theorem ec5220_1133_1_356 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_349 q p).2.1

private theorem ec5220_1133_1_357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1133_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_350 q p).2.1

private theorem ec5220_1133_1_413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_405 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec5220_1133_1_405 q p)

private theorem ec5220_1133_1_418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_405 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_405 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_413 q p).2

private theorem ec5220_1133_1_419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_405 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_405 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_413 q p).1

private theorem ec5220_1133_1_429 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec5220_1133_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) ec5220_1133_1_69)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1133_1_135 ec5220_1133_1_69 Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec5220_1133_1_50)

private theorem ec5220_1133_1_440 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_428 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec5220_1133_1_428 q p)

private theorem ec5220_1133_1_447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_428 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_440 q p).1

private theorem ec5220_1133_1_448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_428 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p))) (@LE.le Real Real.instLE (ec5220_1133_1_428 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_440 q p).2

private theorem ec5220_1133_1_460 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_451 q p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec5220_1133_1_451 q p)

private theorem ec5220_1133_1_480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec5220_1133_1_397 ec5220_1133_1_58) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec5220_1133_1_58) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec5220_1133_1_58) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec5220_1133_1_397 ec5220_1133_1_58 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec5220_1133_1_494 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431

private theorem ec5220_1133_1_496 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 ec5220_1133_1_68 ec5220_1133_1_431 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431

private theorem ec5220_1133_1_499 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431

private theorem ec5220_1133_1_503 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec5220_1133_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec5220_1133_1_69)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1133_1_411 ec5220_1133_1_69 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec5220_1133_1_531 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 ec5220_1133_1_117 ec5220_1133_1_500 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_533 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_535 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500

private theorem ec5220_1133_1_537 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_536

private theorem ec5220_1133_1_541 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_536 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_536 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_536

private theorem ec5220_1133_1_543 :
    @LE.le Real Real.instLE ec5220_1133_1_135 ec5220_1133_1_131 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec5220_1133_1_135 ec5220_1133_1_131 ec5220_1133_1_429

private theorem ec5220_1133_1_544 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_536

private theorem ec5220_1133_1_555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec5220_1133_1_399 (ec5220_1133_1_401 q p)) (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec5220_1133_1_399 (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec5220_1133_1_564 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_559 q p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec5220_1133_1_559 q p)

private theorem ec5220_1133_1_565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)

private theorem ec5220_1133_1_573 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_401 q p) → @LE.le Real Real.instLE (ec5220_1133_1_401 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_451 q p) (ec5220_1133_1_401 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_401 q p)))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_565 q p).2.2.2.2

private theorem ec5220_1133_1_588 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_589 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_590 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_592 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_181 ec5220_1133_1_551 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551

private theorem ec5220_1133_1_595 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_591

private theorem ec5220_1133_1_596 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_591

private theorem ec5220_1133_1_597 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_591

private theorem ec5220_1133_1_598 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_591

private theorem ec5220_1133_1_599 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_591 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_591 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_591

private theorem ec5220_1133_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_605 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_606 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 ec5220_1133_1_95 ec5220_1133_1_566 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_610 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566

private theorem ec5220_1133_1_611 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_600

private theorem ec5220_1133_1_612 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_600 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_600

private theorem ec5220_1133_1_613 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_600

private theorem ec5220_1133_1_614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) ec5220_1133_1_89 (ec5220_1133_1_571 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_119 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) ec5220_1133_1_87 (ec5220_1133_1_574 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) ec5220_1133_1_119 (ec5220_1133_1_575 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_623 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 ec5220_1133_1_48 ec5220_1133_1_581 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581

private theorem ec5220_1133_1_626 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581

private theorem ec5220_1133_1_627 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_89 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_628 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_119 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_629 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581

private theorem ec5220_1133_1_630 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_632 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p)

private theorem ec5220_1133_1_633 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_89 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_636 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 696596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 696596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 696596) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p)

private theorem ec5220_1133_1_637 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 457128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 457128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 457128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p)

private theorem ec5220_1133_1_638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_625 q p)

private theorem ec5220_1133_1_639 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_624 q p)

private theorem ec5220_1133_1_640 :
    @LE.le Real Real.instLE ec5220_1133_1_69 ec5220_1133_1_411 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec5220_1133_1_411 ec5220_1133_1_69 ec5220_1133_1_503

private theorem ec5220_1133_1_641 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_625 q p)

private theorem ec5220_1133_1_642 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_625 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_625 q p)

private theorem ec5220_1133_1_643 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_617 q p)

private theorem ec5220_1133_1_644 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_624 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_624 q p)

private theorem ec5220_1133_1_645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_617 q p)

private theorem ec5220_1133_1_646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_624 q p)

private theorem ec5220_1133_1_647 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_617 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_617 q p)

private theorem ec5220_1133_1_650 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_448 q p).2.2.1 ((ec5220_1133_1_418 q p).2.2.1 (ec5220_1133_1_33 q p ec5220_1133_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 125))).1)

private theorem ec5220_1133_1_665 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec5220_1133_1_516) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec5220_1133_1_516 Bool.false (nat_lit 10000) (nat_lit 1) ec5220_1133_1_480

private theorem ec5220_1133_1_672 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 d t :=
  ec5220_1133_1_200 ec5220_1133_1_653

private theorem ec5220_1133_1_673 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) ec5220_1133_1_101 (ec5220_1133_1_656 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_101 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_676 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42456055936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42456055936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42456055936) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_101 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)

private theorem ec5220_1133_1_677 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_105 d) :=
  ec5220_1133_1_182 ec5220_1133_1_653

private theorem ec5220_1133_1_678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)

private theorem ec5220_1133_1_680 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 ec5220_1133_1_105 ec5220_1133_1_653 :=
  ec5220_1133_1_202 ec5220_1133_1_653

private theorem ec5220_1133_1_682 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_105 d) :=
  ec5220_1133_1_190 ec5220_1133_1_653

private theorem ec5220_1133_1_683 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_105 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_190 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_686 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_679 q p)

private theorem ec5220_1133_1_687 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_105 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_182 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_688 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_679 q p)

private theorem ec5220_1133_1_689 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_681

private theorem ec5220_1133_1_690 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) ec5220_1133_1_105 (ec5220_1133_1_657 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_202 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_691 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_200 (ec5220_1133_1_657 q p)

private theorem ec5220_1133_1_692 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_679 q p)

private theorem ec5220_1133_1_693 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec5220_1133_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec5220_1133_1_681

private theorem ec5220_1133_1_695 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_685 q p)

private theorem ec5220_1133_1_696 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_559 q p) → @LE.le Real Real.instLE (ec5220_1133_1_559 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1133_1_451 q p) → @LE.le Real Real.instLE (ec5220_1133_1_451 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_451 q p)))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_678 q p).2.2.2.2

private theorem ec5220_1133_1_698 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_685 q p)

private theorem ec5220_1133_1_699 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_685 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_685 q p)

private theorem ec5220_1133_1_702 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_209 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_703 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_171 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_704 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) ec5220_1133_1_107 (ec5220_1133_1_664 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_186 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_705 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_191 (ec5220_1133_1_664 q p)

private theorem ec5220_1133_1_707 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LE.le Real Real.instLE (ec5220_1133_1_700 q p) (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec5220_1133_1_700 q p)))) (And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec5220_1133_1_700 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec5220_1133_1_700 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@LE.le Real Real.instLE (ec5220_1133_1_700 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec5220_1133_1_700 q p))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec5220_1133_1_700 q p)

private theorem ec5220_1133_1_708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_701 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_701 q p)

private theorem ec5220_1133_1_710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_52 (ec5220_1133_1_694 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)

private theorem ec5220_1133_1_713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)

private theorem ec5220_1133_1_714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)

private theorem ec5220_1133_1_715 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 ec5220_1133_1_8 ec5220_1133_1_236 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 ec5220_1133_1_8 ec5220_1133_1_135 ec5220_1133_1_236 ec5220_1133_1_496

private theorem ec5220_1133_1_716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_712 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec5220_1133_1_712 q p)

private theorem ec5220_1133_1_717 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_712 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_712 q p)

private theorem ec5220_1133_1_720 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) ec5220_1133_1_107 (ec5220_1133_1_697 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_186 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_721 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_191 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_722 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_107 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_209 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_723 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_171 (ec5220_1133_1_697 q p)

private theorem ec5220_1133_1_724 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_719 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_719 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_719 q p)

private theorem ec5220_1133_1_729 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (c : Real), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_706 q p) → @LE.le Real Real.instLE (ec5220_1133_1_706 q p) c → @LT.lt Real Real.instLT ec5220_1133_1_142 c :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec5220_1133_1_142 (ec5220_1133_1_706 q p)

private theorem ec5220_1133_1_731 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) ec5220_1133_1_69 ec5220_1133_1_185 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_185) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_688 q p ec5220_1133_1_69 ec5220_1133_1_185

private theorem ec5220_1133_1_736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec5220_1133_1_728 q p) ec5220_1133_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec5220_1133_1_728 q p)) (@Nat.cast Real Real.instNatCast ec5220_1133_1_50)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec5220_1133_1_728 q p) ec5220_1133_1_50

private theorem ec5220_1133_1_739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) ec5220_1133_1_294 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) (Nat.mul (Nat.succ n) ec5220_1133_1_294) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_712 q p) ec5220_1133_1_294

private theorem ec5220_1133_1_752 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 ec5220_1133_1_56 ec5220_1133_1_402 :=
  ec5220_1133_1_532 ec5220_1133_1_56 ec5220_1133_1_37 ec5220_1133_1_402 ec5220_1133_1_531

private theorem ec5220_1133_1_753 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)

private theorem ec5220_1133_1_755 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) ec5220_1133_1_66 (ec5220_1133_1_743 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)

private theorem ec5220_1133_1_756 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627396) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627396) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627396) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_66 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)

private theorem ec5220_1133_1_759 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_754 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_754 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_754 q p)

private theorem ec5220_1133_1_761 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_42 (ec5220_1133_1_748 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)

private theorem ec5220_1133_1_762 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)

private theorem ec5220_1133_1_764 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)

private theorem ec5220_1133_1_768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_763 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_763 q p)

private theorem ec5220_1133_1_769 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec5220_1133_1_401 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec5220_1133_1_559 q p) (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 0) (ec5220_1133_1_555 q p)

private theorem ec5220_1133_1_771 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) ec5220_1133_1_354 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) ec5220_1133_1_393 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) (Nat.add ec5220_1133_1_354 ec5220_1133_1_393) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_712 q p) ec5220_1133_1_354 ec5220_1133_1_393

private theorem ec5220_1133_1_784 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_112 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_785 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) ec5220_1133_1_112 (ec5220_1133_1_774 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_786 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_112 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)

private theorem ec5220_1133_1_789 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_788 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_788 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_788 q p)

private theorem ec5220_1133_1_790 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_788 q p)

private theorem ec5220_1133_1_801 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_99 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_802 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_99 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_803 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10586161184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10586161184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10586161184) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_806 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) ec5220_1133_1_99 (ec5220_1133_1_791 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)

private theorem ec5220_1133_1_807 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_804 q p)

private theorem ec5220_1133_1_808 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_804 q p)

private theorem ec5220_1133_1_809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_804 q p)

private theorem ec5220_1133_1_813 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_814 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_187 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_815 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_187 (ec5220_1133_1_799 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_816 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5171072) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5171072) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5171072) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_187 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)

private theorem ec5220_1133_1_817 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_818 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_819 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_820 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_821 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_811 q p)

private theorem ec5220_1133_1_822 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_91 ec5220_1133_1_501 :=
  ec5220_1133_1_589 ec5220_1133_1_91 ec5220_1133_1_35 ec5220_1133_1_501 ec5220_1133_1_592

private theorem ec5220_1133_1_824 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) ec5220_1133_1_69 ec5220_1133_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_170) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_809 q p ec5220_1133_1_69 ec5220_1133_1_170

private theorem ec5220_1133_1_825 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 ec5220_1133_1_62 ec5220_1133_1_517 :=
  ec5220_1133_1_605 ec5220_1133_1_62 ec5220_1133_1_37 ec5220_1133_1_517 ec5220_1133_1_606

private theorem ec5220_1133_1_826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_120 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_827 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_828 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) ec5220_1133_1_120 (ec5220_1133_1_823 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_830 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2637627404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2637627404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2637627404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_120 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p)

private theorem ec5220_1133_1_831 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_829 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_829 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_829 q p)

private theorem ec5220_1133_1_832 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) ec5220_1133_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69)) (Nat.mul n ec5220_1133_1_247) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_820 q p ec5220_1133_1_69 ec5220_1133_1_247

private theorem ec5220_1133_1_833 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) ec5220_1133_1_67 (ec5220_1133_1_523 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_636 q p ec5220_1133_1_67 (ec5220_1133_1_41 q p) (ec5220_1133_1_523 q p) (ec5220_1133_1_615 q p)

private theorem ec5220_1133_1_834 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) ec5220_1133_1_47 (ec5220_1133_1_525 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_630 q p ec5220_1133_1_47 (ec5220_1133_1_41 q p) (ec5220_1133_1_525 q p) (ec5220_1133_1_619 q p)

private theorem ec5220_1133_1_835 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) ec5220_1133_1_49 (ec5220_1133_1_521 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_637 q p ec5220_1133_1_49 (ec5220_1133_1_41 q p) (ec5220_1133_1_521 q p) (ec5220_1133_1_620 q p)

private theorem ec5220_1133_1_836 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 ec5220_1133_1_4 ec5220_1133_1_270 :=
  ec5220_1133_1_532 ec5220_1133_1_4 ec5220_1133_1_35 ec5220_1133_1_270 ec5220_1133_1_752

private theorem ec5220_1133_1_837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 ec5220_1133_1_18 ec5220_1133_1_275 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 ec5220_1133_1_18 ec5220_1133_1_516 ec5220_1133_1_275 ec5220_1133_1_623

private theorem ec5220_1133_1_850 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) ec5220_1133_1_113 (ec5220_1133_1_844 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_165 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_851 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_219 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_852 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_193 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_853 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_196 (ec5220_1133_1_844 q p)

private theorem ec5220_1133_1_854 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 ec5220_1133_1_51 ec5220_1133_1_406 :=
  ec5220_1133_1_672 ec5220_1133_1_51 ec5220_1133_1_520 ec5220_1133_1_406 ec5220_1133_1_680

private theorem ec5220_1133_1_855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) ec5220_1133_1_45 (ec5220_1133_1_515 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_675 q p ec5220_1133_1_45 (ec5220_1133_1_416 q p) (ec5220_1133_1_515 q p) (ec5220_1133_1_673 q p)

private theorem ec5220_1133_1_856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) ec5220_1133_1_51 (ec5220_1133_1_412 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_691 q p ec5220_1133_1_51 ec5220_1133_1_520 (ec5220_1133_1_412 q p) (ec5220_1133_1_690 q p)

private theorem ec5220_1133_1_860 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) ec5220_1133_1_113 (ec5220_1133_1_859 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_165 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_193 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_862 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_863 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_93 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_864 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_93 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_866 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_196 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_868 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) ec5220_1133_1_54 (ec5220_1133_1_542 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_703 q p ec5220_1133_1_54 (ec5220_1133_1_415 q p) (ec5220_1133_1_542 q p) (ec5220_1133_1_704 q p)

private theorem ec5220_1133_1_869 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_113 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_219 (ec5220_1133_1_859 q p)

private theorem ec5220_1133_1_870 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) ec5220_1133_1_93 (ec5220_1133_1_858 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p)

private theorem ec5220_1133_1_871 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_865 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_865 q p)

private theorem ec5220_1133_1_872 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_865 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_865 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_865 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_865 q p)

private theorem ec5220_1133_1_874 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_46 ec5220_1133_1_403 :=
  ec5220_1133_1_589 ec5220_1133_1_46 ec5220_1133_1_36 ec5220_1133_1_403 ec5220_1133_1_822

private theorem ec5220_1133_1_876 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) (ec5220_1133_1_401 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_52 ec5220_1133_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_714 q p ec5220_1133_1_24 (ec5220_1133_1_401 q p) (ec5220_1133_1_579 q p) (ec5220_1133_1_710 q p)

private theorem ec5220_1133_1_877 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_24 (ec5220_1133_1_579 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_24 (ec5220_1133_1_401 q p) (ec5220_1133_1_579 q p) (ec5220_1133_1_710 q p)

private theorem ec5220_1133_1_878 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_221 (ec5220_1133_1_873 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_880 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_881 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)

private theorem ec5220_1133_1_883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_879 q p)

private theorem ec5220_1133_1_884 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) ec5220_1133_1_54 (ec5220_1133_1_550 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_723 q p ec5220_1133_1_54 (ec5220_1133_1_445 q p) (ec5220_1133_1_550 q p) (ec5220_1133_1_720 q p)

private theorem ec5220_1133_1_887 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 ec5220_1133_1_11 ec5220_1133_1_239 :=
  ec5220_1133_1_605 ec5220_1133_1_11 ec5220_1133_1_411 ec5220_1133_1_239 ec5220_1133_1_825

private theorem ec5220_1133_1_888 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) ec5220_1133_1_6 ec5220_1133_1_276 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_630 q p ec5220_1133_1_6 (ec5220_1133_1_417 q p) ec5220_1133_1_276 (ec5220_1133_1_834 q p)

private theorem ec5220_1133_1_889 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) ec5220_1133_1_25 ec5220_1133_1_286 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_637 q p ec5220_1133_1_25 (ec5220_1133_1_415 q p) ec5220_1133_1_286 (ec5220_1133_1_835 q p)

private theorem ec5220_1133_1_890 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) ec5220_1133_1_17 ec5220_1133_1_250 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_636 q p ec5220_1133_1_17 (ec5220_1133_1_416 q p) ec5220_1133_1_250 (ec5220_1133_1_833 q p)

private theorem ec5220_1133_1_891 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) ec5220_1133_1_69 ec5220_1133_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_281) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_879 q p) ec5220_1133_1_69 ec5220_1133_1_281

private theorem ec5220_1133_1_894 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 ec5220_1133_1_653 ec5220_1133_1_2 ec5220_1133_1_255 :=
  ec5220_1133_1_672 ec5220_1133_1_2 ec5220_1133_1_34 ec5220_1133_1_255 ec5220_1133_1_854

private theorem ec5220_1133_1_896 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec5220_1133_1_105 (ec5220_1133_1_657 q p) ec5220_1133_1_2 ec5220_1133_1_255 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_691 q p ec5220_1133_1_2 (ec5220_1133_1_41 q p) ec5220_1133_1_255 (ec5220_1133_1_856 q p)

private theorem ec5220_1133_1_897 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 ec5220_1133_1_13 ec5220_1133_1_253 :=
  ec5220_1133_1_589 ec5220_1133_1_13 ec5220_1133_1_34 ec5220_1133_1_253 ec5220_1133_1_874

private theorem ec5220_1133_1_898 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) ec5220_1133_1_16 ec5220_1133_1_274 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_675 q p ec5220_1133_1_16 (ec5220_1133_1_404 q p) ec5220_1133_1_274 (ec5220_1133_1_855 q p)

private theorem ec5220_1133_1_899 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) ec5220_1133_1_27 ec5220_1133_1_277 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) ec5220_1133_1_27 (ec5220_1133_1_727 q p) ec5220_1133_1_277 (ec5220_1133_1_755 q p)

private theorem ec5220_1133_1_901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_0 ec5220_1133_1_288 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_0 (ec5220_1133_1_732 q p) ec5220_1133_1_288 (ec5220_1133_1_761 q p)

private theorem ec5220_1133_1_902 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_664 q p) ec5220_1133_1_30 ec5220_1133_1_295 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_703 q p ec5220_1133_1_30 (ec5220_1133_1_445 q p) ec5220_1133_1_295 (ec5220_1133_1_868 q p)

private theorem ec5220_1133_1_906 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 212628) ec5220_1133_1_107 (ec5220_1133_1_697 q p) ec5220_1133_1_30 ec5220_1133_1_295 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_723 q p ec5220_1133_1_30 (ec5220_1133_1_473 q p) ec5220_1133_1_295 (ec5220_1133_1_884 q p)

private theorem ec5220_1133_1_907 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_52 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_713 q p (nat_lit 1) (ec5220_1133_1_559 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_877 q p)

private theorem ec5220_1133_1_908 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_181 (nat_lit 1)) :=
  ec5220_1133_1_588 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec5220_1133_1_897

private theorem ec5220_1133_1_909 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) ec5220_1133_1_38 (ec5220_1133_1_747 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_786 q p ec5220_1133_1_38 ec5220_1133_1_135 (ec5220_1133_1_747 q p) (ec5220_1133_1_785 q p)

private theorem ec5220_1133_1_913 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_101 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_674 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42456055936)) (ec5220_1133_1_898 q p)

private theorem ec5220_1133_1_914 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) ec5220_1133_1_64 (ec5220_1133_1_661 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_803 q p ec5220_1133_1_64 (ec5220_1133_1_594 q p) (ec5220_1133_1_661 q p) (ec5220_1133_1_806 q p)

private theorem ec5220_1133_1_916 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_106 (ec5220_1133_1_670 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_813 q p ec5220_1133_1_106 (ec5220_1133_1_594 q p) (ec5220_1133_1_670 q p) (ec5220_1133_1_815 q p)

private theorem ec5220_1133_1_918 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_66 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_753 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627396)) (ec5220_1133_1_899 q p)

private theorem ec5220_1133_1_921 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) ec5220_1133_1_53 (ec5220_1133_1_660 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_827 q p ec5220_1133_1_53 (ec5220_1133_1_706 q p) (ec5220_1133_1_660 q p) (ec5220_1133_1_828 q p)

private theorem ec5220_1133_1_923 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) ec5220_1133_1_26 ec5220_1133_1_267 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_786 q p ec5220_1133_1_26 (ec5220_1133_1_732 q p) ec5220_1133_1_267 (ec5220_1133_1_909 q p)

private theorem ec5220_1133_1_924 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) ec5220_1133_1_68 (ec5220_1133_1_744 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_853 q p ec5220_1133_1_68 (ec5220_1133_1_732 q p) (ec5220_1133_1_744 q p) (ec5220_1133_1_850 q p)

private theorem ec5220_1133_1_925 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) ec5220_1133_1_12 ec5220_1133_1_266 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_803 q p ec5220_1133_1_12 (ec5220_1133_1_582 q p) ec5220_1133_1_266 (ec5220_1133_1_914 q p)

private theorem ec5220_1133_1_926 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_57 (ec5220_1133_1_552 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_813 q p ec5220_1133_1_57 (ec5220_1133_1_417 q p) (ec5220_1133_1_552 q p) (ec5220_1133_1_916 q p)

private theorem ec5220_1133_1_930 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) ec5220_1133_1_68 (ec5220_1133_1_847 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_866 q p ec5220_1133_1_68 ec5220_1133_1_135 (ec5220_1133_1_847 q p) (ec5220_1133_1_860 q p)

private theorem ec5220_1133_1_931 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) ec5220_1133_1_52 (ec5220_1133_1_848 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_862 q p ec5220_1133_1_52 ec5220_1133_1_135 (ec5220_1133_1_848 q p) (ec5220_1133_1_870 q p)

private theorem ec5220_1133_1_933 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) ec5220_1133_1_29 ec5220_1133_1_257 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_827 q p ec5220_1133_1_29 (ec5220_1133_1_582 q p) ec5220_1133_1_257 (ec5220_1133_1_921 q p)

private theorem ec5220_1133_1_934 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_98 (ec5220_1133_1_857 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_881 q p ec5220_1133_1_98 ec5220_1133_1_135 (ec5220_1133_1_857 q p) (ec5220_1133_1_878 q p)

private theorem ec5220_1133_1_936 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_112 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_784 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627400)) (ec5220_1133_1_923 q p)

private theorem ec5220_1133_1_938 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_99 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_801 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10586161184)) (ec5220_1133_1_925 q p)

private theorem ec5220_1133_1_940 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) ec5220_1133_1_1 ec5220_1133_1_293 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_813 q p ec5220_1133_1_1 (ec5220_1133_1_473 q p) ec5220_1133_1_293 (ec5220_1133_1_926 q p)

private theorem ec5220_1133_1_943 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p)) (ec5220_1133_1_727 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 ec5220_1133_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_852 q p ec5220_1133_1_8 (ec5220_1133_1_727 q p) ec5220_1133_1_236 (ec5220_1133_1_924 q p)

private theorem ec5220_1133_1_944 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) ec5220_1133_1_8 ec5220_1133_1_236 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_853 q p ec5220_1133_1_8 (ec5220_1133_1_727 q p) ec5220_1133_1_236 (ec5220_1133_1_924 q p)

private theorem ec5220_1133_1_946 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_187 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_814 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5171072)) (ec5220_1133_1_940 q p)

private theorem ec5220_1133_1_947 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_712 q p) (Nat.add ec5220_1133_1_296 ec5220_1133_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_712 q p) (ec5220_1133_1_414 q p) (ec5220_1133_1_559 q p) ec5220_1133_1_296 ec5220_1133_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_712 q p) (ec5220_1133_1_401 q p) ec5220_1133_1_212 (nat_lit 2) (ec5220_1133_1_713 q p ec5220_1133_1_24 (ec5220_1133_1_401 q p) (ec5220_1133_1_579 q p) (ec5220_1133_1_710 q p))) (ec5220_1133_1_714 q p (nat_lit 1) (ec5220_1133_1_559 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_877 q p)) (ec5220_1133_1_769 q p)

private theorem ec5220_1133_1_948 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_518 (ec5220_1133_1_945 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_950 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_952 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)

private theorem ec5220_1133_1_953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_954 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_955 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_956 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_957 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_958 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_960 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_961 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_951 q p)

private theorem ec5220_1133_1_963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_41 q p) ec5220_1133_1_587 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec5220_1133_1_41 q p)) (Nat.mul n ec5220_1133_1_587) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_960 q p (ec5220_1133_1_41 q p) ec5220_1133_1_587

private theorem ec5220_1133_1_964 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) ec5220_1133_1_24 (ec5220_1133_1_749 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_862 q p ec5220_1133_1_24 (ec5220_1133_1_732 q p) (ec5220_1133_1_749 q p) (ec5220_1133_1_931 q p)

private theorem ec5220_1133_1_965 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p)) (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113 ec5220_1133_1_8) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_861 q p ec5220_1133_1_8 (ec5220_1133_1_732 q p) (ec5220_1133_1_750 q p) (ec5220_1133_1_930 q p)

private theorem ec5220_1133_1_966 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) ec5220_1133_1_8 (ec5220_1133_1_750 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_866 q p ec5220_1133_1_8 (ec5220_1133_1_732 q p) (ec5220_1133_1_750 q p) (ec5220_1133_1_930 q p)

private theorem ec5220_1133_1_967 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_40 (ec5220_1133_1_772 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_881 q p ec5220_1133_1_40 (ec5220_1133_1_732 q p) (ec5220_1133_1_772 q p) (ec5220_1133_1_934 q p)

private theorem ec5220_1133_1_969 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_19 ec5220_1133_1_232 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_881 q p ec5220_1133_1_19 (ec5220_1133_1_742 q p) ec5220_1133_1_232 (ec5220_1133_1_967 q p)

private theorem ec5220_1133_1_970 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_516 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec5220_1133_1_48 ec5220_1133_1_581 (Nat.add ec5220_1133_1_299 ec5220_1133_1_398) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_516 (nat_lit 0) (ec5220_1133_1_74 ec5220_1133_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec5220_1133_1_618) (ec5220_1133_1_629 ec5220_1133_1_18 ec5220_1133_1_516 ec5220_1133_1_275 ec5220_1133_1_623) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_618 ec5220_1133_1_299 ec5220_1133_1_398 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_618 ec5220_1133_1_213 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec5220_1133_1_618 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec5220_1133_1_618) (ec5220_1133_1_626 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec5220_1133_1_837) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_618 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec5220_1133_1_69) ec5220_1133_1_516 ec5220_1133_1_179 ec5220_1133_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_618 ec5220_1133_1_69 ec5220_1133_1_102 (nat_lit 10000) (ec5220_1133_1_629 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec5220_1133_1_837)) (ec5220_1133_1_626 ec5220_1133_1_18 ec5220_1133_1_516 ec5220_1133_1_275 ec5220_1133_1_623) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1133_1_516 ec5220_1133_1_69 Bool.false (nat_lit 10000) (nat_lit 0) ec5220_1133_1_480)))

private theorem ec5220_1133_1_971 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec5220_1133_1_516) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1133_1_14 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec5220_1133_1_516 (ec5220_1133_1_14 q p) (ec5220_1133_1_20 q p) ec5220_1133_1_970

private theorem ec5220_1133_1_972 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_14 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_516 (ec5220_1133_1_14 q p) ec5220_1133_1_970 (ec5220_1133_1_20 q p)

private theorem ec5220_1133_1_973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1133_1_14 q p) ec5220_1133_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_349 q p).1 (ec5220_1133_1_972 q p)

private theorem ec5220_1133_1_974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1133_1_428 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1133_1_448 q p).1 ((ec5220_1133_1_418 q p).1 ((ec5220_1133_1_351 q p).1 (ec5220_1133_1_972 q p)))

private theorem ec5220_1133_1_975 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_882 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295308)) (ec5220_1133_1_969 q p)

private theorem ec5220_1133_1_976 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@Max.max Real Real.instMax (ec5220_1133_1_700 q p) ec5220_1133_1_80) (ec5220_1133_1_700 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec5220_1133_1_700 q p) ec5220_1133_1_80).2.2.2 ((ec5220_1133_1_696 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_508 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_559 q p) (nat_lit 0) ec5220_1133_1_116 (ec5220_1133_1_716 q p) (ec5220_1133_1_907 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_771 q p Bool.false Bool.false (ec5220_1133_1_739 q p Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_712 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_401 q p) (nat_lit 0) ec5220_1133_1_172 (ec5220_1133_1_717 q p) (ec5220_1133_1_876 q p) (ec5220_1133_1_297 q p))) (ec5220_1133_1_947 q p))) (ec5220_1133_1_650 q p))

private theorem ec5220_1133_1_977 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_514 (ec5220_1133_1_942 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_514 ec5220_1133_1_520 (ec5220_1133_1_942 q p) (ec5220_1133_1_948 q p)

private theorem ec5220_1133_1_978 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_506 (ec5220_1133_1_941 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_506 (ec5220_1133_1_415 q p) (ec5220_1133_1_941 q p) (ec5220_1133_1_977 q p)

private theorem ec5220_1133_1_979 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_493) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_493 ec5220_1133_1_36 (ec5220_1133_1_939 q p) (ec5220_1133_1_978 q p)

private theorem ec5220_1133_1_980 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_493 (ec5220_1133_1_939 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_493 ec5220_1133_1_36 (ec5220_1133_1_939 q p) (ec5220_1133_1_978 q p)

private theorem ec5220_1133_1_981 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_478 (ec5220_1133_1_937 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_478 (ec5220_1133_1_417 q p) (ec5220_1133_1_937 q p) (ec5220_1133_1_980 q p)

private theorem ec5220_1133_1_982 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec5220_1133_1_681 (Nat.add ec5220_1133_1_444 ec5220_1133_1_474) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_681 ec5220_1133_1_444 ec5220_1133_1_474 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_681 ec5220_1133_1_126 ec5220_1133_1_84 ec5220_1133_1_230 ec5220_1133_1_317 (ec5220_1133_1_689 ec5220_1133_1_69 ec5220_1133_1_164 (nat_lit 425) (ec5220_1133_1_682 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec5220_1133_1_894)) (ec5220_1133_1_693 ec5220_1133_1_34 ec5220_1133_1_279 (nat_lit 32) (ec5220_1133_1_677 ec5220_1133_1_2 ec5220_1133_1_34 ec5220_1133_1_255 ec5220_1133_1_854)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec5220_1133_1_181 ec5220_1133_1_551 (Nat.add ec5220_1133_1_490 ec5220_1133_1_725) ec5220_1133_1_126 ec5220_1133_1_84 (Nat.mul (nat_lit 425) ec5220_1133_1_263) (Nat.mul (nat_lit 32) ec5220_1133_1_338) (ec5220_1133_1_595 ec5220_1133_1_69 ec5220_1133_1_263 (nat_lit 425) (ec5220_1133_1_590 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec5220_1133_1_897)) (ec5220_1133_1_598 ec5220_1133_1_34 ec5220_1133_1_338 (nat_lit 32) (ec5220_1133_1_588 ec5220_1133_1_13 ec5220_1133_1_34 ec5220_1133_1_253 ec5220_1133_1_874)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_596 ec5220_1133_1_490 ec5220_1133_1_725 Bool.false Bool.false (ec5220_1133_1_597 ec5220_1133_1_468 Bool.false (nat_lit 127) (ec5220_1133_1_599 ec5220_1133_1_69 ec5220_1133_1_36 ec5220_1133_1_262 ec5220_1133_1_362 ec5220_1133_1_908 (ec5220_1133_1_590 ec5220_1133_1_46 ec5220_1133_1_36 ec5220_1133_1_403 ec5220_1133_1_822) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec5220_1133_1_69 ec5220_1133_1_411 ec5220_1133_1_36 ec5220_1133_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec5220_1133_1_36 ec5220_1133_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec5220_1133_1_596 ec5220_1133_1_505 ec5220_1133_1_580 Bool.false Bool.false (ec5220_1133_1_599 ec5220_1133_1_144 ec5220_1133_1_78 ec5220_1133_1_320 ec5220_1133_1_400 (ec5220_1133_1_598 ec5220_1133_1_69 ec5220_1133_1_262 (nat_lit 297) ec5220_1133_1_908) (ec5220_1133_1_595 ec5220_1133_1_35 ec5220_1133_1_383 (nat_lit 32) (ec5220_1133_1_590 ec5220_1133_1_91 ec5220_1133_1_35 ec5220_1133_1_501 ec5220_1133_1_592)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec5220_1133_1_117 ec5220_1133_1_500 (Nat.add ec5220_1133_1_484 ec5220_1133_1_482) ec5220_1133_1_144 ec5220_1133_1_78 (Nat.mul (nat_lit 297) ec5220_1133_1_162) (Nat.mul (nat_lit 32) ec5220_1133_1_272) (ec5220_1133_1_544 ec5220_1133_1_69 ec5220_1133_1_162 (nat_lit 297) (ec5220_1133_1_533 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec5220_1133_1_836)) (ec5220_1133_1_537 ec5220_1133_1_35 ec5220_1133_1_272 (nat_lit 32) (ec5220_1133_1_535 ec5220_1133_1_4 ec5220_1133_1_35 ec5220_1133_1_270 ec5220_1133_1_752)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_536 ec5220_1133_1_484 ec5220_1133_1_482 Bool.false Bool.false (ec5220_1133_1_541 ec5220_1133_1_457 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec5220_1133_1_536 ec5220_1133_1_144 ec5220_1133_1_75 ec5220_1133_1_240 ec5220_1133_1_379 (ec5220_1133_1_537 ec5220_1133_1_69 ec5220_1133_1_192 (nat_lit 297) (ec5220_1133_1_535 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec5220_1133_1_836)) (ec5220_1133_1_544 ec5220_1133_1_37 ec5220_1133_1_337 (nat_lit 128) (ec5220_1133_1_533 ec5220_1133_1_56 ec5220_1133_1_37 ec5220_1133_1_402 ec5220_1133_1_531)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec5220_1133_1_95 ec5220_1133_1_566 (Nat.add ec5220_1133_1_433 ec5220_1133_1_479) ec5220_1133_1_144 ec5220_1133_1_75 (Nat.mul (nat_lit 297) ec5220_1133_1_188) (Nat.mul (nat_lit 128) ec5220_1133_1_329) (ec5220_1133_1_613 ec5220_1133_1_69 ec5220_1133_1_188 (nat_lit 297) (ec5220_1133_1_610 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec5220_1133_1_887)) (ec5220_1133_1_611 ec5220_1133_1_37 ec5220_1133_1_329 (nat_lit 128) (ec5220_1133_1_604 ec5220_1133_1_62 ec5220_1133_1_37 ec5220_1133_1_517 ec5220_1133_1_606)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_600 ec5220_1133_1_433 ec5220_1133_1_479 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_600 ec5220_1133_1_408 Bool.false (nat_lit 593) (ec5220_1133_1_612 ec5220_1133_1_69 ec5220_1133_1_411 ec5220_1133_1_215 ec5220_1133_1_287 (ec5220_1133_1_604 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec5220_1133_1_887) (ec5220_1133_1_610 ec5220_1133_1_11 ec5220_1133_1_411 ec5220_1133_1_239 ec5220_1133_1_825) ec5220_1133_1_640)) (ec5220_1133_1_612 ec5220_1133_1_421 ec5220_1133_1_85 ec5220_1133_1_346 ec5220_1133_1_358 (ec5220_1133_1_611 ec5220_1133_1_411 ec5220_1133_1_289 (nat_lit 594) (ec5220_1133_1_604 ec5220_1133_1_11 ec5220_1133_1_411 ec5220_1133_1_239 ec5220_1133_1_825)) (ec5220_1133_1_613 ec5220_1133_1_37 ec5220_1133_1_324 (nat_lit 256) (ec5220_1133_1_610 ec5220_1133_1_62 ec5220_1133_1_37 ec5220_1133_1_517 ec5220_1133_1_606)) ec5220_1133_1_306))))) (ec5220_1133_1_541 ec5220_1133_1_465 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_536 ec5220_1133_1_77 ec5220_1133_1_35 ec5220_1133_1_382 ec5220_1133_1_284 (ec5220_1133_1_537 ec5220_1133_1_37 ec5220_1133_1_325 (nat_lit 4) (ec5220_1133_1_535 ec5220_1133_1_56 ec5220_1133_1_37 ec5220_1133_1_402 ec5220_1133_1_531)) (ec5220_1133_1_533 ec5220_1133_1_4 ec5220_1133_1_35 ec5220_1133_1_270 ec5220_1133_1_752) ec5220_1133_1_154))))) (ec5220_1133_1_597 ec5220_1133_1_569 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_591 ec5220_1133_1_292 ec5220_1133_1_34 ec5220_1133_1_513 ec5220_1133_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec5220_1133_1_591 ec5220_1133_1_70 ec5220_1133_1_35 ec5220_1133_1_388 ec5220_1133_1_385 (ec5220_1133_1_598 ec5220_1133_1_36 ec5220_1133_1_368 (nat_lit 4) (ec5220_1133_1_588 ec5220_1133_1_46 ec5220_1133_1_36 ec5220_1133_1_403 ec5220_1133_1_822)) (ec5220_1133_1_588 ec5220_1133_1_91 ec5220_1133_1_35 ec5220_1133_1_501 ec5220_1133_1_592)) (ec5220_1133_1_590 ec5220_1133_1_13 ec5220_1133_1_34 ec5220_1133_1_253 ec5220_1133_1_874) ec5220_1133_1_298)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_681 ec5220_1133_1_439 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_681 ec5220_1133_1_34 ec5220_1133_1_520 ec5220_1133_1_246 ec5220_1133_1_308 (ec5220_1133_1_682 ec5220_1133_1_2 ec5220_1133_1_34 ec5220_1133_1_255 ec5220_1133_1_854) (ec5220_1133_1_677 ec5220_1133_1_51 ec5220_1133_1_520 ec5220_1133_1_406 ec5220_1133_1_680) ec5220_1133_1_665))

private theorem ec5220_1133_1_983 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_445 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_470) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_470 (ec5220_1133_1_445 q p) (ec5220_1133_1_932 q p) (ec5220_1133_1_981 q p)

private theorem ec5220_1133_1_984 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_445 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_470) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_470 (ec5220_1133_1_445 q p) (ec5220_1133_1_932 q p) (ec5220_1133_1_981 q p)

private theorem ec5220_1133_1_985 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_470 (ec5220_1133_1_932 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_470 (ec5220_1133_1_445 q p) (ec5220_1133_1_932 q p) (ec5220_1133_1_981 q p)

private theorem ec5220_1133_1_986 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_742 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec5220_1133_1_93 (ec5220_1133_1_858 q p) (Nat.add ec5220_1133_1_348 ec5220_1133_1_576) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_742 q p) (nat_lit 0) (ec5220_1133_1_130 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec5220_1133_1_865 q p)) (ec5220_1133_1_863 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_964 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_872 q p ec5220_1133_1_348 ec5220_1133_1_576 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_865 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_732 q p) (nat_lit 0) ec5220_1133_1_285 (ec5220_1133_1_871 q p) (ec5220_1133_1_864 q p ec5220_1133_1_24 (ec5220_1133_1_732 q p) (ec5220_1133_1_749 q p) (ec5220_1133_1_931 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec5220_1133_1_728 q p)).1) (ec5220_1133_1_872 q p ec5220_1133_1_365 ec5220_1133_1_512 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_865 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_135 (nat_lit 0) ec5220_1133_1_319 (ec5220_1133_1_871 q p) (ec5220_1133_1_864 q p ec5220_1133_1_52 ec5220_1133_1_135 (ec5220_1133_1_848 q p) (ec5220_1133_1_870 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec5220_1133_1_68 ec5220_1133_1_431 (Nat.add ec5220_1133_1_303 ec5220_1133_1_395) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_135 (nat_lit 0) (ec5220_1133_1_71 ec5220_1133_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec5220_1133_1_495) (ec5220_1133_1_494 ec5220_1133_1_8 ec5220_1133_1_135 ec5220_1133_1_236 ec5220_1133_1_496) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1133_1_495 ec5220_1133_1_303 ec5220_1133_1_395 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1133_1_495 ec5220_1133_1_197 Bool.true (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec5220_1133_1_495 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec5220_1133_1_495) (ec5220_1133_1_499 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec5220_1133_1_715) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1133_1_495 ec5220_1133_1_131 ec5220_1133_1_135 ec5220_1133_1_167 ec5220_1133_1_206 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1133_1_495 ec5220_1133_1_69 ec5220_1133_1_118 (nat_lit 3) (ec5220_1133_1_494 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) ec5220_1133_1_715)) (ec5220_1133_1_499 ec5220_1133_1_8 ec5220_1133_1_135 ec5220_1133_1_236 ec5220_1133_1_496) ec5220_1133_1_429)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_865 q p) (ec5220_1133_1_741 q p) (ec5220_1133_1_742 q p) ec5220_1133_1_441 ec5220_1133_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec5220_1133_1_865 q p) (ec5220_1133_1_732 q p) ec5220_1133_1_135 ec5220_1133_1_254 ec5220_1133_1_310 (ec5220_1133_1_863 q p ec5220_1133_1_24 (ec5220_1133_1_732 q p) (ec5220_1133_1_749 q p) (ec5220_1133_1_931 q p)) (ec5220_1133_1_863 q p ec5220_1133_1_52 ec5220_1133_1_135 (ec5220_1133_1_848 q p) (ec5220_1133_1_870 q p))) (ec5220_1133_1_864 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec5220_1133_1_964 q p)) (ec5220_1133_1_736 q p))))

private theorem ec5220_1133_1_987 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec5220_1133_1_742 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec5220_1133_1_732 q p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec5220_1133_1_742 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec5220_1133_1_732 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec5220_1133_1_742 q p) (ec5220_1133_1_732 q p) (ec5220_1133_1_986 q p)

private theorem ec5220_1133_1_988 :
    @LE.le Real Real.instLE ec5220_1133_1_126 ec5220_1133_1_534 :=
  ec5220_1133_1_194 ec5220_1133_1_653 (Nat.add ec5220_1133_1_444 ec5220_1133_1_474) ec5220_1133_1_126 ec5220_1133_1_534 ec5220_1133_1_251 (Nat.mul (nat_lit 32) ec5220_1133_1_330) (ec5220_1133_1_693 ec5220_1133_1_69 ec5220_1133_1_220 (nat_lit 425) (ec5220_1133_1_677 (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec5220_1133_1_894)) (ec5220_1133_1_689 ec5220_1133_1_520 ec5220_1133_1_330 (nat_lit 32) (ec5220_1133_1_682 ec5220_1133_1_51 ec5220_1133_1_520 ec5220_1133_1_406 ec5220_1133_1_680)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec5220_1133_1_982

private theorem ec5220_1133_1_989 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_473 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_442) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_442 (ec5220_1133_1_473 q p) (ec5220_1133_1_927 q p) (ec5220_1133_1_985 q p)

private theorem ec5220_1133_1_990 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_442 (ec5220_1133_1_927 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_442 (ec5220_1133_1_473 q p) (ec5220_1133_1_927 q p) (ec5220_1133_1_985 q p)

private theorem ec5220_1133_1_991 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_473 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_442) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_442 (ec5220_1133_1_473 q p) (ec5220_1133_1_927 q p) (ec5220_1133_1_985 q p)

private theorem ec5220_1133_1_992 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add ec5220_1133_1_230 ec5220_1133_1_375) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_699 q p ec5220_1133_1_126 ec5220_1133_1_534 ec5220_1133_1_230 ec5220_1133_1_375 (ec5220_1133_1_695 q p ec5220_1133_1_69 ec5220_1133_1_164 (nat_lit 425) (ec5220_1133_1_683 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec5220_1133_1_896 q p))) (ec5220_1133_1_698 q p ec5220_1133_1_520 ec5220_1133_1_308 (nat_lit 32) (ec5220_1133_1_687 q p ec5220_1133_1_51 ec5220_1133_1_520 (ec5220_1133_1_412 q p) (ec5220_1133_1_690 q p))) ec5220_1133_1_988

private theorem ec5220_1133_1_993 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) ec5220_1133_1_475 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add ec5220_1133_1_467 ec5220_1133_1_475) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_685 q p) ec5220_1133_1_467 ec5220_1133_1_475 Bool.false Bool.false (ec5220_1133_1_992 q p)

private theorem ec5220_1133_1_994 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_449 q p) ec5220_1133_1_655 → @Eq Real (ec5220_1133_1_473 q p) (ec5220_1133_1_449 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_651 ec5220_1133_1_655) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_473 q p) (ec5220_1133_1_449 q p) ec5220_1133_1_651 ec5220_1133_1_655 (ec5220_1133_1_991 q p)

private theorem ec5220_1133_1_995 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_567 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_425) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_425 (ec5220_1133_1_567 q p) (ec5220_1133_1_922 q p) (ec5220_1133_1_990 q p)

private theorem ec5220_1133_1_996 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_425 (ec5220_1133_1_922 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_425 (ec5220_1133_1_567 q p) (ec5220_1133_1_922 q p) (ec5220_1133_1_990 q p)

private theorem ec5220_1133_1_997 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_425) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_425 (ec5220_1133_1_567 q p) (ec5220_1133_1_922 q p) (ec5220_1133_1_990 q p)

private theorem ec5220_1133_1_998 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_685 q p) (Nat.add ec5220_1133_1_467 ec5220_1133_1_475) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_993 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_685 q p) ec5220_1133_1_443 Bool.false (nat_lit 31) (ec5220_1133_1_699 q p ec5220_1133_1_520 (ec5220_1133_1_41 q p) ec5220_1133_1_330 ec5220_1133_1_279 (ec5220_1133_1_683 q p ec5220_1133_1_51 ec5220_1133_1_520 (ec5220_1133_1_412 q p) (ec5220_1133_1_690 q p)) (ec5220_1133_1_687 q p ec5220_1133_1_2 (ec5220_1133_1_41 q p) ec5220_1133_1_255 (ec5220_1133_1_856 q p)) (ec5220_1133_1_971 q p)))

private theorem ec5220_1133_1_999 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_473 q p) ec5220_1133_1_652 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) (Nat.add ec5220_1133_1_648 ec5220_1133_1_652) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p) ec5220_1133_1_648 ec5220_1133_1_652 (ec5220_1133_1_997 q p)

private theorem ec5220_1133_1_1000 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) ec5220_1133_1_798 → @Eq Real (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_649 ec5220_1133_1_798) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) ec5220_1133_1_649 ec5220_1133_1_798 (ec5220_1133_1_995 q p)

private theorem ec5220_1133_1_1001 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_407 (ec5220_1133_1_709 q p) (ec5220_1133_1_920 q p) (ec5220_1133_1_996 q p)

private theorem ec5220_1133_1_1002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_407 (ec5220_1133_1_920 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_407 (ec5220_1133_1_709 q p) (ec5220_1133_1_920 q p) (ec5220_1133_1_996 q p)

private theorem ec5220_1133_1_1003 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_709 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_407 (ec5220_1133_1_709 q p) (ec5220_1133_1_920 q p) (ec5220_1133_1_996 q p)

private theorem ec5220_1133_1_1004 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_126 (ec5220_1133_1_92 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_194 (ec5220_1133_1_657 q p) (Nat.add ec5220_1133_1_467 ec5220_1133_1_475) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_251 (Nat.mul (nat_lit 32) ec5220_1133_1_246) (ec5220_1133_1_698 q p ec5220_1133_1_69 ec5220_1133_1_220 (nat_lit 425) (ec5220_1133_1_687 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec5220_1133_1_896 q p))) (ec5220_1133_1_695 q p (ec5220_1133_1_41 q p) ec5220_1133_1_246 (nat_lit 32) (ec5220_1133_1_683 q p ec5220_1133_1_2 (ec5220_1133_1_41 q p) ec5220_1133_1_255 (ec5220_1133_1_856 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_998 q p)

private theorem ec5220_1133_1_1005 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) (Nat.add ec5220_1133_1_658 ec5220_1133_1_662) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_417 q p) ec5220_1133_1_36 ec5220_1133_1_658 ec5220_1133_1_662 (ec5220_1133_1_952 q p ec5220_1133_1_478 (ec5220_1133_1_417 q p) (ec5220_1133_1_937 q p) (ec5220_1133_1_980 q p)) (ec5220_1133_1_979 q p)

private theorem ec5220_1133_1_1006 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.add ec5220_1133_1_245 ec5220_1133_1_371) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_617 q p) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_245 ec5220_1133_1_371 (ec5220_1133_1_643 q p ec5220_1133_1_69 ec5220_1133_1_176 (nat_lit 425) (ec5220_1133_1_616 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 457128)) (ec5220_1133_1_889 q p))) (ec5220_1133_1_647 q p (ec5220_1133_1_41 q p) ec5220_1133_1_341 (nat_lit 32) (ec5220_1133_1_628 q p ec5220_1133_1_49 (ec5220_1133_1_41 q p) (ec5220_1133_1_521 q p) (ec5220_1133_1_620 q p))) (ec5220_1133_1_1004 q p)

private theorem ec5220_1133_1_1007 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.add ec5220_1133_1_238 ec5220_1133_1_374) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_625 q p) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_238 ec5220_1133_1_374 (ec5220_1133_1_638 q p ec5220_1133_1_69 ec5220_1133_1_198 (nat_lit 425) (ec5220_1133_1_614 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237768)) (ec5220_1133_1_888 q p))) (ec5220_1133_1_642 q p (ec5220_1133_1_41 q p) ec5220_1133_1_314 (nat_lit 32) (ec5220_1133_1_632 q p ec5220_1133_1_47 (ec5220_1133_1_41 q p) (ec5220_1133_1_525 q p) (ec5220_1133_1_619 q p))) (ec5220_1133_1_1004 q p)

private theorem ec5220_1133_1_1008 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.add ec5220_1133_1_271 ec5220_1133_1_378) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_624 q p) ec5220_1133_1_126 (ec5220_1133_1_92 q p) ec5220_1133_1_271 ec5220_1133_1_378 (ec5220_1133_1_639 q p ec5220_1133_1_69 ec5220_1133_1_189 (nat_lit 425) (ec5220_1133_1_633 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 696596)) (ec5220_1133_1_890 q p))) (ec5220_1133_1_644 q p (ec5220_1133_1_41 q p) ec5220_1133_1_312 (nat_lit 32) (ec5220_1133_1_627 q p ec5220_1133_1_67 (ec5220_1133_1_41 q p) (ec5220_1133_1_523 q p) (ec5220_1133_1_615 q p))) (ec5220_1133_1_1004 q p)

private theorem ec5220_1133_1_1009 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) ec5220_1133_1_778 → @Eq Real (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_631 ec5220_1133_1_778) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) ec5220_1133_1_631 ec5220_1133_1_778 (ec5220_1133_1_1003 q p)

private theorem ec5220_1133_1_1010 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.mul (Nat.succ (nat_lit 249)) ec5220_1133_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_645 q p ec5220_1133_1_464 Bool.false (nat_lit 249) (ec5220_1133_1_1006 q p)

private theorem ec5220_1133_1_1011 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.mul (Nat.succ (nat_lit 129)) ec5220_1133_1_463) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_641 q p ec5220_1133_1_463 Bool.false (nat_lit 129) (ec5220_1133_1_1007 q p)

private theorem ec5220_1133_1_1012 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.mul (Nat.succ (nat_lit 380)) ec5220_1133_1_455) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_646 q p ec5220_1133_1_455 Bool.false (nat_lit 380) (ec5220_1133_1_1008 q p)

private theorem ec5220_1133_1_1013 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_396) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_396 ec5220_1133_1_37 (ec5220_1133_1_919 q p) (ec5220_1133_1_1002 q p)

private theorem ec5220_1133_1_1014 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_396) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_396 ec5220_1133_1_37 (ec5220_1133_1_919 q p) (ec5220_1133_1_1002 q p)

private theorem ec5220_1133_1_1015 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_396 (ec5220_1133_1_919 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_396 ec5220_1133_1_37 (ec5220_1133_1_919 q p) (ec5220_1133_1_1002 q p)

private theorem ec5220_1133_1_1016 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) ec5220_1133_1_489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.add ec5220_1133_1_481 ec5220_1133_1_489) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_624 q p) ec5220_1133_1_481 ec5220_1133_1_489 Bool.false Bool.false (ec5220_1133_1_1012 q p)

private theorem ec5220_1133_1_1017 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) ec5220_1133_1_483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.add ec5220_1133_1_491 ec5220_1133_1_483) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_625 q p) ec5220_1133_1_491 ec5220_1133_1_483 Bool.false Bool.false (ec5220_1133_1_1011 q p)

private theorem ec5220_1133_1_1018 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) ec5220_1133_1_488 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.add ec5220_1133_1_486 ec5220_1133_1_488) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_617 q p) ec5220_1133_1_486 ec5220_1133_1_488 Bool.false Bool.false (ec5220_1133_1_1010 q p)

private theorem ec5220_1133_1_1019 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_617 q p) (Nat.add ec5220_1133_1_486 ec5220_1133_1_488) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1018 q p (ec5220_1133_1_645 q p ec5220_1133_1_452 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_617 q p) (ec5220_1133_1_114 q p) (ec5220_1133_1_415 q p) ec5220_1133_1_360 ec5220_1133_1_242 (ec5220_1133_1_643 q p (ec5220_1133_1_41 q p) ec5220_1133_1_323 (nat_lit 250) (ec5220_1133_1_616 q p ec5220_1133_1_49 (ec5220_1133_1_41 q p) (ec5220_1133_1_521 q p) (ec5220_1133_1_620 q p))) (ec5220_1133_1_628 q p ec5220_1133_1_25 (ec5220_1133_1_415 q p) ec5220_1133_1_286 (ec5220_1133_1_835 q p)) (ec5220_1133_1_355 q p)))

private theorem ec5220_1133_1_1020 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_624 q p) (Nat.add ec5220_1133_1_481 ec5220_1133_1_489) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1016 q p (ec5220_1133_1_646 q p ec5220_1133_1_466 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_624 q p) (ec5220_1133_1_103 q p) (ec5220_1133_1_416 q p) ec5220_1133_1_376 ec5220_1133_1_278 (ec5220_1133_1_639 q p (ec5220_1133_1_41 q p) ec5220_1133_1_343 (nat_lit 381) (ec5220_1133_1_633 q p ec5220_1133_1_67 (ec5220_1133_1_41 q p) (ec5220_1133_1_523 q p) (ec5220_1133_1_615 q p))) (ec5220_1133_1_627 q p ec5220_1133_1_17 (ec5220_1133_1_416 q p) ec5220_1133_1_250 (ec5220_1133_1_833 q p)) (ec5220_1133_1_357 q p)))

private theorem ec5220_1133_1_1021 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_625 q p) (Nat.add ec5220_1133_1_491 ec5220_1133_1_483) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1017 q p (ec5220_1133_1_641 q p ec5220_1133_1_453 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_625 q p) (ec5220_1133_1_109 q p) (ec5220_1133_1_417 q p) ec5220_1133_1_370 ec5220_1133_1_248 (ec5220_1133_1_638 q p (ec5220_1133_1_41 q p) ec5220_1133_1_334 (nat_lit 130) (ec5220_1133_1_614 q p ec5220_1133_1_47 (ec5220_1133_1_41 q p) (ec5220_1133_1_525 q p) (ec5220_1133_1_619 q p))) (ec5220_1133_1_632 q p ec5220_1133_1_6 (ec5220_1133_1_417 q p) ec5220_1133_1_276 (ec5220_1133_1_834 q p)) (ec5220_1133_1_356 q p)))

private theorem ec5220_1133_1_1022 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_445 q p) (ec5220_1133_1_426 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_666 ec5220_1133_1_654) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p (ec5220_1133_1_426 q p) (ec5220_1133_1_445 q p) ec5220_1133_1_666 ec5220_1133_1_654 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec5220_1133_1_951 q p) (ec5220_1133_1_415 q p) ec5220_1133_1_666 (ec5220_1133_1_952 q p ec5220_1133_1_506 (ec5220_1133_1_415 q p) (ec5220_1133_1_941 q p) (ec5220_1133_1_977 q p))) (ec5220_1133_1_983 q p)

private theorem ec5220_1133_1_1023 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_666 ec5220_1133_1_654) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1022 q p (ec5220_1133_1_419 q p)

private theorem ec5220_1133_1_1024 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec5220_1133_1_37)) (Nat.mul (nat_lit 4) ec5220_1133_1_609) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_958 q p ec5220_1133_1_37 ec5220_1133_1_609 (nat_lit 4) (ec5220_1133_1_1014 q p)

private theorem ec5220_1133_1_1025 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec5220_1133_1_37) (Nat.mul (nat_lit 256) ec5220_1133_1_607) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_960 q p ec5220_1133_1_37 ec5220_1133_1_607 (nat_lit 256) (ec5220_1133_1_1013 q p)

private theorem ec5220_1133_1_1026 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_391 (ec5220_1133_1_915 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_391 (ec5220_1133_1_41 q p) (ec5220_1133_1_915 q p) (ec5220_1133_1_1015 q p)

private theorem ec5220_1133_1_1027 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_41 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_391 (ec5220_1133_1_41 q p) (ec5220_1133_1_915 q p) (ec5220_1133_1_1015 q p)

private theorem ec5220_1133_1_1028 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_41 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_391) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_391 (ec5220_1133_1_41 q p) (ec5220_1133_1_915 q p) (ec5220_1133_1_1015 q p)

private theorem ec5220_1133_1_1029 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_160 (ec5220_1133_1_434 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 237768) ec5220_1133_1_87 (ec5220_1133_1_574 q p) (Nat.add ec5220_1133_1_491 ec5220_1133_1_483) ec5220_1133_1_160 (ec5220_1133_1_434 q p) (Nat.mul (nat_lit 27625) ec5220_1133_1_180) (Nat.mul (nat_lit 16) ec5220_1133_1_244) (ec5220_1133_1_642 q p ec5220_1133_1_69 ec5220_1133_1_180 (nat_lit 27625) (ec5220_1133_1_632 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237768)) (ec5220_1133_1_888 q p))) (ec5220_1133_1_638 q p (ec5220_1133_1_417 q p) ec5220_1133_1_244 (nat_lit 16) (ec5220_1133_1_614 q p ec5220_1133_1_6 (ec5220_1133_1_417 q p) ec5220_1133_1_276 (ec5220_1133_1_834 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1021 q p)

private theorem ec5220_1133_1_1030 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_158 (ec5220_1133_1_432 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 696596) ec5220_1133_1_89 (ec5220_1133_1_571 q p) (Nat.add ec5220_1133_1_481 ec5220_1133_1_489) ec5220_1133_1_158 (ec5220_1133_1_432 q p) (Nat.mul (nat_lit 161925) ec5220_1133_1_214) (Nat.mul (nat_lit 32) ec5220_1133_1_241) (ec5220_1133_1_644 q p ec5220_1133_1_69 ec5220_1133_1_214 (nat_lit 161925) (ec5220_1133_1_627 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 696596)) (ec5220_1133_1_890 q p))) (ec5220_1133_1_639 q p (ec5220_1133_1_416 q p) ec5220_1133_1_241 (nat_lit 32) (ec5220_1133_1_633 q p ec5220_1133_1_17 (ec5220_1133_1_416 q p) ec5220_1133_1_250 (ec5220_1133_1_833 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1020 q p)

private theorem ec5220_1133_1_1031 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_147 (ec5220_1133_1_430 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 457128) ec5220_1133_1_119 (ec5220_1133_1_575 q p) (Nat.add ec5220_1133_1_486 ec5220_1133_1_488) ec5220_1133_1_147 (ec5220_1133_1_430 q p) (Nat.mul (nat_lit 53125) ec5220_1133_1_169) (Nat.mul (nat_lit 16) ec5220_1133_1_249) (ec5220_1133_1_647 q p ec5220_1133_1_69 ec5220_1133_1_169 (nat_lit 53125) (ec5220_1133_1_628 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 457128)) (ec5220_1133_1_889 q p))) (ec5220_1133_1_643 q p (ec5220_1133_1_415 q p) ec5220_1133_1_249 (nat_lit 16) (ec5220_1133_1_616 q p ec5220_1133_1_25 (ec5220_1133_1_415 q p) ec5220_1133_1_286 (ec5220_1133_1_835 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1019 q p)

private theorem ec5220_1133_1_1032 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_797) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_797 Bool.false (nat_lit 63) (ec5220_1133_1_1023 q p)

private theorem ec5220_1133_1_1033 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_35 ec5220_1133_1_578 → @Eq Real ec5220_1133_1_35 ec5220_1133_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_634 ec5220_1133_1_578) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_77 ec5220_1133_1_35 ec5220_1133_1_634 ec5220_1133_1_578 (ec5220_1133_1_1024 q p)

private theorem ec5220_1133_1_1034 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (ec5220_1133_1_41 q p)) (Nat.mul (nat_lit 250) ec5220_1133_1_587) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_963 q p (nat_lit 250) (ec5220_1133_1_1028 q p)

private theorem ec5220_1133_1_1035 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) (ec5220_1133_1_41 q p)) (Nat.mul (nat_lit 130) ec5220_1133_1_587) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_963 q p (nat_lit 130) (ec5220_1133_1_1028 q p)

private theorem ec5220_1133_1_1036 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381) (ec5220_1133_1_41 q p))) (Nat.mul (nat_lit 381) ec5220_1133_1_586) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_958 q p (ec5220_1133_1_41 q p) ec5220_1133_1_586 (nat_lit 381) (ec5220_1133_1_1027 q p)

private theorem ec5220_1133_1_1037 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.add ec5220_1133_1_265 ec5220_1133_1_361) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_679 q p) ec5220_1133_1_158 (ec5220_1133_1_432 q p) ec5220_1133_1_265 ec5220_1133_1_361 (ec5220_1133_1_686 q p ec5220_1133_1_69 ec5220_1133_1_208 (nat_lit 161925) (ec5220_1133_1_676 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42456055936)) (ec5220_1133_1_898 q p))) (ec5220_1133_1_688 q p (ec5220_1133_1_416 q p) ec5220_1133_1_316 (nat_lit 32) (ec5220_1133_1_674 q p ec5220_1133_1_45 (ec5220_1133_1_416 q p) (ec5220_1133_1_515 q p) (ec5220_1133_1_673 q p))) (ec5220_1133_1_1030 q p)

private theorem ec5220_1133_1_1038 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) (Nat.add ec5220_1133_1_233 ec5220_1133_1_367) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_701 q p) ec5220_1133_1_147 (ec5220_1133_1_430 q p) ec5220_1133_1_233 ec5220_1133_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_701 q p) ec5220_1133_1_69 ec5220_1133_1_216 (nat_lit 53125) (ec5220_1133_1_705 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_902 q p))) (ec5220_1133_1_708 q p (ec5220_1133_1_415 q p) ec5220_1133_1_318 (nat_lit 16) (ec5220_1133_1_702 q p ec5220_1133_1_54 (ec5220_1133_1_415 q p) (ec5220_1133_1_542 q p) (ec5220_1133_1_704 q p))) (ec5220_1133_1_1031 q p)

private theorem ec5220_1133_1_1039 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.mul (Nat.succ (nat_lit 65535)) ec5220_1133_1_459) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_692 q p ec5220_1133_1_459 Bool.false (nat_lit 65535) (ec5220_1133_1_1037 q p)

private theorem ec5220_1133_1_1040 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) ec5220_1133_1_472 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) (Nat.add ec5220_1133_1_461 ec5220_1133_1_472) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_701 q p) ec5220_1133_1_461 ec5220_1133_1_472 Bool.false Bool.false (ec5220_1133_1_1038 q p)

private theorem ec5220_1133_1_1041 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) ec5220_1133_1_546 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.add ec5220_1133_1_487 ec5220_1133_1_546) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_679 q p) ec5220_1133_1_487 ec5220_1133_1_546 Bool.false Bool.true (ec5220_1133_1_1039 q p)

private theorem ec5220_1133_1_1042 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_416 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_363 (ec5220_1133_1_416 q p) (ec5220_1133_1_910 q p) (ec5220_1133_1_1026 q p)

private theorem ec5220_1133_1_1043 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_363 (ec5220_1133_1_910 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_363 (ec5220_1133_1_416 q p) (ec5220_1133_1_910 q p) (ec5220_1133_1_1026 q p)

private theorem ec5220_1133_1_1044 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_416 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_363 (ec5220_1133_1_416 q p) (ec5220_1133_1_910 q p) (ec5220_1133_1_1026 q p)

private theorem ec5220_1133_1_1045 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_885 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_805 ec5220_1133_1_885) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_805 ec5220_1133_1_885 Bool.false Bool.false (ec5220_1133_1_1032 q p)

private theorem ec5220_1133_1_1046 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_701 q p) (Nat.add ec5220_1133_1_461 ec5220_1133_1_472) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1040 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_701 q p) ec5220_1133_1_437 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_701 q p) (ec5220_1133_1_445 q p) (ec5220_1133_1_426 q p) ec5220_1133_1_231 ec5220_1133_1_328 (ec5220_1133_1_705 q p ec5220_1133_1_30 (ec5220_1133_1_445 q p) ec5220_1133_1_295 (ec5220_1133_1_868 q p)) (ec5220_1133_1_705 q p ec5220_1133_1_54 (ec5220_1133_1_415 q p) (ec5220_1133_1_542 q p) (ec5220_1133_1_704 q p)) (ec5220_1133_1_419 q p)))

private theorem ec5220_1133_1_1047 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_416 q p) ec5220_1133_1_584 → @Eq Real (ec5220_1133_1_416 q p) (ec5220_1133_1_103 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_603 ec5220_1133_1_584) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p (ec5220_1133_1_103 q p) (ec5220_1133_1_416 q p) ec5220_1133_1_603 ec5220_1133_1_584 (ec5220_1133_1_1036 q p)

private theorem ec5220_1133_1_1048 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_342 ec5220_1133_1_384) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_817 q p ec5220_1133_1_160 (ec5220_1133_1_434 q p) ec5220_1133_1_342 ec5220_1133_1_384 (ec5220_1133_1_832 q p (nat_lit 27625) (ec5220_1133_1_946 q p)) (ec5220_1133_1_819 q p (ec5220_1133_1_417 q p) ec5220_1133_1_380 (nat_lit 16) (ec5220_1133_1_816 q p ec5220_1133_1_57 (ec5220_1133_1_417 q p) (ec5220_1133_1_552 q p) (ec5220_1133_1_916 q p))) (ec5220_1133_1_1029 q p)

private theorem ec5220_1133_1_1049 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec5220_1133_1_498) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_821 q p ec5220_1133_1_498 Bool.false (nat_lit 15) (ec5220_1133_1_1048 q p)

private theorem ec5220_1133_1_1050 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_745 q p) ec5220_1133_1_538 → @LT.lt Real Real.instLT (ec5220_1133_1_416 q p) (ec5220_1133_1_745 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_583 ec5220_1133_1_538) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_956 q p (ec5220_1133_1_416 q p) (ec5220_1133_1_745 q p) ec5220_1133_1_583 ec5220_1133_1_538 (ec5220_1133_1_1044 q p)

private theorem ec5220_1133_1_1051 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) ec5220_1133_1_572 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_509 ec5220_1133_1_572) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_818 q p ec5220_1133_1_509 ec5220_1133_1_572 Bool.false Bool.false (ec5220_1133_1_1049 q p)

private theorem ec5220_1133_1_1052 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_315 (ec5220_1133_1_905 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_315 ec5220_1133_1_35 (ec5220_1133_1_905 q p) (ec5220_1133_1_1043 q p)

private theorem ec5220_1133_1_1053 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_315) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_315 ec5220_1133_1_35 (ec5220_1133_1_905 q p) (ec5220_1133_1_1043 q p)

private theorem ec5220_1133_1_1054 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_315) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_315 ec5220_1133_1_35 (ec5220_1133_1_905 q p) (ec5220_1133_1_1043 q p)

private theorem ec5220_1133_1_1055 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_458 q p) ec5220_1133_1_205 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_166 (ec5220_1133_1_664 q p) (Nat.add ec5220_1133_1_461 ec5220_1133_1_472) (ec5220_1133_1_458 q p) ec5220_1133_1_205 (Nat.mul (nat_lit 16) ec5220_1133_1_291) ec5220_1133_1_252 (ec5220_1133_1_708 q p (ec5220_1133_1_445 q p) ec5220_1133_1_291 (nat_lit 16) (ec5220_1133_1_702 q p ec5220_1133_1_30 (ec5220_1133_1_445 q p) ec5220_1133_1_295 (ec5220_1133_1_868 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec5220_1133_1_701 q p) ec5220_1133_1_147 ec5220_1133_1_252 (ec5220_1133_1_708 q p ec5220_1133_1_69 ec5220_1133_1_207 (nat_lit 53125) (ec5220_1133_1_702 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_902 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1046 q p)

private theorem ec5220_1133_1_1056 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_520 (ec5220_1133_1_41 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_671 ec5220_1133_1_587) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_959 q p ec5220_1133_1_520 (ec5220_1133_1_41 q p) ec5220_1133_1_671 ec5220_1133_1_587 (ec5220_1133_1_950 q p ec5220_1133_1_514 ec5220_1133_1_520 (ec5220_1133_1_942 q p) (ec5220_1133_1_948 q p)) (ec5220_1133_1_1028 q p)

private theorem ec5220_1133_1_1057 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_290 (ec5220_1133_1_903 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_290 ec5220_1133_1_34 (ec5220_1133_1_903 q p) (ec5220_1133_1_1052 q p)

private theorem ec5220_1133_1_1058 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_290 ec5220_1133_1_34 (ec5220_1133_1_903 q p) (ec5220_1133_1_1052 q p)

private theorem ec5220_1133_1_1059 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_290) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_290 ec5220_1133_1_34 (ec5220_1133_1_903 q p) (ec5220_1133_1_1052 q p)

private theorem ec5220_1133_1_1060 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) (Nat.add ec5220_1133_1_364 ec5220_1133_1_233) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_719 q p) (ec5220_1133_1_458 q p) ec5220_1133_1_205 ec5220_1133_1_364 ec5220_1133_1_233 (ec5220_1133_1_724 q p (ec5220_1133_1_445 q p) ec5220_1133_1_328 (nat_lit 16) (ec5220_1133_1_721 q p ec5220_1133_1_54 (ec5220_1133_1_445 q p) (ec5220_1133_1_550 q p) (ec5220_1133_1_720 q p))) (ec5220_1133_1_724 q p ec5220_1133_1_69 ec5220_1133_1_216 (nat_lit 53125) (ec5220_1133_1_721 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_906 q p))) (ec5220_1133_1_1055 q p)

private theorem ec5220_1133_1_1061 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_679 q p) (Nat.add ec5220_1133_1_487 ec5220_1133_1_546) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1041 q p (ec5220_1133_1_692 q p ec5220_1133_1_529 Bool.true (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_679 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec5220_1133_1_416 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_404 q p) ec5220_1133_1_145) ec5220_1133_1_372 ec5220_1133_1_427 (ec5220_1133_1_686 q p (ec5220_1133_1_416 q p) ec5220_1133_1_322 (nat_lit 65536) (ec5220_1133_1_676 q p ec5220_1133_1_45 (ec5220_1133_1_416 q p) (ec5220_1133_1_515 q p) (ec5220_1133_1_673 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_679 q p) (ec5220_1133_1_404 q p) ec5220_1133_1_145 ec5220_1133_1_234 ec5220_1133_1_283 (ec5220_1133_1_674 q p ec5220_1133_1_16 (ec5220_1133_1_404 q p) ec5220_1133_1_274 (ec5220_1133_1_855 q p)) (ec5220_1133_1_731 q p (nat_lit 1048576) (ec5220_1133_1_913 q p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec5220_1133_1_404 q p)).2.1 ((ec5220_1133_1_345 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_14 q p) (ec5220_1133_1_972 q p))))))

private theorem ec5220_1133_1_1062 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) ec5220_1133_1_471 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) (Nat.add ec5220_1133_1_469 ec5220_1133_1_471) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_719 q p) ec5220_1133_1_469 ec5220_1133_1_471 Bool.false Bool.false (ec5220_1133_1_1060 q p)

private theorem ec5220_1133_1_1063 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_473 q p) (ec5220_1133_1_449 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_651 ec5220_1133_1_655) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_994 q p (ec5220_1133_1_984 q p)

private theorem ec5220_1133_1_1064 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_520 ec5220_1133_1_669 → @Eq Real ec5220_1133_1_520 ec5220_1133_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_570 ec5220_1133_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_34 ec5220_1133_1_520 ec5220_1133_1_570 ec5220_1133_1_669 (ec5220_1133_1_1058 q p)

private theorem ec5220_1133_1_1065 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_651 ec5220_1133_1_655) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1063 q p (ec5220_1133_1_447 q p)

private theorem ec5220_1133_1_1066 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_730 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_177) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_177 (ec5220_1133_1_730 q p) (ec5220_1133_1_886 q p) (ec5220_1133_1_1057 q p)

private theorem ec5220_1133_1_1067 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_730 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_177) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_177 (ec5220_1133_1_730 q p) (ec5220_1133_1_886 q p) (ec5220_1133_1_1057 q p)

private theorem ec5220_1133_1_1068 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_177 (ec5220_1133_1_886 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_177 (ec5220_1133_1_730 q p) (ec5220_1133_1_886 q p) (ec5220_1133_1_1057 q p)

private theorem ec5220_1133_1_1069 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_137 (ec5220_1133_1_404 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 42456055936) ec5220_1133_1_101 (ec5220_1133_1_656 q p) (Nat.add ec5220_1133_1_487 ec5220_1133_1_546) ec5220_1133_1_137 (ec5220_1133_1_404 q p) (Nat.mul (nat_lit 330573824) ec5220_1133_1_185) (ec5220_1133_1_157 ec5220_1133_1_16) (ec5220_1133_1_731 q p (nat_lit 330573824) (ec5220_1133_1_913 q p)) (ec5220_1133_1_676 q p ec5220_1133_1_16 (ec5220_1133_1_404 q p) ec5220_1133_1_274 (ec5220_1133_1_855 q p)) (nat_lit 31) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1061 q p)

private theorem ec5220_1133_1_1070 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_404 q p) (ec5220_1133_1_742 q p) → @LT.lt Real Real.instLT ec5220_1133_1_137 (ec5220_1133_1_742 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec5220_1133_1_137 (ec5220_1133_1_404 q p) (ec5220_1133_1_742 q p) (ec5220_1133_1_1069 q p)

private theorem ec5220_1133_1_1071 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_719 q p) (Nat.add ec5220_1133_1_469 ec5220_1133_1_471) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1062 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_719 q p) ec5220_1133_1_438 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_719 q p) (ec5220_1133_1_449 q p) (ec5220_1133_1_473 q p) ec5220_1133_1_318 ec5220_1133_1_291 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec5220_1133_1_719 q p) (ec5220_1133_1_445 q p) ec5220_1133_1_318 (ec5220_1133_1_722 q p ec5220_1133_1_54 (ec5220_1133_1_445 q p) (ec5220_1133_1_550 q p) (ec5220_1133_1_720 q p))) (ec5220_1133_1_722 q p ec5220_1133_1_30 (ec5220_1133_1_473 q p) ec5220_1133_1_295 (ec5220_1133_1_884 q p)) (ec5220_1133_1_447 q p)))

private theorem ec5220_1133_1_1072 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_671 ec5220_1133_1_587) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1056 q p (ec5220_1133_1_971 q p)

private theorem ec5220_1133_1_1073 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_781) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_781 Bool.false (nat_lit 63) (ec5220_1133_1_1065 q p)

private theorem ec5220_1133_1_1074 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_422 ec5220_1133_1_553 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_560 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_730 q p) ec5220_1133_1_422 ec5220_1133_1_560 ec5220_1133_1_553 (ec5220_1133_1_1066 q p)

private theorem ec5220_1133_1_1075 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_108 (ec5220_1133_1_735 q p) (ec5220_1133_1_812 q p) (ec5220_1133_1_1068 q p)

private theorem ec5220_1133_1_1076 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_108 (ec5220_1133_1_812 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_108 (ec5220_1133_1_735 q p) (ec5220_1133_1_812 q p) (ec5220_1133_1_1068 q p)

private theorem ec5220_1133_1_1077 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_735 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_108 (ec5220_1133_1_735 q p) (ec5220_1133_1_812 q p) (ec5220_1133_1_1068 q p)

private theorem ec5220_1133_1_1078 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (ec5220_1133_1_709 q p) ec5220_1133_1_622 → @Eq Real (ec5220_1133_1_730 q p) (ec5220_1133_1_709 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_561 ec5220_1133_1_622) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_730 q p) (ec5220_1133_1_709 q p) ec5220_1133_1_561 ec5220_1133_1_622 (ec5220_1133_1_1067 q p)

private theorem ec5220_1133_1_1079 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_782) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_782 Bool.false (nat_lit 63) (ec5220_1133_1_1072 q p)

private theorem ec5220_1133_1_1080 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_147 (ec5220_1133_1_492 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_166 (ec5220_1133_1_697 q p) (Nat.add ec5220_1133_1_469 ec5220_1133_1_471) ec5220_1133_1_147 (ec5220_1133_1_492 q p) ec5220_1133_1_252 (Nat.mul (nat_lit 16) ec5220_1133_1_231) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_719 q p) ec5220_1133_1_69 ec5220_1133_1_207 (nat_lit 53125) (ec5220_1133_1_722 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec5220_1133_1_906 q p))) (ec5220_1133_1_724 q p (ec5220_1133_1_473 q p) ec5220_1133_1_231 (nat_lit 16) (ec5220_1133_1_721 q p ec5220_1133_1_30 (ec5220_1133_1_473 q p) ec5220_1133_1_295 (ec5220_1133_1_884 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1071 q p)

private theorem ec5220_1133_1_1081 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_415 q p) (ec5220_1133_1_114 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_668 ec5220_1133_1_608) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_415 q p) (ec5220_1133_1_114 q p) ec5220_1133_1_668 ec5220_1133_1_608 (ec5220_1133_1_950 q p ec5220_1133_1_506 (ec5220_1133_1_415 q p) (ec5220_1133_1_941 q p) (ec5220_1133_1_977 q p)) (ec5220_1133_1_1034 q p)

private theorem ec5220_1133_1_1082 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_668 ec5220_1133_1_608) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1081 q p (ec5220_1133_1_355 q p)

private theorem ec5220_1133_1_1083 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_780 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_794 ec5220_1133_1_780) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_794 ec5220_1133_1_780 Bool.false Bool.false (ec5220_1133_1_1073 q p)

private theorem ec5220_1133_1_1084 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_59 ec5220_1133_1_411 (ec5220_1133_1_773 q p) (ec5220_1133_1_1076 q p)

private theorem ec5220_1133_1_1085 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_59 ec5220_1133_1_411 (ec5220_1133_1_773 q p) (ec5220_1133_1_1076 q p)

private theorem ec5220_1133_1_1086 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_59 (ec5220_1133_1_773 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_59 ec5220_1133_1_411 (ec5220_1133_1_773 q p) (ec5220_1133_1_1076 q p)

private theorem ec5220_1133_1_1087 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_422 ec5220_1133_1_553 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_556 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_961 q p (ec5220_1133_1_735 q p) ec5220_1133_1_422 ec5220_1133_1_556 ec5220_1133_1_553 (ec5220_1133_1_1075 q p)

private theorem ec5220_1133_1_1088 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) ec5220_1133_1_737 → @LT.lt Real Real.instLT (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_557 ec5220_1133_1_737) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_956 q p (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) ec5220_1133_1_557 ec5220_1133_1_737 (ec5220_1133_1_1077 q p)

private theorem ec5220_1133_1_1089 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_783) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_783 Bool.false (nat_lit 63) (ec5220_1133_1_1082 q p)

private theorem ec5220_1133_1_1090 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_520 ec5220_1133_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_570 ec5220_1133_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1064 q p (ec5220_1133_1_952 q p ec5220_1133_1_514 ec5220_1133_1_520 (ec5220_1133_1_942 q p) (ec5220_1133_1_948 q p))

private theorem ec5220_1133_1_1091 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_570 ec5220_1133_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1090 q p ec5220_1133_1_665

private theorem ec5220_1133_1_1092 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) (Nat.add ec5220_1133_1_648 ec5220_1133_1_652) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_999 q p (ec5220_1133_1_989 q p)

private theorem ec5220_1133_1_1093 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_509 ec5220_1133_1_572) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1051 q p (ec5220_1133_1_821 q p ec5220_1133_1_563 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_811 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_473 q p) (ec5220_1133_1_417 q p)) (ec5220_1133_1_594 q p) ec5220_1133_1_476 ec5220_1133_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec5220_1133_1_811 q p) (ec5220_1133_1_473 q p) (ec5220_1133_1_417 q p) ec5220_1133_1_309 ec5220_1133_1_381 (ec5220_1133_1_814 q p ec5220_1133_1_1 (ec5220_1133_1_473 q p) ec5220_1133_1_293 (ec5220_1133_1_926 q p)) (ec5220_1133_1_814 q p ec5220_1133_1_57 (ec5220_1133_1_417 q p) (ec5220_1133_1_552 q p) (ec5220_1133_1_916 q p))) (ec5220_1133_1_816 q p ec5220_1133_1_106 (ec5220_1133_1_594 q p) (ec5220_1133_1_670 q p) (ec5220_1133_1_815 q p)) ((ec5220_1133_1_573 q p).2.2.2.2.2.2.1 ((ec5220_1133_1_565 q p).1 (ec5220_1133_1_974 q p) (ec5220_1133_1_973 q p)))))

private theorem ec5220_1133_1_1094 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec5220_1133_1_411)) (Nat.mul (nat_lit 594) ec5220_1133_1_548) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_958 q p ec5220_1133_1_411 ec5220_1133_1_548 (nat_lit 594) (ec5220_1133_1_1084 q p)

private theorem ec5220_1133_1_1095 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec5220_1133_1_411) (Nat.mul (nat_lit 1) ec5220_1133_1_547) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_960 q p ec5220_1133_1_411 ec5220_1133_1_547 (nat_lit 1) (ec5220_1133_1_1085 q p)

private theorem ec5220_1133_1_1096 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) ec5220_1133_1_10 ec5220_1133_1_258 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_949 q p ec5220_1133_1_10 (ec5220_1133_1_745 q p) ec5220_1133_1_258 (ec5220_1133_1_1086 q p)

private theorem ec5220_1133_1_1097 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1133_1_745 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 ec5220_1133_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p ec5220_1133_1_10 (ec5220_1133_1_745 q p) ec5220_1133_1_258 (ec5220_1133_1_1086 q p)

private theorem ec5220_1133_1_1098 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 ec5220_1133_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p ec5220_1133_1_10 (ec5220_1133_1_745 q p) ec5220_1133_1_258 (ec5220_1133_1_1086 q p)

private theorem ec5220_1133_1_1099 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_36 ec5220_1133_1_662 → @Eq Real ec5220_1133_1_36 ec5220_1133_1_411 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_548 ec5220_1133_1_662) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_411 ec5220_1133_1_36 ec5220_1133_1_548 ec5220_1133_1_662 (ec5220_1133_1_1084 q p)

private theorem ec5220_1133_1_1100 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_336 ec5220_1133_1_366) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_817 q p ec5220_1133_1_147 (ec5220_1133_1_492 q p) ec5220_1133_1_336 ec5220_1133_1_366 (ec5220_1133_1_832 q p (nat_lit 53125) (ec5220_1133_1_946 q p)) (ec5220_1133_1_819 q p (ec5220_1133_1_473 q p) ec5220_1133_1_313 (nat_lit 16) (ec5220_1133_1_816 q p ec5220_1133_1_1 (ec5220_1133_1_473 q p) ec5220_1133_1_293 (ec5220_1133_1_926 q p))) (ec5220_1133_1_1080 q p)

private theorem ec5220_1133_1_1101 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec5220_1133_1_477) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_821 q p ec5220_1133_1_477 Bool.false (nat_lit 15) (ec5220_1133_1_1100 q p)

private theorem ec5220_1133_1_1102 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_775) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_775 Bool.false (nat_lit 63) (ec5220_1133_1_1091 q p)

private theorem ec5220_1133_1_1103 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) ec5220_1133_1_718 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_502 ec5220_1133_1_718) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_818 q p ec5220_1133_1_502 ec5220_1133_1_718 Bool.false Bool.false (ec5220_1133_1_1101 q p)

private theorem ec5220_1133_1_1104 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_950 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108688)) (ec5220_1133_1_1096 q p)

private theorem ec5220_1133_1_1105 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_952 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108688)) (ec5220_1133_1_1096 q p)

private theorem ec5220_1133_1_1106 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_85 ec5220_1133_1_635 → @LE.le Real Real.instLE ec5220_1133_1_421 ec5220_1133_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_558 ec5220_1133_1_635) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_959 q p ec5220_1133_1_421 ec5220_1133_1_85 ec5220_1133_1_558 ec5220_1133_1_635 (ec5220_1133_1_1094 q p)

private theorem ec5220_1133_1_1107 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) ec5220_1133_1_733 → @LE.le Real Real.instLE (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_539 ec5220_1133_1_733) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_959 q p (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) ec5220_1133_1_539 ec5220_1133_1_733 (ec5220_1133_1_1097 q p)

private theorem ec5220_1133_1_1108 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_417 q p) (ec5220_1133_1_109 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_659 ec5220_1133_1_602) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_953 q p (ec5220_1133_1_417 q p) (ec5220_1133_1_109 q p) ec5220_1133_1_659 ec5220_1133_1_602 (ec5220_1133_1_950 q p ec5220_1133_1_478 (ec5220_1133_1_417 q p) (ec5220_1133_1_937 q p) (ec5220_1133_1_980 q p)) (ec5220_1133_1_1035 q p)

private theorem ec5220_1133_1_1109 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_659 ec5220_1133_1_602) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1108 q p (ec5220_1133_1_356 q p)

private theorem ec5220_1133_1_1110 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_839 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_779 ec5220_1133_1_839) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_779 ec5220_1133_1_839 Bool.false Bool.false (ec5220_1133_1_1102 q p)

private theorem ec5220_1133_1_1111 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_411 ec5220_1133_1_547 → @Eq Real ec5220_1133_1_411 ec5220_1133_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_530 ec5220_1133_1_547) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_69 ec5220_1133_1_411 ec5220_1133_1_530 ec5220_1133_1_547 (ec5220_1133_1_1104 q p)

private theorem ec5220_1133_1_1112 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec5220_1133_1_70 ec5220_1133_1_35)) (Nat.add ec5220_1133_1_667 ec5220_1133_1_577) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec5220_1133_1_951 q p) ec5220_1133_1_70 ec5220_1133_1_35 ec5220_1133_1_667 ec5220_1133_1_577 (ec5220_1133_1_958 q p ec5220_1133_1_36 ec5220_1133_1_663 (nat_lit 4) (ec5220_1133_1_950 q p ec5220_1133_1_493 ec5220_1133_1_36 (ec5220_1133_1_939 q p) (ec5220_1133_1_978 q p))) (ec5220_1133_1_1053 q p)

private theorem ec5220_1133_1_1113 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_777) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_777 Bool.false (nat_lit 63) (ec5220_1133_1_1109 q p)

private theorem ec5220_1133_1_1114 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add (nat_lit 0) ec5220_1133_1_528) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_956 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_951 q p)) (ec5220_1133_1_1105 q p)

private theorem ec5220_1133_1_1115 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add (nat_lit 0) ec5220_1133_1_528) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1114 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec5220_1133_1_1116 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) ec5220_1133_1_34 ec5220_1133_1_568 → @Eq Real ec5220_1133_1_34 ec5220_1133_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_776 ec5220_1133_1_568) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_957 q p ec5220_1133_1_292 ec5220_1133_1_34 ec5220_1133_1_776 ec5220_1133_1_568 (ec5220_1133_1_1112 q p)

private theorem ec5220_1133_1_1117 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 657)) ec5220_1133_1_540) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_540 Bool.true (nat_lit 657) (ec5220_1133_1_1115 q p)

private theorem ec5220_1133_1_1118 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_567 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_417 q p) ec5220_1133_1_36) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_649 ec5220_1133_1_798) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1000 q p (ec5220_1133_1_1005 q p)

private theorem ec5220_1133_1_1119 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_649 ec5220_1133_1_798) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1118 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec5220_1133_1_559 q p) (ec5220_1133_1_401 q p) Bool.false (nat_lit 2) (nat_lit 1) (ec5220_1133_1_555 q p) (@Eq.refl Bool Bool.true)).1 (ec5220_1133_1_973 q p))

private theorem ec5220_1133_1_1120 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_36 ec5220_1133_1_411 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_548 ec5220_1133_1_662) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1099 q p (ec5220_1133_1_979 q p)

private theorem ec5220_1133_1_1121 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_548 ec5220_1133_1_662) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1120 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec5220_1133_1_1122 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_843) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_843 Bool.false (nat_lit 63) (ec5220_1133_1_1119 q p)

private theorem ec5220_1133_1_1123 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec5220_1133_1_765) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_765 Bool.false (nat_lit 191) (ec5220_1133_1_1121 q p)

private theorem ec5220_1133_1_1124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_792 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_770 ec5220_1133_1_792) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_770 ec5220_1133_1_792 Bool.false Bool.false (ec5220_1133_1_1123 q p)

private theorem ec5220_1133_1_1125 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_35 ec5220_1133_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_634 ec5220_1133_1_578) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1033 q p (ec5220_1133_1_1054 q p)

private theorem ec5220_1133_1_1126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_634 ec5220_1133_1_578) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1125 q p ec5220_1133_1_154

private theorem ec5220_1133_1_1127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_416 q p) (ec5220_1133_1_103 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_603 ec5220_1133_1_584) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1047 q p (ec5220_1133_1_1042 q p)

private theorem ec5220_1133_1_1128 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_603 ec5220_1133_1_584) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1127 q p (ec5220_1133_1_357 q p)

private theorem ec5220_1133_1_1129 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_730 q p) (ec5220_1133_1_709 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_561 ec5220_1133_1_622) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1078 q p (ec5220_1133_1_1001 q p)

private theorem ec5220_1133_1_1130 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_760) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_760 Bool.false (nat_lit 63) (ec5220_1133_1_1126 q p)

private theorem ec5220_1133_1_1131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_758) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_758 Bool.false (nat_lit 63) (ec5220_1133_1_1128 q p)

private theorem ec5220_1133_1_1132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_766 ec5220_1133_1_875) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_766 ec5220_1133_1_875 Bool.false Bool.false (ec5220_1133_1_1130 q p)

private theorem ec5220_1133_1_1133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_561 ec5220_1133_1_622) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1129 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec5220_1133_1_727 q p) (ec5220_1133_1_706 q p) (ec5220_1133_1_976 q p))

private theorem ec5220_1133_1_1134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1133_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_567 q p) (ec5220_1133_1_473 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_631 ec5220_1133_1_778) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1009 q p (ec5220_1133_1_1092 q p)

private theorem ec5220_1133_1_1135 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_751) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_751 Bool.false (nat_lit 63) (ec5220_1133_1_1133 q p)

private theorem ec5220_1133_1_1136 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_900 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_757 ec5220_1133_1_900) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_757 ec5220_1133_1_900 Bool.false Bool.false (ec5220_1133_1_1135 q p)

private theorem ec5220_1133_1_1137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_421 ec5220_1133_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_558 ec5220_1133_1_635) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1106 q p (ec5220_1133_1_1025 q p)

private theorem ec5220_1133_1_1138 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_558 ec5220_1133_1_635) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1137 q p ec5220_1133_1_306

private theorem ec5220_1133_1_1139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_793 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_746 ec5220_1133_1_793) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_746 ec5220_1133_1_793 Bool.false Bool.false (ec5220_1133_1_1138 q p)

private theorem ec5220_1133_1_1140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec5220_1133_1_416 q p) (ec5220_1133_1_745 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_583 ec5220_1133_1_538) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1050 q p (ec5220_1133_1_1098 q p)

private theorem ec5220_1133_1_1141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_631 ec5220_1133_1_778) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1134 q p ((ec5220_1133_1_696 q p).2.2.2.2.2.2.1 ((ec5220_1133_1_678 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec5220_1133_1_52 (ec5220_1133_1_694 q p) ec5220_1133_1_508 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_559 q p) (nat_lit 0) ec5220_1133_1_116 (ec5220_1133_1_716 q p) (ec5220_1133_1_907 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_771 q p Bool.true Bool.false (ec5220_1133_1_739 q p Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_712 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_401 q p) (nat_lit 0) ec5220_1133_1_172 (ec5220_1133_1_717 q p) (ec5220_1133_1_876 q p) (ec5220_1133_1_973 q p))) (ec5220_1133_1_947 q p))) (ec5220_1133_1_974 q p)))

private theorem ec5220_1133_1_1142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_840) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_840 Bool.false (nat_lit 63) (ec5220_1133_1_1141 q p)

private theorem ec5220_1133_1_1143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_796 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_842 ec5220_1133_1_796) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_842 ec5220_1133_1_796 Bool.false Bool.false (ec5220_1133_1_1142 q p)

private theorem ec5220_1133_1_1144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_560 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1074 q p (ec5220_1133_1_1095 q p)

private theorem ec5220_1133_1_1145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_951 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) (Nat.add ec5220_1133_1_556 ec5220_1133_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1087 q p (ec5220_1133_1_1095 q p)

private theorem ec5220_1133_1_1146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_34 ec5220_1133_1_292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_776 ec5220_1133_1_568) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1116 q p (ec5220_1133_1_1059 q p)

private theorem ec5220_1133_1_1147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_776 ec5220_1133_1_568) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1146 q p ec5220_1133_1_298

private theorem ec5220_1133_1_1148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_838) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_838 Bool.false (nat_lit 63) (ec5220_1133_1_1147 q p)

private theorem ec5220_1133_1_1149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_811 q p) (Nat.add ec5220_1133_1_502 ec5220_1133_1_718) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1103 q p (ec5220_1133_1_1093 q p)

private theorem ec5220_1133_1_1150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1133_1_411 ec5220_1133_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_530 ec5220_1133_1_547) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1111 q p (ec5220_1133_1_1085 q p)

private theorem ec5220_1133_1_1151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_530 ec5220_1133_1_547) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1150 q p ec5220_1133_1_503

private theorem ec5220_1133_1_1152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_794 ec5220_1133_1_780) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1083 q p (ec5220_1133_1_1113 q p)

private theorem ec5220_1133_1_1153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 657)) ec5220_1133_1_711) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_711 Bool.false (nat_lit 657) (ec5220_1133_1_1151 q p)

private theorem ec5220_1133_1_1154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_139 (ec5220_1133_1_601 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5171072) ec5220_1133_1_187 (ec5220_1133_1_799 q p) (Nat.add ec5220_1133_1_502 ec5220_1133_1_718) ec5220_1133_1_139 (ec5220_1133_1_601 q p) (Nat.mul (nat_lit 40375) ec5220_1133_1_269) (Nat.mul (nat_lit 8) ec5220_1133_1_389) (ec5220_1133_1_819 q p ec5220_1133_1_69 ec5220_1133_1_269 (nat_lit 40375) (ec5220_1133_1_816 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5171072)) (ec5220_1133_1_940 q p))) (ec5220_1133_1_820 q p (ec5220_1133_1_594 q p) ec5220_1133_1_389 (nat_lit 8) (ec5220_1133_1_814 q p ec5220_1133_1_106 (ec5220_1133_1_594 q p) (ec5220_1133_1_670 q p) (ec5220_1133_1_815 q p))) (nat_lit 31) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1149 q p)

private theorem ec5220_1133_1_1155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_912 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_892 ec5220_1133_1_912) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_892 ec5220_1133_1_912 Bool.false Bool.false (ec5220_1133_1_1152 q p)

private theorem ec5220_1133_1_1156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_767 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_726 ec5220_1133_1_767) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_726 ec5220_1133_1_767 Bool.false Bool.false (ec5220_1133_1_1153 q p)

private theorem ec5220_1133_1_1157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.add ec5220_1133_1_282 ec5220_1133_1_373) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_804 q p) ec5220_1133_1_139 (ec5220_1133_1_601 q p) ec5220_1133_1_282 ec5220_1133_1_373 (ec5220_1133_1_808 q p ec5220_1133_1_69 ec5220_1133_1_175 (nat_lit 40375) (ec5220_1133_1_802 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10586161184)) (ec5220_1133_1_925 q p))) (ec5220_1133_1_809 q p (ec5220_1133_1_594 q p) ec5220_1133_1_311 (nat_lit 8) (ec5220_1133_1_801 q p ec5220_1133_1_64 (ec5220_1133_1_594 q p) (ec5220_1133_1_661 q p) (ec5220_1133_1_806 q p))) (ec5220_1133_1_1154 q p)

private theorem ec5220_1133_1_1158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.mul (Nat.succ (nat_lit 65535)) ec5220_1133_1_456) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_807 q p ec5220_1133_1_456 Bool.false (nat_lit 65535) (ec5220_1133_1_1157 q p)

private theorem ec5220_1133_1_1159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) ec5220_1133_1_545 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.add ec5220_1133_1_485 ec5220_1133_1_545) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_804 q p) ec5220_1133_1_485 ec5220_1133_1_545 Bool.false Bool.true (ec5220_1133_1_1158 q p)

private theorem ec5220_1133_1_1160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_804 q p) (Nat.add ec5220_1133_1_485 ec5220_1133_1_545) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1159 q p (ec5220_1133_1_807 q p ec5220_1133_1_526 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_804 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec5220_1133_1_594 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_582 q p) ec5220_1133_1_145) ec5220_1133_1_369 ec5220_1133_1_420 (ec5220_1133_1_808 q p (ec5220_1133_1_594 q p) ec5220_1133_1_335 (nat_lit 65536) (ec5220_1133_1_802 q p ec5220_1133_1_64 (ec5220_1133_1_594 q p) (ec5220_1133_1_661 q p) (ec5220_1133_1_806 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_804 q p) (ec5220_1133_1_582 q p) ec5220_1133_1_145 ec5220_1133_1_256 ec5220_1133_1_237 (ec5220_1133_1_801 q p ec5220_1133_1_12 (ec5220_1133_1_582 q p) ec5220_1133_1_266 (ec5220_1133_1_914 q p)) (ec5220_1133_1_824 q p (nat_lit 1048576) (ec5220_1133_1_938 q p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec5220_1133_1_582 q p)).2.1 ((ec5220_1133_1_573 q p).1 (ec5220_1133_1_650 q p) (ec5220_1133_1_297 q p)))))

private theorem ec5220_1133_1_1161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_770 ec5220_1133_1_792) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1124 q p (ec5220_1133_1_1089 q p)

private theorem ec5220_1133_1_1162 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_143 (ec5220_1133_1_582 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10586161184) ec5220_1133_1_99 (ec5220_1133_1_791 q p) (Nat.add ec5220_1133_1_485 ec5220_1133_1_545) ec5220_1133_1_143 (ec5220_1133_1_582 q p) (Nat.mul (nat_lit 329703424) ec5220_1133_1_170) (ec5220_1133_1_121 ec5220_1133_1_12) (ec5220_1133_1_824 q p (nat_lit 329703424) (ec5220_1133_1_938 q p)) (ec5220_1133_1_802 q p ec5220_1133_1_12 (ec5220_1133_1_582 q p) ec5220_1133_1_266 (ec5220_1133_1_914 q p)) (nat_lit 7) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1160 q p)

private theorem ec5220_1133_1_1163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.add ec5220_1133_1_260 ec5220_1133_1_229) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_829 q p) ec5220_1133_1_143 (ec5220_1133_1_582 q p) ec5220_1133_1_260 ec5220_1133_1_229 (ec5220_1133_1_831 q p ec5220_1133_1_69 ec5220_1133_1_195 (nat_lit 329703424) (ec5220_1133_1_830 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627404)) (ec5220_1133_1_933 q p))) (ec5220_1133_1_826 q p ec5220_1133_1_29 (ec5220_1133_1_582 q p) ec5220_1133_1_257 (ec5220_1133_1_921 q p)) (ec5220_1133_1_1162 q p)

private theorem ec5220_1133_1_1164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.mul (Nat.succ (nat_lit 1)) ec5220_1133_1_424) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_829 q p) ec5220_1133_1_424 Bool.true (nat_lit 1) (ec5220_1133_1_1163 q p)

private theorem ec5220_1133_1_1165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) ec5220_1133_1_454 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.add ec5220_1133_1_450 ec5220_1133_1_454) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_829 q p) ec5220_1133_1_450 ec5220_1133_1_454 Bool.true Bool.false (ec5220_1133_1_1164 q p)

private theorem ec5220_1133_1_1166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_829 q p) (Nat.add ec5220_1133_1_450 ec5220_1133_1_454) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1165 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1133_1_829 q p) (ec5220_1133_1_593 q p) (ec5220_1133_1_706 q p) ec5220_1133_1_321 ec5220_1133_1_327 (ec5220_1133_1_831 q p (ec5220_1133_1_582 q p) ec5220_1133_1_243 (nat_lit 2) (ec5220_1133_1_830 q p ec5220_1133_1_29 (ec5220_1133_1_582 q p) ec5220_1133_1_257 (ec5220_1133_1_921 q p))) (ec5220_1133_1_826 q p ec5220_1133_1_53 (ec5220_1133_1_706 q p) (ec5220_1133_1_660 q p) (ec5220_1133_1_828 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec5220_1133_1_451 q p) (ec5220_1133_1_559 q p) (ec5220_1133_1_414 q p) (ec5220_1133_1_706 q p) (ec5220_1133_1_593 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec5220_1133_1_507 q p (ec5220_1133_1_559 q p)) (ec5220_1133_1_706 q p) (ec5220_1133_1_734 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec5220_1133_1_451 q p) (ec5220_1133_1_559 q p) (ec5220_1133_1_527 q p) (ec5220_1133_1_621 q p) (ec5220_1133_1_734 q p) (ec5220_1133_1_460 q p) (ec5220_1133_1_564 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec5220_1133_1_559 q p) (ec5220_1133_1_527 q p) ec5220_1133_1_69 (ec5220_1133_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec5220_1133_1_527 q p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec5220_1133_1_559 q p) (ec5220_1133_1_451 q p) (ec5220_1133_1_621 q p) (ec5220_1133_1_527 q p) (ec5220_1133_1_734 q p) (ec5220_1133_1_564 q p) (ec5220_1133_1_460 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec5220_1133_1_559 q p) ec5220_1133_1_69 (ec5220_1133_1_527 q p) (ec5220_1133_1_527 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec5220_1133_1_527 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec5220_1133_1_451 q p) (nat_lit 2) (ec5220_1133_1_401 q p) (ec5220_1133_1_582 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec5220_1133_1_582 q p))) (ec5220_1133_1_769 q p)))

private theorem ec5220_1133_1_1167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_706 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2637627404) ec5220_1133_1_120 (ec5220_1133_1_823 q p) (Nat.add ec5220_1133_1_450 ec5220_1133_1_454) ec5220_1133_1_142 (ec5220_1133_1_706 q p) (Nat.mul (nat_lit 659406848) ec5220_1133_1_211) (ec5220_1133_1_156 ec5220_1133_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_829 q p) ec5220_1133_1_69 ec5220_1133_1_211 (nat_lit 659406848) (ec5220_1133_1_826 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627404)) (ec5220_1133_1_933 q p))) (ec5220_1133_1_830 q p ec5220_1133_1_53 (ec5220_1133_1_706 q p) (ec5220_1133_1_660 q p) (ec5220_1133_1_828 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1166 q p)

private theorem ec5220_1133_1_1168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_706 q p) (ec5220_1133_1_727 q p) → @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_727 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_729 q p (ec5220_1133_1_727 q p) (ec5220_1133_1_1167 q p)

private theorem ec5220_1133_1_1169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_706 q p) (ec5220_1133_1_732 q p) → @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_732 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_729 q p (ec5220_1133_1_732 q p) (ec5220_1133_1_1167 q p)

private theorem ec5220_1133_1_1170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_732 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1169 q p (ec5220_1133_1_707 q p).1

private theorem ec5220_1133_1_1171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_746 ec5220_1133_1_793) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1139 q p (ec5220_1133_1_1079 q p)

private theorem ec5220_1133_1_1172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_259 ec5220_1133_1_261) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_789 q p ec5220_1133_1_142 (ec5220_1133_1_732 q p) ec5220_1133_1_259 ec5220_1133_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_788 q p) ec5220_1133_1_69 ec5220_1133_1_161 (nat_lit 659406848) (ec5220_1133_1_787 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627400)) (ec5220_1133_1_923 q p))) (ec5220_1133_1_784 q p ec5220_1133_1_26 (ec5220_1133_1_732 q p) ec5220_1133_1_267 (ec5220_1133_1_909 q p)) (ec5220_1133_1_1170 q p)

private theorem ec5220_1133_1_1173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) ec5220_1133_1_353 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_423 ec5220_1133_1_353) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_790 q p ec5220_1133_1_423 ec5220_1133_1_353 Bool.true Bool.true (ec5220_1133_1_1172 q p)

private theorem ec5220_1133_1_1174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec5220_1133_1_142 (ec5220_1133_1_727 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1168 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec5220_1133_1_727 q p) (ec5220_1133_1_706 q p) (ec5220_1133_1_976 q p))

private theorem ec5220_1133_1_1175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_423 ec5220_1133_1_353) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1173 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_788 q p) ec5220_1133_1_264 Bool.true (nat_lit 659406844) (ec5220_1133_1_789 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_788 q p)) (ec5220_1133_1_936 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec5220_1133_1_1176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add ec5220_1133_1_183 ec5220_1133_1_168) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_759 q p ec5220_1133_1_142 (ec5220_1133_1_727 q p) ec5220_1133_1_183 ec5220_1133_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_754 q p) ec5220_1133_1_69 ec5220_1133_1_111 (nat_lit 659406848) (ec5220_1133_1_756 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2637627396)) (ec5220_1133_1_899 q p))) (ec5220_1133_1_753 q p ec5220_1133_1_27 (ec5220_1133_1_727 q p) ec5220_1133_1_277 (ec5220_1133_1_755 q p)) (ec5220_1133_1_1174 q p)

private theorem ec5220_1133_1_1177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) ec5220_1133_1_305 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add ec5220_1133_1_392 ec5220_1133_1_305) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_754 q p) ec5220_1133_1_392 ec5220_1133_1_305 Bool.true Bool.true (ec5220_1133_1_1176 q p)

private theorem ec5220_1133_1_1178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_754 q p) (Nat.add ec5220_1133_1_392 ec5220_1133_1_305) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1177 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_754 q p) ec5220_1133_1_204 Bool.true (nat_lit 659406846) (ec5220_1133_1_759 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_754 q p)) (ec5220_1133_1_918 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec5220_1133_1_1179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_788 q p) (Nat.add ec5220_1133_1_435 ec5220_1133_1_524) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_790 q p ec5220_1133_1_435 ec5220_1133_1_524 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_788 q p) ec5220_1133_1_135 ec5220_1133_1_131 ec5220_1133_1_333 ec5220_1133_1_268 (ec5220_1133_1_787 q p ec5220_1133_1_38 ec5220_1133_1_135 (ec5220_1133_1_747 q p) (ec5220_1133_1_785 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1133_1_788 q p) ec5220_1133_1_69 ec5220_1133_1_203 (nat_lit 3) (ec5220_1133_1_936 q p)) ec5220_1133_1_543) (ec5220_1133_1_1175 q p)

private theorem ec5220_1133_1_1180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_69 (ec5220_1133_1_727 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2637627396) ec5220_1133_1_66 (ec5220_1133_1_743 q p) (Nat.add ec5220_1133_1_392 ec5220_1133_1_305) ec5220_1133_1_69 (ec5220_1133_1_727 q p) ec5220_1133_1_88 (ec5220_1133_1_73 ec5220_1133_1_27) (ec5220_1133_1_918 q p) (ec5220_1133_1_756 q p ec5220_1133_1_27 (ec5220_1133_1_727 q p) ec5220_1133_1_277 (ec5220_1133_1_755 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec5220_1133_1_1178 q p)

private theorem ec5220_1133_1_1181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1133_1_135 (ec5220_1133_1_732 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2637627400) ec5220_1133_1_112 (ec5220_1133_1_774 q p) (Nat.add ec5220_1133_1_435 ec5220_1133_1_524) ec5220_1133_1_135 (ec5220_1133_1_732 q p) (ec5220_1133_1_155 ec5220_1133_1_38) (ec5220_1133_1_129 ec5220_1133_1_26) (ec5220_1133_1_784 q p ec5220_1133_1_38 ec5220_1133_1_135 (ec5220_1133_1_747 q p) (ec5220_1133_1_785 q p)) (ec5220_1133_1_787 q p ec5220_1133_1_26 (ec5220_1133_1_732 q p) ec5220_1133_1_267 (ec5220_1133_1_909 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec5220_1133_1_1179 q p)

private theorem ec5220_1133_1_1182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec5220_1133_1_735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_730 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_557 ec5220_1133_1_737) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1088 q p (ec5220_1133_1_1144 q p)

private theorem ec5220_1133_1_1183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_849 q p) (Nat.add ec5220_1133_1_163 ec5220_1133_1_280) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_849 q p) ec5220_1133_1_69 (ec5220_1133_1_727 q p) ec5220_1133_1_163 ec5220_1133_1_280 (ec5220_1133_1_851 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_944 q p)) (ec5220_1133_1_943 q p) (ec5220_1133_1_1180 q p)

private theorem ec5220_1133_1_1184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_867 q p) (Nat.add ec5220_1133_1_344 ec5220_1133_1_280) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_867 q p) ec5220_1133_1_135 (ec5220_1133_1_732 q p) ec5220_1133_1_344 ec5220_1133_1_280 (ec5220_1133_1_869 q p ec5220_1133_1_68 ec5220_1133_1_135 (ec5220_1133_1_847 q p) (ec5220_1133_1_860 q p)) (ec5220_1133_1_965 q p) (ec5220_1133_1_1181 q p)

private theorem ec5220_1133_1_1185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_745 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_735 q p) ec5220_1133_1_422) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_539 ec5220_1133_1_733) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1107 q p (ec5220_1133_1_1145 q p)

private theorem ec5220_1133_1_1186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_805 ec5220_1133_1_885) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1045 q p (ec5220_1133_1_1161 q p)

private theorem ec5220_1133_1_1187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_779 ec5220_1133_1_839) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1110 q p (ec5220_1133_1_1148 q p)

private theorem ec5220_1133_1_1188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_849 q p) (Nat.add ec5220_1133_1_511 ec5220_1133_1_409) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_849 q p) ec5220_1133_1_511 ec5220_1133_1_409 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_849 q p) (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec5220_1133_1_727 q p) ec5220_1133_1_69) ec5220_1133_1_344 ec5220_1133_1_410 (ec5220_1133_1_851 q p ec5220_1133_1_68 (ec5220_1133_1_732 q p) (ec5220_1133_1_744 q p) (ec5220_1133_1_850 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_849 q p) (ec5220_1133_1_727 q p) ec5220_1133_1_69 ec5220_1133_1_280 ec5220_1133_1_217 (ec5220_1133_1_943 q p) (ec5220_1133_1_852 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_944 q p))) (ec5220_1133_1_707 q p).2.1) (ec5220_1133_1_1183 q p)

private theorem ec5220_1133_1_1189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_867 q p) (Nat.add ec5220_1133_1_510 ec5220_1133_1_436) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_867 q p) ec5220_1133_1_510 ec5220_1133_1_436 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_867 q p) (ec5220_1133_1_742 q p) (ec5220_1133_1_741 q p) ec5220_1133_1_163 ec5220_1133_1_446 (ec5220_1133_1_869 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_966 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_867 q p) (ec5220_1133_1_732 q p) ec5220_1133_1_135 ec5220_1133_1_280 ec5220_1133_1_347 (ec5220_1133_1_965 q p) (ec5220_1133_1_861 q p ec5220_1133_1_68 ec5220_1133_1_135 (ec5220_1133_1_847 q p) (ec5220_1133_1_860 q p))) (ec5220_1133_1_736 q p)) (ec5220_1133_1_1184 q p)

private theorem ec5220_1133_1_1190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_904 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_895 ec5220_1133_1_904) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_895 ec5220_1133_1_904 Bool.false Bool.false (ec5220_1133_1_1187 q p)

private theorem ec5220_1133_1_1191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_727 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_844 q p) (Nat.add ec5220_1133_1_511 ec5220_1133_1_409) (ec5220_1133_1_732 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_727 q p)) ec5220_1133_1_347 ec5220_1133_1_332 (ec5220_1133_1_852 q p ec5220_1133_1_68 (ec5220_1133_1_732 q p) (ec5220_1133_1_744 q p) (ec5220_1133_1_850 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_849 q p) (ec5220_1133_1_727 q p) ec5220_1133_1_273 (nat_lit 2) (ec5220_1133_1_851 q p ec5220_1133_1_8 (ec5220_1133_1_727 q p) ec5220_1133_1_236 (ec5220_1133_1_924 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1188 q p)

private theorem ec5220_1133_1_1192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec5220_1133_1_742 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_732 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec5220_1133_1_113 (ec5220_1133_1_859 q p) (Nat.add ec5220_1133_1_510 ec5220_1133_1_436) (ec5220_1133_1_742 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec5220_1133_1_732 q p)) ec5220_1133_1_217 ec5220_1133_1_332 (ec5220_1133_1_861 q p (nat_lit 1) (ec5220_1133_1_742 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec5220_1133_1_966 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_867 q p) (ec5220_1133_1_732 q p) ec5220_1133_1_273 (nat_lit 2) (ec5220_1133_1_869 q p ec5220_1133_1_8 (ec5220_1133_1_732 q p) (ec5220_1133_1_750 q p) (ec5220_1133_1_930 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec5220_1133_1_1189 q p)

private theorem ec5220_1133_1_1193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec5220_1133_1_742 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec5220_1133_1_732 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_987 q p (ec5220_1133_1_1192 q p)

private theorem ec5220_1133_1_1194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_726 ec5220_1133_1_767) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1156 q p (ec5220_1133_1_1131 q p)

private theorem ec5220_1133_1_1195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_766 ec5220_1133_1_875) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1132 q p (ec5220_1133_1_1171 q p)

private theorem ec5220_1133_1_1196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_892 ec5220_1133_1_912) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1155 q p (ec5220_1133_1_1186 q p)

private theorem ec5220_1133_1_1197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_539 ec5220_1133_1_733) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1185 q p (ec5220_1133_1_1193 q p)

private theorem ec5220_1133_1_1198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec5220_1133_1_795) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p ec5220_1133_1_795 Bool.false (nat_lit 63) (ec5220_1133_1_1197 q p)

private theorem ec5220_1133_1_1199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_895 ec5220_1133_1_904) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1190 q p (ec5220_1133_1_1195 q p)

private theorem ec5220_1133_1_1200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) ec5220_1133_1_935 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_929 ec5220_1133_1_935) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p ec5220_1133_1_929 ec5220_1133_1_935 Bool.false Bool.true (ec5220_1133_1_1199 q p)

private theorem ec5220_1133_1_1201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_842 ec5220_1133_1_796) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1143 q p (ec5220_1133_1_1198 q p)

private theorem ec5220_1133_1_1202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add ec5220_1133_1_757 ec5220_1133_1_900) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_1136 q p (ec5220_1133_1_1201 q p)

private theorem ec5220_1133_1_1203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_98 (ec5220_1133_1_857 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_934 q p

private theorem ec5220_1133_1_1206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_879 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_883 q p

private theorem ec5220_1133_1_1207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_764 q p

private theorem ec5220_1133_1_1209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_954 q p

private theorem ec5220_1133_1_1210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) ec5220_1133_1_69 ec5220_1133_1_281 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_879 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec5220_1133_1_69) (Nat.mul n ec5220_1133_1_281) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_891 q p

private theorem ec5220_1133_1_1211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_880 q p

private theorem ec5220_1133_1_1213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_42 (ec5220_1133_1_748 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_761 q p

private theorem ec5220_1133_1_1214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_221 (ec5220_1133_1_873 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_878 q p

private theorem ec5220_1133_1_1215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_882 q p

private theorem ec5220_1133_1_1216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1322295288) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1322295288) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1322295288) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_42 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_762 q p

private theorem ec5220_1133_1_1217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) ec5220_1133_1_0 ec5220_1133_1_288 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_901 q p

private theorem ec5220_1133_1_1218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) ec5220_1133_1_40 (ec5220_1133_1_772 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_967 q p

private theorem ec5220_1133_1_1219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_951 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_955 q p

private theorem ec5220_1133_1_1220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1133_1_763 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1133_1_763 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_768 q p

private theorem ec5220_1133_1_1222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p)) ec5220_1133_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1133_1_975 q p

private theorem ec5220_1133_1_1225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p)) → @LT.lt Real Real.instLT (ec5220_1133_1_1223 q p) (ec5220_1133_1_1208 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec5220_1133_1_1208 q p) (ec5220_1133_1_1223 q p) h

private theorem ec5220_1133_1_1226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 108688) ec5220_1133_1_518 (ec5220_1133_1_945 q p) (Nat.add ec5220_1133_1_962 ec5220_1133_1_968) (ec5220_1133_1_1209 q p ec5220_1133_1_962 ec5220_1133_1_968 Bool.true Bool.true (ec5220_1133_1_1209 q p ec5220_1133_1_911 ec5220_1133_1_928 Bool.true Bool.false (ec5220_1133_1_1209 q p ec5220_1133_1_841 ec5220_1133_1_845 Bool.true Bool.false (ec5220_1133_1_1209 q p ec5220_1133_1_810 ec5220_1133_1_549 Bool.true Bool.true (ec5220_1133_1_1219 q p ec5220_1133_1_800 Bool.true (nat_lit 63) (ec5220_1133_1_1182 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec5220_1133_1_1221 q p) (ec5220_1133_1_727 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1322295288) ec5220_1133_1_42 (ec5220_1133_1_748 q p) (Nat.add ec5220_1133_1_394 ec5220_1133_1_300) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec5220_1133_1_1221 q p) (nat_lit 0) (ec5220_1133_1_81 ec5220_1133_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec5220_1133_1_1212 q p)) (ec5220_1133_1_1207 q p ec5220_1133_1_0 (ec5220_1133_1_1221 q p) ec5220_1133_1_288 (ec5220_1133_1_1213 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1133_1_1212 q p) ec5220_1133_1_394 ec5220_1133_1_300 Bool.true Bool.true (ec5220_1133_1_1220 q p ec5220_1133_1_150 (ec5220_1133_1_1221 q p) ec5220_1133_1_210 ec5220_1133_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_1212 q p) ec5220_1133_1_69 ec5220_1133_1_100 (nat_lit 330573821) (ec5220_1133_1_1207 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295288)) (ec5220_1133_1_1217 q p))) (ec5220_1133_1_1216 q p ec5220_1133_1_0 (ec5220_1133_1_1221 q p) ec5220_1133_1_288 (ec5220_1133_1_1213 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1322295308) ec5220_1133_1_221 (ec5220_1133_1_873 q p) (Nat.add ec5220_1133_1_497 ec5220_1133_1_684) ec5220_1133_1_150 (ec5220_1133_1_1221 q p) (Nat.mul (nat_lit 330573821) ec5220_1133_1_281) (ec5220_1133_1_226 ec5220_1133_1_40) (ec5220_1133_1_1210 q p (nat_lit 330573821) (ec5220_1133_1_1222 q p)) (ec5220_1133_1_1211 q p ec5220_1133_1_40 (ec5220_1133_1_1221 q p) (ec5220_1133_1_1204 q p) (ec5220_1133_1_1203 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec5220_1133_1_1206 q p ec5220_1133_1_497 ec5220_1133_1_684 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1133_1_1224 q p) ec5220_1133_1_135 ec5220_1133_1_131 ec5220_1133_1_387 ec5220_1133_1_326 (ec5220_1133_1_1211 q p ec5220_1133_1_98 ec5220_1133_1_135 (ec5220_1133_1_1205 q p) (ec5220_1133_1_1214 q p)) (ec5220_1133_1_1210 q p (nat_lit 3) (ec5220_1133_1_1222 q p)) ec5220_1133_1_543) (ec5220_1133_1_1206 q p ec5220_1133_1_462 ec5220_1133_1_562 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1133_1_1224 q p) ec5220_1133_1_137 (ec5220_1133_1_1208 q p) ec5220_1133_1_307 ec5220_1133_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1133_1_1224 q p) ec5220_1133_1_69 ec5220_1133_1_235 (nat_lit 330573824) (ec5220_1133_1_1211 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295308)) (ec5220_1133_1_969 q p))) (ec5220_1133_1_1215 q p ec5220_1133_1_19 (ec5220_1133_1_1208 q p) ec5220_1133_1_232 (ec5220_1133_1_1218 q p)) (ec5220_1133_1_1070 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec5220_1133_1_1223 q p) (ec5220_1133_1_1208 q p) (ec5220_1133_1_1225 q p h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1133_1_1224 q p) (ec5220_1133_1_1208 q p) (ec5220_1133_1_741 q p) ec5220_1133_1_339 ec5220_1133_1_504 (ec5220_1133_1_1211 q p ec5220_1133_1_19 (ec5220_1133_1_1208 q p) ec5220_1133_1_232 (ec5220_1133_1_1218 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec5220_1133_1_1224 q p) (ec5220_1133_1_1221 q p) ec5220_1133_1_135 ec5220_1133_1_359 ec5220_1133_1_386 (ec5220_1133_1_1215 q p ec5220_1133_1_40 (ec5220_1133_1_1221 q p) (ec5220_1133_1_1204 q p) (ec5220_1133_1_1203 q p)) (ec5220_1133_1_1215 q p ec5220_1133_1_98 ec5220_1133_1_135 (ec5220_1133_1_1205 q p) (ec5220_1133_1_1214 q p))) (ec5220_1133_1_736 q p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1133_1_1212 q p) ec5220_1133_1_218 Bool.true (nat_lit 330573820) (ec5220_1133_1_1220 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1133_1_69 (nat_lit 0) ec5220_1133_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1133_1_1212 q p)) (ec5220_1133_1_1216 q p (nat_lit 1) ec5220_1133_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1322295288)) (ec5220_1133_1_1217 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (ec5220_1133_1_1191 q p)))) (ec5220_1133_1_1117 q p)) (ec5220_1133_1_1194 q p)) (ec5220_1133_1_1196 q p)) (ec5220_1133_1_1200 q p (ec5220_1133_1_1209 q p ec5220_1133_1_893 ec5220_1133_1_917 Bool.true Bool.false (ec5220_1133_1_1209 q p ec5220_1133_1_740 ec5220_1133_1_846 Bool.true Bool.false (ec5220_1133_1_1219 q p ec5220_1133_1_738 Bool.true (nat_lit 63) (ec5220_1133_1_1140 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec5220_1133_1_1223 q p) (ec5220_1133_1_1208 q p) (ec5220_1133_1_1225 q p h) ((ec5220_1133_1_350 q p).1 (ec5220_1133_1_972 q p))))) (ec5220_1133_1_1122 q p)) (ec5220_1133_1_1202 q p)))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem card_bin_le : (Fintype.card p.Bin : ℝ) ≤ p.B ^ 381 := by
  rw [p.card_bin, count_eq]
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec5220_1133_1_742 q p) (ec5220_1133_1_404 q p)) (ec5220_1133_1_1226 q p))

theorem cut_zero : p.fan.cut 0 = -p.U := by simp [fan]

theorem cut_last : p.fan.cut (Fin.last _) = p.U := by
  change -p.U + p.mesh * (p.count : ℝ) = _
  rw [mesh, div_mul_cancel₀ _ (Nat.cast_pos.mpr p.count_pos).ne']
  ring

variable {p} {P : Plane}

namespace Bin

variable {i : p.Bin}

theorem reg.neg_U_le_lo (h : i.reg) : -p.U ≤ i.lo := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_zero]
  exact p.fan.mono (Fin.zero_le _)

theorem reg.hi_le_U (h : i.reg) : i.hi ≤ p.U := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_last]
  exact p.fan.mono (Fin.le_last _)

private theorem inner_x : ⟪p.fan.x, P⟫ = P 0 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

private theorem inner_y : ⟪p.fan.y, P⟫ = P 1 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

/-- For regular bins, the open sector is exactly the open interval of
slopes in the positive-horizontal half-plane. -/
theorem reg.sector_iff (h : i.reg) :
    P ∈ i.sector ↔ 0 < P 0 ∧ slope P ∈ Ioo i.lo i.hi := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y,
    slope, mem_Ioo, lo, hi]
  refine and_congr_right fun h => ?_
  rw [lt_div_iff₀ h, div_lt_iff₀ h]

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Wall
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fan walls

For sufficiently positive horizontal coordinate, small support at a wall
forces membership in the open sector, hence walls for all other bins have
large support.
Here we apply the pin estimate to two wall profiles; their arguments need
not separately be away from the origin.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q) {P : Plane}

variable {p}

namespace Bin

variable {i j : p.Bin} {U V : Cell}

theorem eq_of_sector_cover (hi : P ∈ i.sector) (hj : P ∈ p.fan.cover j) : i = j :=
  p.fan.unique hi hj

theorem eq_of_sector (hi : P ∈ i.sector) (hj : P ∈ j.sector) : i = j :=
  eq_of_sector_cover hi (p.fan.inside_subset_cover j hj)

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.instContinuousMapClassPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_insert _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_le _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.seg_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endpoints for the high digit

Conditions at endpoints use the open sector of the output interval. Endpoints are defined
on all of `Momentum`, avoiding a reduction to finite points in the tag test itself.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace ClockSector

theorem core_of {p : Plane} {I : ClockSector} (h : 0 < p 0) :
    I.core (Momentum.of p) ↔ I.interior p := by
  simp only [core, Momentum.coord, Momentum.of, evalMomentum, EReal.coe_lt_coe_iff]
  simp [interior, PiLp.inner_apply, Fin.sum_univ_two, h, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem endpoint_of {p : Plane} {I : ClockSector} :
    I.Endpoint (Momentum.of p) ↔
      (0.9 ≤ p 0 ∧ p 0 ≤ 1.1) ∧ I.interior p := by
  rw [Endpoint, Momentum.clockHoriz_of_q846]
  exact and_congr_right fun h => core_of (lt_of_lt_of_le (by norm_num) h.1)

end ClockSector

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Foundation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.S_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.budget_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.charge_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.h_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.res_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.s_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.v_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.x_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.charge_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initial labels and scales of a pulse

Encoding of the labels as algebraic integers, initial view with variants
for pricing, and choice of scales satisfying numerical bounds.
-/

section
noncomputable section

open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-!
## Arithmetic of the initial labels

We run a pulse on three independent labels (subsequently the label
set will be extended many times). Two labels are vectors of independent
digits, the third is a permutation of lanes. We encode the digit
vectors by one vector of pairs (lead, full) of algebraic integers
using fixed representatives.

See "Input and assigned degree" in the pulse construction. In particular:

* Low and high pulses are built the same way. In the high case we won't
  use the second digit label or the second component.
* We don't store all coefficients of the paper's polynomial, just the
  leading signal and full value at `α`.
-/

namespace Initial

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {q n : ℕ}

variable (l : Fin n) (e : Labels Q.q n)

lemma width_fst : WidthLE (input Q l e).1 (height Q) :=
  (Q.width_repOne _).mono (height_ge Q)

lemma res_snd : Q.res (input Q l e).2 = e.2 l := by
  simp [input]

lemma residual :
    (input Q l e).2 - Q.α * (input Q l e).1 = Q.repOne (Q.res (input Q l e).2) := by
  rw [res_snd]
  exact add_sub_cancel_right _ _

end Initial

namespace Initial

/-!
## The initial tensor before constructing a pulse

Independent labels as in the mirror bound, times one more independent
vector. When applying the birth cost estimates we'll keep track of the
price in three variants:

* the tensor itself;
* with copies of the added vector (`extra`);
* with the reveal from the mirror bound as well.

We also define the toll for such extra copies, a difference of widths.
-/

open Reflection.Mirror

variable {q : ℕ} (p : Params q) (n : ℕ)

variable {n}

lemma extra_empty : extra (q := q) (n := n) ∅ = ⊥ := by
  ext
  simp [extra]

lemma toll_empty : toll p ∅ = 0 := by
  rw [toll, Cell.hull_empty, show (0 : Cell) = ⊥ from rfl, sup_bot_eq, sub_self, mul_zero]

variable (n)

lemma holds_ctrl [Fact q.Prime] : (start p n).center.HoldsOn p.S ctrl := by
  rw [Params.S, Cell.coe_hull]
  exact .convexHull (.insert_zero fun _ hx ↦ .actual fun _ _ h ↦ h.1.1.2 hx)

lemma held_input {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (p : Params Q.q) : Held (start p n).view p.Kin (input Q) := by
  intro i
  rw [Params.Kin, Cell.coe_hull]
  refine .convexHull (.insert_zero fun _ hx ↦ .actual ?_)
  intro e e' h
  have hy : e.1.1 = e'.1.1 := h.1.1.1 hx
  have ha : e.2 = e'.2 := h.1.2 hx
  simp only [input, hy, ha]

open scoped Classical

end Initial

/-!
## Choosing parameters of pulses

We take the parameter `B` in `Params` equal to the promised precision `R`
for each digit. We give the choice `Tuned` and discharge needed numerical
conditions. In fact a fixed exponent/cost bound (independent even of
the field/prime) will suffice in the low-digit and raw high seed conclusions.
-/

open Primes

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {sa : ScaleParams} {s : Scale Q.q sa}

/-- Eventually every digit admits tuned parameters with `B` arbitrarily large. -/
lemma exists_tuned (sa : ScaleParams) (hq : 10 ^ 6 ≤ Q.q) (x : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s, ∃ p : Params Q.q, Tuned Q p d ∧ x ≤ p.B := by
  filter_upwards [Digit.eventually_R_ge (1000 * (Q.q : ℝ) ^ 2),
    Digit.eventually_R_ge (Real.exp Q.q),
    Digit.eventually_R_ge (Real.exp (Initial.height Q)), Digit.eventually_R_ge x,
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (Initial.height Q))]
    with s h₁ h₂ h₃ h₄ h₅ d
  have hq' : (10 : ℝ) ^ 6 ≤ Q.q := by exact_mod_cast hq
  have hR : 100 * (Q.q : ℝ) ≤ d.R := by nlinarith [h₁ d]
  let p : Params Q.q :=
    { k := if d.low then s.m else Q.q
      B := d.R
      q_ge := Q.q_one_lt
      k_ge := by split; exact s.m_ge; exact Q.q_one_lt
      k_pow := by
        split
        · exact ⟨_, s.m_pow⟩
        · exact ⟨1, (pow_one _).symm⟩
      k_le := by
        split
        · next h =>
            rw [d.R_low h]
            exact le_self_pow₀ (by exact_mod_cast s.m_pos) (by decide)
        · linarith
      q_bound := hR
      B_ge := by linarith }
  exact ⟨p,
    { prime_large := hq
      B := rfl
      k := rfl
      input := (Real.le_log_iff_exp_le p.B_pos).mpr (h₃ d)
      input_le := h₅
      prime_le := (Real.le_log_iff_exp_le p.B_pos).mpr (h₂ d)
      secant := h₁ d },
    h₄ d⟩

variable {Q} {p : Params Q.q} {d : Digit s}

namespace Tuned

lemma k_low (h : Tuned Q p d) (hl : d.low) : p.k = s.m :=
  h.k.trans (ite_eq_left hl)

lemma k_high (h : Tuned Q p d) (hl : ¬ d.low) : p.k = Q.q :=
  h.k.trans (ite_eq_right hl)

lemma B_low (h : Tuned Q p d) (hl : d.low) : p.B = (s.m : ℝ) ^ 100 :=
  h.B.trans (d.R_low hl)

lemma raw_size (h : Tuned Q p d) :
    p.B ^ 2000 ≤ (s.m : ℝ) ^ exponent := by
  rw [h.B, show exponent = 100 * 2000 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.R_pos.le d.R_upper _

private lemma raw_width_aux (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ 5 := by
  rw [h.k_high hl]
  calc
    _ ≤ Real.log p.B * Real.log p.B ^ 4 :=
      mul_le_mul_of_nonneg_right h.prime_le (by positivity)
    _ = _ := by rw [← pow_succ', h.B]

lemma raw_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ exponent :=
  (h.raw_width_aux hl).trans (pow_le_pow_right₀ d.one_le_log_R (by decide))

lemma raw_bank_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log s.m ^ exponent := by
  have hlower : 10 ^ 6 ≤ Real.log d.R :=
    le_trans (by exact_mod_cast h.prime_large) (h.B ▸ h.prime_le)
  have hupper : Real.log d.R ≤ 100 * Real.log s.m := by
    convert Real.log_le_log d.R_pos d.R_upper using 1
    all_goals try with_reducible_and_instances rfl
    rw [Real.log_pow]
    norm_num
  have hm : 100 ≤ Real.log s.m := by linarith
  calc
    _ ≤ Real.log d.R ^ 5 := h.raw_width_aux hl
    _ ≤ (Real.log s.m ^ 2) ^ 5 := by
      refine pow_le_pow_left₀ (by linarith) (hupper.trans ?_) _
      rw [sq]
      exact mul_le_mul_of_nonneg_right hm (by linarith)
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)

/-- Clearing the leading multiplier by dividing `β` by `k` copies of `α`:
the excess width linear in `k` fits the low-digit allowance. -/
lemma low_width (h : Tuned Q p d) (hl : d.low) {x : 𝓞 K}
    (hx : WidthLE x (p.k * Real.log p.B ^ 4)) :
    WidthLE (Q.quotPow d.j 1 p.k * x)
      (d.j * Q.c + s.m * Real.log d.R ^ exponent) := by
  refine ((Q.width_quotPow _ _ _).mul hx).mono ?_
  rw [← h.k_low hl, Nat.cast_one, one_mul]
  rw [add_assoc]
  refine add_le_add (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le)) ?_
  -- (k+1)C + k ℓ⁴ ≤ k ℓ^exponent
  have hC := (Initial.height_ge Q).trans h.input
  have hC' : Q.C ≤ Real.log p.B := by linarith [Q.c_pos]
  have hl3 : 3 ≤ Real.log p.B :=
    le_trans (by exact_mod_cast (show 3 ≤ Q.q from le_trans (by decide) h.prime_large)) h.prime_le
  have hl1 : 1 ≤ Real.log p.B := by linarith
  have hk : (1 : ℝ) ≤ p.k := by exact_mod_cast p.k_pos
  calc
    _ ≤ (2 * p.k) * Real.log p.B ^ 4 + p.k * Real.log p.B ^ 4 := by
      have := Q.C_pos
      gcongr
      · linarith
      · exact hC'.trans (le_self_pow₀ hl1 (by decide))
    _ = p.k * (Real.log p.B ^ 4 * 3) := by ring
    _ ≤ p.k * (Real.log p.B ^ 4 * Real.log p.B) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ, ← h.B]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide)) (Nat.cast_nonneg _)

end Tuned

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Realization
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizing a pulse on the initial tensor

Bundle exactly the result of applying the integer pulse construction.
For pricing, pass to the pulse on the leading residues. We'll always
treat prices allowing copies of the second vector label `A` at an
arbitrary finite set `D`. High digits will take `D` empty; low digits
will take a singleton on the positive horizontal axis.

Verify that, with the mirror bound and the pulse saturation theorem,
we obtain both the birth (including the toll for those copies) and the
saturation estimates, for all sufficiently large lane counts.
-/

section
noncomputable section

open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes Birth Filter

variable {K : Type} [Field K]

/-! ## Realization -/

section

variable [NumberField K] (Q : DigitPrime K)

namespace Realization

variable {Q} {n : ℕ} {p : Params Q.q} (r : Realization Q p n)

lemma pulse : Pulse r.setup r.out :=
  ⟨_, r.final, rfl⟩

lemma star_empty : r.star ∅ = r.T.view := by
  rw [star, Initial.extra_empty]
  change r.T.view ⊔ ⊥ = _
  rw [sup_bot_eq]

end Realization

/-- Eventually every digit admits a pulse realization for tuned
parameters, even for every lane count (price estimates not yet requested). -/
theorem realize (hc : Construction) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s,
      ∃ p : Params Q.q, Tuned Q p d ∧ ∀ n, Nonempty (Realization Q p n) := by
  obtain ⟨b, hb⟩ := hc K
  filter_upwards [exists_tuned Q sa hq b] with s hs d
  obtain ⟨p, hp, hpb⟩ := hs d
  refine ⟨p, hp, fun n ↦ ?_⟩
  have hn : Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono hp.input, (Initial.width_snd Q l e).mono hp.input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Initial.start p n) Initial.ctrl (Initial.input Q)
      (Initial.holds_ctrl p n) (Initial.held_input n Q p) hn
  exact ⟨⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩⟩

end

/-!
## Price estimates after realizing a pulse

See "Price of the low residues" and "The mirror estimate after splitting".
We leverage the small total birth error twice:

* the move from H to J and copying the A-vector costs (at least)
  its toll up to the birth error;
* the mirror reveal, over J and even after those copies, has high
  cost by the mirror bound, again allowing for birth error.
-/

open Reflection.Mirror

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_EndpointStable
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rigidity of endpoint tests
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Momentum

theorem ClockSector.stable_core (I : ClockSector) : Stable I.core :=
  ((stableObs_coord _).gt _).and ((stableObs_coord _).lt _)

theorem ClockSector.stable_endpoint (I : ClockSector) : Stable I.Endpoint :=
  stable_clockHoriz_q846.and I.stable_core

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Extract
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.width_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.span_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packet structure of a high seed

Extraction from the last fork. See "Geometry of the last multiplication".
-/

noncomputable section

/-! ## Numerical clock geometry -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

theorem _root_.ec4519_1151_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec4519_1151_1_66 ec4519_1151_1_18) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec4519_1151_1_18) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec4519_1151_1_18) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec4519_1151_1_66 ec4519_1151_1_18 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec4519_1151_1_94 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1151_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80

theorem _root_.ec4519_1151_1_96 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80 ec4519_1151_1_15 ec4519_1151_1_80 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80

theorem _root_.ec4519_1151_1_97 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1151_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80

theorem _root_.ec4519_1151_1_117 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1151_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109

theorem _root_.ec4519_1151_1_118 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1151_1_20 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109

theorem _root_.ec4519_1151_1_121 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109 ec4519_1151_1_20 ec4519_1151_1_109 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109

theorem _root_.ec4519_1151_1_153 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80 ec4519_1151_1_0 ec4519_1151_1_50 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80 ec4519_1151_1_0 ec4519_1151_1_67 ec4519_1151_1_50 ec4519_1151_1_96

theorem _root_.ec4519_1151_1_169 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109 ec4519_1151_1_3 ec4519_1151_1_51 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109 ec4519_1151_1_3 ec4519_1151_1_82 ec4519_1151_1_51 ec4519_1151_1_121

theorem _root_.ec4519_1151_1_189 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1151_1_82 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec4519_1151_1_20 ec4519_1151_1_109 (Nat.add ec4519_1151_1_53 ec4519_1151_1_62) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1151_1_82 (nat_lit 0) (ec4519_1151_1_30 ec4519_1151_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4519_1151_1_116) (ec4519_1151_1_118 ec4519_1151_1_3 ec4519_1151_1_82 ec4519_1151_1_51 ec4519_1151_1_121) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4519_1151_1_116 ec4519_1151_1_53 ec4519_1151_1_62 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4519_1151_1_116 ec4519_1151_1_46 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4519_1151_1_116 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1151_1_22 (nat_lit 0) ec4519_1151_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4519_1151_1_116) (ec4519_1151_1_117 (nat_lit 1) ec4519_1151_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_1151_1_169) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4519_1151_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec4519_1151_1_22) ec4519_1151_1_82 ec4519_1151_1_45 ec4519_1151_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4519_1151_1_116 ec4519_1151_1_22 ec4519_1151_1_36 (nat_lit 10000) (ec4519_1151_1_118 (nat_lit 1) ec4519_1151_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_1151_1_169)) (ec4519_1151_1_117 ec4519_1151_1_3 ec4519_1151_1_82 ec4519_1151_1_51 ec4519_1151_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_1151_1_82 ec4519_1151_1_22 Bool.false (nat_lit 10000) (nat_lit 0) ec4519_1151_1_74)))

set_option maxRecDepth 4000000 in
theorem seedM_lower : 1000 * (q : ℝ) ≤ p.seedM := by
  exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_2 := @Nat.cast Real Real.instNatCast q;
let cse_3 := ec4519_1151_1_55 cse_1 ec4519_1151_1_16;
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_1;
let cse_5 := ec4519_1151_1_38 ec4519_1151_1_64 cse_2;
let cse_6 := ec4519_1151_1_38 ec4519_1151_1_60 cse_2;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_2;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_7;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_3;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_5;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_6;
let cse_12 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) cse_2 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404));
let cse_13 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_1 ec4519_1151_1_16 (@Eq.refl Bool Bool.true)).2;
let cse_14 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_17 cse_9 ec4519_1151_1_86;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4519_1151_1_60 cse_2 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100));
let cse_16 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec4519_1151_1_2 cse_6 cse_12;
let cse_17 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_32 cse_4 cse_14;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec4519_1151_1_19 cse_16;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec4519_1151_1_19 cse_16;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec4519_1151_1_19 cse_16;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec4519_1151_1_19 cse_16;
let cse_22 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_43 ec4519_1151_1_87 cse_17;
let cse_23 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_52 cse_7 cse_22;
let cse_24 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_57 cse_11 cse_23;
let cse_25 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_58 cse_10 cse_24;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec4519_1151_1_19 cse_16 ec4519_1151_1_2 cse_6 cse_12 cse_20;
let cse_27 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_59 ec4519_1151_1_11 cse_25;
let cse_28 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_63 ec4519_1151_1_8 cse_27;
let cse_29 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_69 ec4519_1151_1_7 cse_28;
let cse_30 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_70 ec4519_1151_1_13 cse_29;
let cse_31 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_71 ec4519_1151_1_10 cse_30;
let cse_32 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_72 ec4519_1151_1_12 cse_31;
let cse_33 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_73 ec4519_1151_1_14 cse_32;
let cse_34 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8259504) ec4519_1151_1_75 ec4519_1151_1_9 cse_33;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8259504) ec4519_1151_1_76 cse_34;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8259504) ec4519_1151_1_76 cse_34;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8259504) ec4519_1151_1_76 cse_34;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8259504) ec4519_1151_1_76 cse_34;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8259504) ec4519_1151_1_76 cse_34;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_39;
let cse_41 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_39;
let cse_42 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_39;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_39;
let cse_44 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_39;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_39;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_39;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_39;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_39;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_39;
let cse_50 := cse_47 ec4519_1151_1_9 ec4519_1151_1_129;
let cse_51 := cse_43 ec4519_1151_1_9 ec4519_1151_1_130;
let cse_52 := cse_47 ec4519_1151_1_13 ec4519_1151_1_114;
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1151_1_67 cse_2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec4519_1151_1_15 ec4519_1151_1_80 (Nat.add ec4519_1151_1_56 ec4519_1151_1_65) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1151_1_67 (nat_lit 0) (ec4519_1151_1_26 ec4519_1151_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4519_1151_1_95) (ec4519_1151_1_94 ec4519_1151_1_0 ec4519_1151_1_67 ec4519_1151_1_50 ec4519_1151_1_96) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4519_1151_1_95 ec4519_1151_1_56 ec4519_1151_1_65 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4519_1151_1_95 ec4519_1151_1_39 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4519_1151_1_95 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1151_1_22 (nat_lit 0) ec4519_1151_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4519_1151_1_95) (ec4519_1151_1_97 (nat_lit 1) ec4519_1151_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec4519_1151_1_153) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4519_1151_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4519_1151_1_22) ec4519_1151_1_67 ec4519_1151_1_48 ec4519_1151_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4519_1151_1_95 ec4519_1151_1_22 ec4519_1151_1_33 (nat_lit 2) (ec4519_1151_1_94 (nat_lit 1) ec4519_1151_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec4519_1151_1_153)) (ec4519_1151_1_97 ec4519_1151_1_0 ec4519_1151_1_67 ec4519_1151_1_50 ec4519_1151_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_1151_1_67 ec4519_1151_1_22 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) q (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_ge q p));
let cse_54 := cse_36 ec4519_1151_1_75 ec4519_1151_1_9 cse_33 cse_38;
let cse_55 := cse_35 ec4519_1151_1_75 ec4519_1151_1_9 cse_33 cse_38;
let cse_56 := cse_37 ec4519_1151_1_75 ec4519_1151_1_9 cse_33 cse_38;
let cse_57 := cse_35 ec4519_1151_1_73 ec4519_1151_1_14 cse_32 cse_55;
let cse_58 := cse_35 ec4519_1151_1_72 ec4519_1151_1_12 cse_31 cse_57;
let cse_59 := cse_35 ec4519_1151_1_71 ec4519_1151_1_10 cse_30 cse_58;
let cse_60 := cse_37 ec4519_1151_1_70 ec4519_1151_1_13 cse_29 cse_59;
let cse_61 := cse_35 ec4519_1151_1_70 ec4519_1151_1_13 cse_29 cse_59;
let cse_62 := cse_36 ec4519_1151_1_70 ec4519_1151_1_13 cse_29 cse_59;
let cse_63 := cse_35 ec4519_1151_1_69 ec4519_1151_1_7 cse_28 cse_61;
let cse_64 := cse_35 ec4519_1151_1_63 ec4519_1151_1_8 cse_27 cse_63;
let cse_65 := cse_35 ec4519_1151_1_59 ec4519_1151_1_11 cse_25 cse_64;
let cse_66 := cse_35 ec4519_1151_1_58 cse_10 cse_24 cse_65;
let cse_67 := cse_35 ec4519_1151_1_57 cse_11 cse_23 cse_66;
let cse_68 := cse_35 ec4519_1151_1_52 cse_7 cse_22 cse_67;
let cse_69 := cse_35 ec4519_1151_1_43 ec4519_1151_1_87 cse_17 cse_68;
let cse_70 := cse_37 ec4519_1151_1_32 cse_4 cse_14 cse_69;
let cse_71 := cse_35 ec4519_1151_1_32 cse_4 cse_14 cse_69;
let cse_72 := cse_35 ec4519_1151_1_17 cse_9 ec4519_1151_1_86 cse_71;
let cse_73 := cse_35 ec4519_1151_1_1 ec4519_1151_1_68 ec4519_1151_1_49 cse_72;
let cse_74 := cse_36 ec4519_1151_1_1 ec4519_1151_1_68 ec4519_1151_1_49 cse_72;
@Classical.byContradiction (@LE.le Real Real.instLE cse_5 cse_3) fun (h : Not (@LE.le Real Real.instLE cse_5 cse_3)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8259504) ec4519_1151_1_76 cse_34 (Nat.add ec4519_1151_1_187 ec4519_1151_1_188) (cse_42 ec4519_1151_1_187 ec4519_1151_1_188 Bool.true Bool.true (cse_42 ec4519_1151_1_181 ec4519_1151_1_186 Bool.true Bool.false (cse_42 ec4519_1151_1_162 ec4519_1151_1_168 Bool.true Bool.false (cse_42 ec4519_1151_1_144 ec4519_1151_1_91 Bool.false Bool.true (cse_46 ec4519_1151_1_142 Bool.false (nat_lit 255) (cse_48 cse_11 cse_4 ec4519_1151_1_103 ec4519_1151_1_92 (cse_36 ec4519_1151_1_57 cse_11 cse_23 cse_66) cse_70 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true cse_6 cse_1 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_bound q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec4519_1151_1_19 cse_16 (Nat.add ec4519_1151_1_54 ec4519_1151_1_61) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_6 (nat_lit 0) (ec4519_1151_1_29 ec4519_1151_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_21) (cse_18 ec4519_1151_1_2 cse_6 cse_12 cse_20) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_21 ec4519_1151_1_54 ec4519_1151_1_61 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_21 ec4519_1151_1_41 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_21 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_2 (nat_lit 0) ec4519_1151_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_21) (cse_19 (nat_lit 1) cse_2 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) cse_26) cse_53)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) cse_2) cse_6 ec4519_1151_1_42 ec4519_1151_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_21 cse_2 ec4519_1151_1_31 (nat_lit 100) (cse_18 (nat_lit 1) cse_2 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) cse_26)) (cse_19 ec4519_1151_1_2 cse_6 cse_12 cse_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_6 cse_2 Bool.false (nat_lit 100) (nat_lit 0) cse_15))))))) (cse_46 ec4519_1151_1_83 Bool.true (nat_lit 709749) (cse_40 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1151_1_22 (nat_lit 0) ec4519_1151_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_39) (cse_37 (nat_lit 1) ec4519_1151_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8259504)) cse_73) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_42 ec4519_1151_1_136 ec4519_1151_1_139 Bool.false Bool.false (cse_46 ec4519_1151_1_135 Bool.false (nat_lit 709749) (cse_44 ec4519_1151_1_22 ec4519_1151_1_68 ec4519_1151_1_81 ec4519_1151_1_85 (cse_36 (nat_lit 1) ec4519_1151_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8259504)) cse_73) (cse_37 ec4519_1151_1_1 ec4519_1151_1_68 ec4519_1151_1_49 cse_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_1151_1_68 ec4519_1151_1_22 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_46 ec4519_1151_1_137 Bool.false (nat_lit 255) (cse_44 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) cse_4) cse_9 ec4519_1151_1_100 ec4519_1151_1_88 (cse_47 cse_4 ec4519_1151_1_93 (nat_lit 210) (cse_36 ec4519_1151_1_32 cse_4 cse_14 cse_69)) (cse_37 ec4519_1151_1_17 cse_9 ec4519_1151_1_86 cse_71) cse_13.2.1)))) (cse_42 ec4519_1151_1_180 ec4519_1151_1_182 Bool.false Bool.false (cse_42 ec4519_1151_1_148 ec4519_1151_1_171 Bool.false Bool.false (cse_46 ec4519_1151_1_146 Bool.false (nat_lit 53503) (cse_44 ec4519_1151_1_11 ec4519_1151_1_87 ec4519_1151_1_107 ec4519_1151_1_99 (cse_36 ec4519_1151_1_59 ec4519_1151_1_11 cse_25 cse_64) (cse_37 ec4519_1151_1_43 ec4519_1151_1_87 cse_17 cse_68) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec4519_1151_1_82 Bool.false (nat_lit 10000) (nat_lit 1) ec4519_1151_1_74))) (cse_46 ec4519_1151_1_170 Bool.false (nat_lit 53503) (cse_44 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_1151_1_27 ec4519_1151_1_10) ec4519_1151_1_11 ec4519_1151_1_154 ec4519_1151_1_108 (cse_49 ec4519_1151_1_27 ec4519_1151_1_10 ec4519_1151_1_119 ec4519_1151_1_124 (cse_52 (nat_lit 4) cse_62) (cse_36 ec4519_1151_1_71 ec4519_1151_1_10 cse_30 cse_58)) (cse_37 ec4519_1151_1_59 ec4519_1151_1_11 cse_25 cse_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))))) (cse_42 ec4519_1151_1_173 ec4519_1151_1_175 Bool.false Bool.false (cse_46 ec4519_1151_1_172 Bool.false (nat_lit 255) (cse_44 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_1151_1_21 ec4519_1151_1_12) ec4519_1151_1_8 ec4519_1151_1_155 ec4519_1151_1_110 (cse_49 ec4519_1151_1_21 ec4519_1151_1_12 ec4519_1151_1_120 ec4519_1151_1_125 (cse_52 (nat_lit 2) cse_62) (cse_36 ec4519_1151_1_72 ec4519_1151_1_12 cse_31 cse_57)) (cse_37 ec4519_1151_1_63 ec4519_1151_1_8 cse_27 cse_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_46 ec4519_1151_1_174 Bool.false (nat_lit 255) (cse_45 ec4519_1151_1_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_1151_1_23 ec4519_1151_1_14) ec4519_1151_1_113 ec4519_1151_1_156 (cse_36 ec4519_1151_1_69 ec4519_1151_1_7 cse_28 cse_61) (cse_41 ec4519_1151_1_23 ec4519_1151_1_14 ec4519_1151_1_123 ec4519_1151_1_127 (cse_43 ec4519_1151_1_13 ec4519_1151_1_115 (nat_lit 3) cse_60) (cse_37 ec4519_1151_1_73 ec4519_1151_1_14 cse_32 cse_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))))))) (cse_42 ec4519_1151_1_184 ec4519_1151_1_185 Bool.false Bool.true (cse_42 ec4519_1151_1_177 ec4519_1151_1_179 Bool.false Bool.false (cse_42 ec4519_1151_1_147 ec4519_1151_1_159 Bool.false Bool.false (cse_46 ec4519_1151_1_145 Bool.false (nat_lit 213759) (cse_44 ec4519_1151_1_68 ec4519_1151_1_13 ec4519_1151_1_84 ec4519_1151_1_115 cse_74 cse_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (cse_46 ec4519_1151_1_157 Bool.false (nat_lit 53503) (cse_44 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_1151_1_9) ec4519_1151_1_10 ec4519_1151_1_132 ec4519_1151_1_122 (cse_50 (nat_lit 4) cse_54) (cse_37 ec4519_1151_1_71 ec4519_1151_1_10 cse_30 cse_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))))) (cse_42 ec4519_1151_1_161 ec4519_1151_1_163 Bool.false Bool.false (cse_46 ec4519_1151_1_158 Bool.false (nat_lit 255) (cse_44 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4519_1151_1_9) ec4519_1151_1_12 ec4519_1151_1_134 ec4519_1151_1_126 (cse_50 (nat_lit 2) cse_54) (cse_37 ec4519_1151_1_72 ec4519_1151_1_12 cse_31 cse_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (cse_46 ec4519_1151_1_160 Bool.false (nat_lit 255) (cse_45 ec4519_1151_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec4519_1151_1_9) ec4519_1151_1_128 ec4519_1151_1_133 (cse_36 ec4519_1151_1_73 ec4519_1151_1_14 cse_32 cse_55) (cse_51 (nat_lit 3) cse_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) (@Eq.refl Bool Bool.true)))))) (cse_42 ec4519_1151_1_176 ec4519_1151_1_183 Bool.false Bool.true (cse_42 ec4519_1151_1_152 ec4519_1151_1_140 Bool.false Bool.false (cse_46 ec4519_1151_1_151 Bool.false (nat_lit 834) (cse_48 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4519_1151_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4519_1151_1_9) ec4519_1151_1_90 ec4519_1151_1_131 (cse_47 ec4519_1151_1_68 ec4519_1151_1_84 (nat_lit 594) cse_74) (cse_51 (nat_lit 256) cse_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (cse_46 ec4519_1151_1_138 Bool.false (nat_lit 53503) (cse_48 ec4519_1151_1_87 cse_4 ec4519_1151_1_98 ec4519_1151_1_92 (cse_36 ec4519_1151_1_43 ec4519_1151_1_87 cse_17 cse_68) cse_70 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec4519_1151_1_82 cse_1 cse_0 ec4519_1151_1_189)))) (cse_42 ec4519_1151_1_165 ec4519_1151_1_178 Bool.false Bool.true (cse_46 ec4519_1151_1_164 Bool.false (nat_lit 255) (cse_44 (cse_8 ec4519_1151_1_8) cse_11 ec4519_1151_1_149 ec4519_1151_1_104 (cse_49 cse_7 ec4519_1151_1_8 ec4519_1151_1_101 ec4519_1151_1_111 (cse_36 ec4519_1151_1_52 cse_7 cse_22 cse_67) (cse_36 ec4519_1151_1_63 ec4519_1151_1_8 cse_27 cse_63)) (cse_37 ec4519_1151_1_57 cse_11 cse_23 cse_66) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true cse_6 cse_2 Bool.false (nat_lit 100) (nat_lit 1) cse_15 (@Eq.refl Bool Bool.true)).1 cse_53))) (cse_42 ec4519_1151_1_167 ec4519_1151_1_143 Bool.false Bool.true (cse_46 ec4519_1151_1_166 Bool.false (nat_lit 255) (cse_45 cse_10 (cse_8 ec4519_1151_1_7) ec4519_1151_1_106 ec4519_1151_1_150 (cse_36 ec4519_1151_1_58 cse_10 cse_24 cse_65) (cse_41 cse_7 ec4519_1151_1_7 ec4519_1151_1_102 ec4519_1151_1_112 (cse_37 ec4519_1151_1_52 cse_7 cse_22 cse_67) (cse_37 ec4519_1151_1_69 ec4519_1151_1_7 cse_28 cse_61)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true cse_5 cse_2 Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4519_1151_1_64 cse_2 Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))) (@Eq.refl Bool Bool.true)).1 cse_53))) (cse_46 ec4519_1151_1_141 Bool.true (nat_lit 255) (cse_40 cse_9 cse_10 ec4519_1151_1_89 ec4519_1151_1_105 (cse_36 ec4519_1151_1_17 cse_9 ec4519_1151_1_86 cse_71) (cse_37 ec4519_1151_1_58 cse_10 cse_24 cse_65) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_3 cse_5 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_5 cse_3 h) (cse_13.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1151_1_82 cse_1 ec4519_1151_1_189 cse_0)))))))))) (@Eq.refl Bool Bool.true))

theorem _root_.ec4519_1231_1_51 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec4519_1231_1_33 ec4519_1231_1_11) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec4519_1231_1_11) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec4519_1231_1_11) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec4519_1231_1_33 ec4519_1231_1_11 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec4519_1231_1_77 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1231_1_9 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74

theorem _root_.ec4519_1231_1_79 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1231_1_9 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74

theorem _root_.ec4519_1231_1_80 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74 ec4519_1231_1_9 ec4519_1231_1_74 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74

theorem _root_.ec4519_1231_1_106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74 ec4519_1231_1_3 ec4519_1231_1_26 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74 ec4519_1231_1_3 ec4519_1231_1_62 ec4519_1231_1_26 ec4519_1231_1_80

theorem _root_.ec4519_1231_1_112 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1231_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec4519_1231_1_9 ec4519_1231_1_74 (Nat.add ec4519_1231_1_29 ec4519_1231_1_34) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1231_1_62 (nat_lit 0) (ec4519_1231_1_15 ec4519_1231_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4519_1231_1_78) (ec4519_1231_1_79 ec4519_1231_1_3 ec4519_1231_1_62 ec4519_1231_1_26 ec4519_1231_1_80) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4519_1231_1_78 ec4519_1231_1_29 ec4519_1231_1_34 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4519_1231_1_78 ec4519_1231_1_21 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4519_1231_1_78 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1231_1_16 (nat_lit 0) ec4519_1231_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4519_1231_1_78) (ec4519_1231_1_77 (nat_lit 1) ec4519_1231_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_1231_1_106) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4519_1231_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec4519_1231_1_16) ec4519_1231_1_62 ec4519_1231_1_23 ec4519_1231_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4519_1231_1_78 ec4519_1231_1_16 ec4519_1231_1_20 (nat_lit 10000) (ec4519_1231_1_79 (nat_lit 1) ec4519_1231_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_1231_1_106)) (ec4519_1231_1_77 ec4519_1231_1_3 ec4519_1231_1_62 ec4519_1231_1_26 ec4519_1231_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_1231_1_62 ec4519_1231_1_16 Bool.false (nat_lit 10000) (nat_lit 0) ec4519_1231_1_51)))

set_option maxRecDepth 4000000 in
theorem seedM_le : p.seedM ≤ p.B ^ 2000 := by
  exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_2 := ec4519_1231_1_28 cse_0;
let cse_3 := cse_2 ec4519_1231_1_10;
let cse_4 := cse_2 ec4519_1231_1_13;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_0;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_0;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_3;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_4;
let cse_9 := (cse_5 ec4519_1231_1_13 (@Eq.refl Bool Bool.true)).2;
let cse_10 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8862576) ec4519_1231_1_30 cse_8 ec4519_1231_1_101;
let cse_11 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8862576) ec4519_1231_1_31 cse_6 cse_10;
let cse_12 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8862576) ec4519_1231_1_32 cse_7 cse_11;
let cse_13 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8862576) ec4519_1231_1_35 ec4519_1231_1_65 cse_12;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8862576) ec4519_1231_1_37 cse_13;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8862576) ec4519_1231_1_37 cse_13;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8862576) ec4519_1231_1_37 cse_13;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8862576) ec4519_1231_1_37 cse_13;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8862576) ec4519_1231_1_37 cse_13;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_17;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_17;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_17;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_17;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_17;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_17;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_17;
let cse_26 := cse_15 ec4519_1231_1_35 ec4519_1231_1_65 cse_12 cse_14;
let cse_27 := cse_15 ec4519_1231_1_32 cse_7 cse_11 cse_26;
let cse_28 := cse_16 ec4519_1231_1_31 cse_6 cse_10 cse_27;
let cse_29 := cse_15 ec4519_1231_1_31 cse_6 cse_10 cse_27;
let cse_30 := cse_15 ec4519_1231_1_30 cse_8 ec4519_1231_1_101 cse_29;
let cse_31 := cse_15 ec4519_1231_1_27 ec4519_1231_1_6 ec4519_1231_1_92 cse_30;
let cse_32 := cse_15 ec4519_1231_1_22 ec4519_1231_1_8 ec4519_1231_1_82 cse_31;
let cse_33 := cse_15 ec4519_1231_1_19 ec4519_1231_1_7 ec4519_1231_1_72 cse_32;
let cse_34 := cse_18 ec4519_1231_1_12 ec4519_1231_1_38 ec4519_1231_1_36 cse_33;
let cse_35 := cse_15 ec4519_1231_1_12 ec4519_1231_1_38 ec4519_1231_1_36 cse_33;
let cse_36 := cse_15 ec4519_1231_1_1 ec4519_1231_1_5 ec4519_1231_1_25 cse_35;
@Classical.byContradiction (@LE.le Real Real.instLE cse_3 cse_4) fun (h : Not (@LE.le Real Real.instLE cse_3 cse_4)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8862576) ec4519_1231_1_37 cse_13 (Nat.add ec4519_1231_1_110 ec4519_1231_1_111) (cse_21 ec4519_1231_1_110 ec4519_1231_1_111 Bool.true Bool.false (cse_21 ec4519_1231_1_102 ec4519_1231_1_107 Bool.true Bool.false (cse_21 ec4519_1231_1_93 ec4519_1231_1_48 Bool.true Bool.true (cse_23 ec4519_1231_1_90 Bool.true (nat_lit 31) (cse_22 cse_8 cse_7 ec4519_1231_1_58 ec4519_1231_1_69 (cse_18 ec4519_1231_1_30 cse_8 ec4519_1231_1_101 cse_29) (cse_16 ec4519_1231_1_32 cse_7 cse_11 cse_26) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_4 cse_3 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_3 cse_4 h) (cse_9.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1231_1_62 cse_0 ec4519_1231_1_112 cse_1))))) (cse_23 ec4519_1231_1_45 Bool.true (nat_lit 760749) (cse_22 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1231_1_16 (nat_lit 0) ec4519_1231_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_17) (cse_16 (nat_lit 1) ec4519_1231_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8862576)) cse_36) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_21 ec4519_1231_1_75 ec4519_1231_1_105 Bool.false Bool.false (cse_23 ec4519_1231_1_73 Bool.false (nat_lit 760749) (cse_24 ec4519_1231_1_16 ec4519_1231_1_38 ec4519_1231_1_41 ec4519_1231_1_47 (cse_18 (nat_lit 1) ec4519_1231_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8862576)) cse_36) (cse_16 ec4519_1231_1_12 ec4519_1231_1_38 ec4519_1231_1_36 cse_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_1231_1_38 ec4519_1231_1_16 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_21 ec4519_1231_1_94 ec4519_1231_1_98 Bool.false Bool.false (cse_23 ec4519_1231_1_91 Bool.false (nat_lit 31) (cse_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2000) cse_6) cse_8 ec4519_1231_1_66 ec4519_1231_1_61 (cse_25 cse_6 ec4519_1231_1_64 (nat_lit 2000) (cse_18 ec4519_1231_1_31 cse_6 cse_10 cse_27)) (cse_16 ec4519_1231_1_30 cse_8 ec4519_1231_1_101 cse_29) cse_9.2.1)) (cse_23 ec4519_1231_1_96 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_17 cse_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) cse_6) ec4519_1231_1_68 ec4519_1231_1_67 (cse_18 ec4519_1231_1_32 cse_7 cse_11 cse_26) (cse_19 cse_6 ec4519_1231_1_63 (nat_lit 210) cse_28) (cse_5 ec4519_1231_1_10 (@Eq.refl Bool Bool.true)).2.2.1))))) (cse_21 ec4519_1231_1_109 ec4519_1231_1_108 Bool.false Bool.false (cse_21 ec4519_1231_1_88 ec4519_1231_1_104 Bool.false Bool.false (cse_23 ec4519_1231_1_86 Bool.false (nat_lit 57279) (cse_24 ec4519_1231_1_5 ec4519_1231_1_65 ec4519_1231_1_44 ec4519_1231_1_71 (cse_18 ec4519_1231_1_1 ec4519_1231_1_5 ec4519_1231_1_25 cse_35) (cse_16 ec4519_1231_1_35 ec4519_1231_1_65 cse_12 cse_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec4519_1231_1_62 Bool.false (nat_lit 10000) (nat_lit 1) ec4519_1231_1_51))) (cse_21 ec4519_1231_1_100 ec4519_1231_1_81 Bool.false Bool.false (cse_23 ec4519_1231_1_99 Bool.false (nat_lit 57279) (cse_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_1231_1_14 ec4519_1231_1_8) ec4519_1231_1_5 ec4519_1231_1_83 ec4519_1231_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_17 ec4519_1231_1_14 ec4519_1231_1_8 ec4519_1231_1_54 ec4519_1231_1_55 (cse_25 ec4519_1231_1_7 ec4519_1231_1_49 (nat_lit 4) (cse_18 ec4519_1231_1_19 ec4519_1231_1_7 ec4519_1231_1_72 cse_32)) (cse_18 ec4519_1231_1_22 ec4519_1231_1_8 ec4519_1231_1_82 cse_31)) (cse_16 ec4519_1231_1_1 ec4519_1231_1_5 ec4519_1231_1_25 cse_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_23 ec4519_1231_1_76 Bool.false (nat_lit 229119) (cse_24 ec4519_1231_1_38 ec4519_1231_1_7 ec4519_1231_1_46 ec4519_1231_1_52 cse_34 (cse_16 ec4519_1231_1_19 ec4519_1231_1_7 ec4519_1231_1_72 cse_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (cse_21 ec4519_1231_1_89 ec4519_1231_1_103 Bool.false Bool.false (cse_23 ec4519_1231_1_85 Bool.false (nat_lit 57279) (cse_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_1231_1_6) ec4519_1231_1_8 ec4519_1231_1_59 ec4519_1231_1_53 (cse_25 ec4519_1231_1_6 ec4519_1231_1_56 (nat_lit 4) (cse_18 ec4519_1231_1_27 ec4519_1231_1_6 ec4519_1231_1_92 cse_30)) (cse_16 ec4519_1231_1_22 ec4519_1231_1_8 ec4519_1231_1_82 cse_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (cse_21 ec4519_1231_1_87 ec4519_1231_1_97 Bool.false Bool.false (cse_23 ec4519_1231_1_84 Bool.false (nat_lit 894) (cse_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4519_1231_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4519_1231_1_6) ec4519_1231_1_50 ec4519_1231_1_60 (cse_25 ec4519_1231_1_38 ec4519_1231_1_46 (nat_lit 594) cse_34) (cse_19 ec4519_1231_1_6 ec4519_1231_1_57 (nat_lit 256) (cse_16 ec4519_1231_1_27 ec4519_1231_1_6 ec4519_1231_1_92 cse_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (cse_23 ec4519_1231_1_95 Bool.false (nat_lit 57279) (cse_20 ec4519_1231_1_65 cse_6 ec4519_1231_1_70 ec4519_1231_1_63 (cse_18 ec4519_1231_1_35 ec4519_1231_1_65 cse_12 cse_14) cse_28 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec4519_1231_1_62 cse_0 cse_1 ec4519_1231_1_112))))))) (@Eq.refl Bool Bool.true))

theorem _root_.ec4519_1313_1_45 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec4519_1313_1_33 ec4519_1313_1_13) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec4519_1313_1_13) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec4519_1313_1_13) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec4519_1313_1_33 ec4519_1313_1_13 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec4519_1313_1_80 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76 ec4519_1313_1_12 ec4519_1313_1_76 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76

theorem _root_.ec4519_1313_1_81 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_1313_1_12 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76

theorem _root_.ec4519_1313_1_82 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_1313_1_12 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76

theorem _root_.ec4519_1313_1_112 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76 ec4519_1313_1_2 ec4519_1313_1_26 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76 ec4519_1313_1_2 ec4519_1313_1_58 ec4519_1313_1_26 ec4519_1313_1_80

theorem _root_.ec4519_1313_1_121 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1313_1_58 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec4519_1313_1_12 ec4519_1313_1_76 (Nat.add ec4519_1313_1_29 ec4519_1313_1_34) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1313_1_58 (nat_lit 0) (ec4519_1313_1_15 ec4519_1313_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4519_1313_1_83) (ec4519_1313_1_81 ec4519_1313_1_2 ec4519_1313_1_58 ec4519_1313_1_26 ec4519_1313_1_80) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4519_1313_1_83 ec4519_1313_1_29 ec4519_1313_1_34 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4519_1313_1_83 ec4519_1313_1_23 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4519_1313_1_83 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1313_1_17 (nat_lit 0) ec4519_1313_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4519_1313_1_83) (ec4519_1313_1_82 (nat_lit 1) ec4519_1313_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_1313_1_112) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4519_1313_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec4519_1313_1_17) ec4519_1313_1_58 ec4519_1313_1_25 ec4519_1313_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4519_1313_1_83 ec4519_1313_1_17 ec4519_1313_1_20 (nat_lit 10000) (ec4519_1313_1_81 (nat_lit 1) ec4519_1313_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_1313_1_112)) (ec4519_1313_1_82 ec4519_1313_1_2 ec4519_1313_1_58 ec4519_1313_1_26 ec4519_1313_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_1313_1_58 ec4519_1313_1_17 Bool.false (nat_lit 10000) (nat_lit 0) ec4519_1313_1_45)))

set_option maxRecDepth 4000000 in
theorem seedM_pow_le : p.seedM ^ 10 ≤ p.W := by
  exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_2 := ec4519_1313_1_28 cse_1;
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_1;
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_1;
let cse_5 := cse_2 ec4519_1313_1_9;
let cse_6 := cse_2 ec4519_1313_1_11;
let cse_7 := ec4519_1313_1_28 cse_5 ec4519_1313_1_10;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_5;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_6;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_7;
let cse_11 := (cse_3 ec4519_1313_1_11 (@Eq.refl Bool Bool.true)).2;
let cse_12 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) ec4519_1313_1_31 cse_9 ec4519_1313_1_111;
let cse_13 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) ec4519_1313_1_32 cse_4 cse_12;
let cse_14 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) ec4519_1313_1_35 cse_10 cse_13;
let cse_15 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7292368) ec4519_1313_1_36 cse_8 cse_14;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7292368) ec4519_1313_1_38 cse_15;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7292368) ec4519_1313_1_38 cse_15;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7292368) ec4519_1313_1_38 cse_15;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7292368) ec4519_1313_1_38 cse_15;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7292368) ec4519_1313_1_38 cse_15;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_16;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_16;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_16;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_16;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_16;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_16;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_16;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_16;
let cse_29 := cse_17 ec4519_1313_1_36 cse_8 cse_14 cse_19;
let cse_30 := cse_17 ec4519_1313_1_35 cse_10 cse_13 cse_29;
let cse_31 := cse_17 ec4519_1313_1_32 cse_4 cse_12 cse_30;
let cse_32 := cse_18 ec4519_1313_1_32 cse_4 cse_12 cse_30;
let cse_33 := cse_17 ec4519_1313_1_31 cse_9 ec4519_1313_1_111 cse_31;
let cse_34 := cse_17 ec4519_1313_1_30 ec4519_1313_1_7 ec4519_1313_1_109 cse_33;
let cse_35 := cse_17 ec4519_1313_1_27 ec4519_1313_1_6 ec4519_1313_1_108 cse_34;
let cse_36 := cse_17 ec4519_1313_1_22 ec4519_1313_1_5 ec4519_1313_1_105 cse_35;
let cse_37 := cse_17 ec4519_1313_1_21 ec4519_1313_1_8 ec4519_1313_1_95 cse_36;
let cse_38 := cse_17 ec4519_1313_1_14 ec4519_1313_1_37 ec4519_1313_1_77 cse_37;
let cse_39 := cse_20 ec4519_1313_1_14 ec4519_1313_1_37 ec4519_1313_1_77 cse_37;
let cse_40 := cse_17 ec4519_1313_1_3 ec4519_1313_1_17 ec4519_1313_1_70 cse_38;
@Classical.byContradiction (@LE.le Real Real.instLE cse_7 cse_6) fun (h : Not (@LE.le Real Real.instLE cse_7 cse_6)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 7292368) ec4519_1313_1_38 cse_15 (Nat.add ec4519_1313_1_119 ec4519_1313_1_120) (cse_23 ec4519_1313_1_119 ec4519_1313_1_120 Bool.true Bool.false (cse_23 ec4519_1313_1_114 ec4519_1313_1_118 Bool.true Bool.false (cse_23 ec4519_1313_1_99 ec4519_1313_1_103 Bool.true Bool.true (cse_25 ec4519_1313_1_96 Bool.true (nat_lit 15) (cse_28 cse_9 cse_10 ec4519_1313_1_65 ec4519_1313_1_72 (cse_20 ec4519_1313_1_31 cse_9 ec4519_1313_1_111 cse_31) (cse_18 ec4519_1313_1_35 cse_10 cse_13 cse_29) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_6 cse_7 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_7 cse_6 h) (cse_11.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1313_1_58 cse_1 ec4519_1313_1_121 cse_0))))) (cse_23 ec4519_1313_1_52 ec4519_1313_1_85 Bool.true Bool.false (cse_25 ec4519_1313_1_48 Bool.true (nat_lit 616249) (cse_28 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_1313_1_17 (nat_lit 0) ec4519_1313_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_16) (cse_18 ec4519_1313_1_3 ec4519_1313_1_17 ec4519_1313_1_70 cse_38) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (cse_25 ec4519_1313_1_78 Bool.false (nat_lit 616249) (cse_24 ec4519_1313_1_17 ec4519_1313_1_37 ec4519_1313_1_43 ec4519_1313_1_47 (cse_20 ec4519_1313_1_3 ec4519_1313_1_17 ec4519_1313_1_70 cse_38) (cse_18 ec4519_1313_1_14 ec4519_1313_1_37 ec4519_1313_1_77 cse_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_1313_1_37 ec4519_1313_1_17 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))))) (cse_23 ec4519_1313_1_98 ec4519_1313_1_115 Bool.false Bool.false (cse_25 ec4519_1313_1_97 Bool.false (nat_lit 15) (cse_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) cse_4) cse_9 ec4519_1313_1_71 ec4519_1313_1_64 (cse_27 cse_4 ec4519_1313_1_66 (nat_lit 5000) (cse_20 ec4519_1313_1_32 cse_4 cse_12 cse_30)) (cse_18 ec4519_1313_1_31 cse_9 ec4519_1313_1_111 cse_31) cse_11.2.1)) (cse_23 ec4519_1313_1_104 ec4519_1313_1_102 Bool.false Bool.false (cse_25 ec4519_1313_1_101 Bool.false (nat_lit 15) (cse_22 cse_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) cse_8) ec4519_1313_1_69 ec4519_1313_1_75 (cse_20 ec4519_1313_1_35 cse_10 cse_13 cse_29) (cse_26 cse_8 ec4519_1313_1_74 (nat_lit 10) (cse_18 ec4519_1313_1_36 cse_8 cse_14 cse_19)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_5 ec4519_1313_1_10 (@Eq.refl Bool Bool.true)).2.2.1)) (cse_25 ec4519_1313_1_100 Bool.false (nat_lit 159) (cse_22 cse_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) cse_4) ec4519_1313_1_73 ec4519_1313_1_68 (cse_20 ec4519_1313_1_36 cse_8 cse_14 cse_19) (cse_26 cse_4 ec4519_1313_1_67 (nat_lit 210) cse_32) (cse_3 ec4519_1313_1_9 (@Eq.refl Bool Bool.true)).2.2.1))))) (cse_23 ec4519_1313_1_117 ec4519_1313_1_116 Bool.false Bool.false (cse_23 ec4519_1313_1_84 ec4519_1313_1_113 Bool.false Bool.false (cse_25 ec4519_1313_1_79 Bool.false (nat_lit 46399) (cse_24 ec4519_1313_1_8 ec4519_1313_1_61 ec4519_1313_1_49 ec4519_1313_1_42 (cse_20 ec4519_1313_1_21 ec4519_1313_1_8 ec4519_1313_1_95 cse_36) (cse_18 (nat_lit 1) ec4519_1313_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7292368)) cse_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec4519_1313_1_58 Bool.false (nat_lit 10000) (nat_lit 1) ec4519_1313_1_45))) (cse_23 ec4519_1313_1_107 ec4519_1313_1_87 Bool.false Bool.false (cse_25 ec4519_1313_1_106 Bool.false (nat_lit 46399) (cse_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_1313_1_16 ec4519_1313_1_6) ec4519_1313_1_8 ec4519_1313_1_91 ec4519_1313_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_16 ec4519_1313_1_16 ec4519_1313_1_6 ec4519_1313_1_56 ec4519_1313_1_57 (cse_27 ec4519_1313_1_5 ec4519_1313_1_53 (nat_lit 4) (cse_20 ec4519_1313_1_22 ec4519_1313_1_5 ec4519_1313_1_105 cse_35)) (cse_20 ec4519_1313_1_27 ec4519_1313_1_6 ec4519_1313_1_108 cse_34)) (cse_18 ec4519_1313_1_21 ec4519_1313_1_8 ec4519_1313_1_95 cse_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_25 ec4519_1313_1_86 Bool.false (nat_lit 185599) (cse_24 ec4519_1313_1_37 ec4519_1313_1_5 ec4519_1313_1_46 ec4519_1313_1_54 cse_39 (cse_18 ec4519_1313_1_22 ec4519_1313_1_5 ec4519_1313_1_105 cse_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (cse_23 ec4519_1313_1_94 ec4519_1313_1_110 Bool.false Bool.false (cse_25 ec4519_1313_1_93 Bool.false (nat_lit 46399) (cse_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_1313_1_7) ec4519_1313_1_6 ec4519_1313_1_62 ec4519_1313_1_55 (cse_27 ec4519_1313_1_7 ec4519_1313_1_60 (nat_lit 4) (cse_20 ec4519_1313_1_30 ec4519_1313_1_7 ec4519_1313_1_109 cse_33)) (cse_18 ec4519_1313_1_27 ec4519_1313_1_6 ec4519_1313_1_108 cse_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (cse_23 ec4519_1313_1_92 ec4519_1313_1_89 Bool.false Bool.false (cse_25 ec4519_1313_1_90 Bool.false (nat_lit 724) (cse_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4519_1313_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4519_1313_1_7) ec4519_1313_1_51 ec4519_1313_1_63 (cse_27 ec4519_1313_1_37 ec4519_1313_1_46 (nat_lit 594) cse_39) (cse_26 ec4519_1313_1_7 ec4519_1313_1_59 (nat_lit 256) (cse_18 ec4519_1313_1_30 ec4519_1313_1_7 ec4519_1313_1_109 cse_33)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (cse_25 ec4519_1313_1_88 Bool.false (nat_lit 46399) (cse_21 ec4519_1313_1_61 cse_4 ec4519_1313_1_41 ec4519_1313_1_67 (cse_20 (nat_lit 1) ec4519_1313_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7292368)) cse_40) cse_32 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec4519_1313_1_58 cse_1 cse_0 ec4519_1313_1_121))))))) (@Eq.refl Bool Bool.true))

variable {p}

namespace Bin

theorem reg.clockSector_iff {i : p.Bin} (hi : i.reg) {P : Plane} :
    hi.clockSector.interior P ↔ P ∈ i.sector :=
  hi.sector_iff.symm

theorem _root_.ec4519_2161_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec4519_2161_1_35 ec4519_2161_1_11) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec4519_2161_1_11) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec4519_2161_1_11) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec4519_2161_1_35 ec4519_2161_1_11 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec4519_2161_1_77 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_2161_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74

theorem _root_.ec4519_2161_1_78 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_2161_1_13 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74

theorem _root_.ec4519_2161_1_80 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74 ec4519_2161_1_13 ec4519_2161_1_74 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74

theorem _root_.ec4519_2161_1_106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74 ec4519_2161_1_3 ec4519_2161_1_27 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74 ec4519_2161_1_3 ec4519_2161_1_62 ec4519_2161_1_27 ec4519_2161_1_80

theorem _root_.ec4519_2161_1_112 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_2161_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec4519_2161_1_13 ec4519_2161_1_74 (Nat.add ec4519_2161_1_28 ec4519_2161_1_33) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_2161_1_62 (nat_lit 0) (ec4519_2161_1_14 ec4519_2161_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4519_2161_1_79) (ec4519_2161_1_78 ec4519_2161_1_3 ec4519_2161_1_62 ec4519_2161_1_27 ec4519_2161_1_80) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4519_2161_1_79 ec4519_2161_1_28 ec4519_2161_1_33 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4519_2161_1_79 ec4519_2161_1_23 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4519_2161_1_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_2161_1_15 (nat_lit 0) ec4519_2161_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4519_2161_1_79) (ec4519_2161_1_77 (nat_lit 1) ec4519_2161_1_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_2161_1_106) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4519_2161_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec4519_2161_1_15) ec4519_2161_1_62 ec4519_2161_1_21 ec4519_2161_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4519_2161_1_79 ec4519_2161_1_15 ec4519_2161_1_18 (nat_lit 10000) (ec4519_2161_1_78 (nat_lit 1) ec4519_2161_1_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_2161_1_106)) (ec4519_2161_1_77 ec4519_2161_1_3 ec4519_2161_1_62 ec4519_2161_1_27 ec4519_2161_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_2161_1_62 ec4519_2161_1_15 Bool.false (nat_lit 10000) (nat_lit 0) ec4519_2161_1_50)))

set_option maxRecDepth 4000000 in
theorem reg.seedBound {i : p.Bin} (hi : i.reg) :
    hi.clockSector.MBound p.seedM := by
  have hU : p.U ≤ p.seedM := by exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_1 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_2 := ec4519_2161_1_29 cse_1;
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_1;
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_1;
let cse_5 := cse_2 ec4519_2161_1_12;
let cse_6 := cse_2 ec4519_2161_1_9;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_5;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_6;
let cse_9 := (cse_4 ec4519_2161_1_9 (@Eq.refl Bool Bool.true)).2;
let cse_10 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51472) ec4519_2161_1_30 cse_8 ec4519_2161_1_101;
let cse_11 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51472) ec4519_2161_1_31 cse_3 cse_10;
let cse_12 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51472) ec4519_2161_1_32 cse_7 cse_11;
let cse_13 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 51472) ec4519_2161_1_34 ec4519_2161_1_65 cse_12;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 51472) ec4519_2161_1_38 cse_13;
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 51472) ec4519_2161_1_38 cse_13;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 51472) ec4519_2161_1_38 cse_13;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 51472) ec4519_2161_1_38 cse_13;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 51472) ec4519_2161_1_38 cse_13;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_14;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_14;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_14;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_14;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_14;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_14;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_14;
let cse_26 := cse_18 ec4519_2161_1_34 ec4519_2161_1_65 cse_12 cse_15;
let cse_27 := cse_18 ec4519_2161_1_32 cse_7 cse_11 cse_26;
let cse_28 := cse_16 ec4519_2161_1_31 cse_3 cse_10 cse_27;
let cse_29 := cse_18 ec4519_2161_1_31 cse_3 cse_10 cse_27;
let cse_30 := cse_18 ec4519_2161_1_30 cse_8 ec4519_2161_1_101 cse_29;
let cse_31 := cse_18 ec4519_2161_1_26 ec4519_2161_1_6 ec4519_2161_1_92 cse_30;
let cse_32 := cse_18 ec4519_2161_1_24 ec4519_2161_1_5 ec4519_2161_1_82 cse_31;
let cse_33 := cse_18 ec4519_2161_1_20 ec4519_2161_1_8 ec4519_2161_1_72 cse_32;
let cse_34 := cse_17 ec4519_2161_1_10 ec4519_2161_1_37 ec4519_2161_1_36 cse_33;
let cse_35 := cse_18 ec4519_2161_1_10 ec4519_2161_1_37 ec4519_2161_1_36 cse_33;
let cse_36 := cse_18 ec4519_2161_1_1 ec4519_2161_1_7 ec4519_2161_1_25 cse_35;
@Classical.byContradiction (@LE.le Real Real.instLE cse_5 cse_6) fun (h : Not (@LE.le Real Real.instLE cse_5 cse_6)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 51472) ec4519_2161_1_38 cse_13 (Nat.add ec4519_2161_1_110 ec4519_2161_1_111) (cse_23 ec4519_2161_1_110 ec4519_2161_1_111 Bool.true Bool.false (cse_23 ec4519_2161_1_102 ec4519_2161_1_107 Bool.true Bool.false (cse_23 ec4519_2161_1_94 ec4519_2161_1_48 Bool.true Bool.true (cse_25 ec4519_2161_1_90 Bool.true (nat_lit 3) (cse_24 cse_8 cse_7 ec4519_2161_1_61 ec4519_2161_1_69 (cse_17 ec4519_2161_1_30 cse_8 ec4519_2161_1_101 cse_29) (cse_16 ec4519_2161_1_32 cse_7 cse_11 cse_26) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_6 cse_5 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe cse_5 cse_6 h) (cse_9.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_2161_1_62 cse_1 ec4519_2161_1_112 cse_0))))) (cse_25 ec4519_2161_1_44 Bool.true (nat_lit 4249) (cse_24 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_2161_1_15 (nat_lit 0) ec4519_2161_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_14) (cse_16 (nat_lit 1) ec4519_2161_1_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51472)) cse_36) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_23 ec4519_2161_1_75 ec4519_2161_1_105 Bool.false Bool.false (cse_25 ec4519_2161_1_73 Bool.false (nat_lit 4249) (cse_19 ec4519_2161_1_15 ec4519_2161_1_37 ec4519_2161_1_41 ec4519_2161_1_46 (cse_17 (nat_lit 1) ec4519_2161_1_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 51472)) cse_36) (cse_16 ec4519_2161_1_10 ec4519_2161_1_37 ec4519_2161_1_36 cse_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_2161_1_37 ec4519_2161_1_15 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_23 ec4519_2161_1_93 ec4519_2161_1_97 Bool.false Bool.false (cse_25 ec4519_2161_1_91 Bool.false (nat_lit 3) (cse_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 210) cse_3) cse_8 ec4519_2161_1_68 ec4519_2161_1_58 (cse_22 cse_3 ec4519_2161_1_64 (nat_lit 210) (cse_17 ec4519_2161_1_31 cse_3 cse_10 cse_27)) (cse_16 ec4519_2161_1_30 cse_8 ec4519_2161_1_101 cse_29) cse_9.2.1)) (cse_25 ec4519_2161_1_96 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_14 cse_7 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) cse_3) ec4519_2161_1_66 ec4519_2161_1_67 (cse_17 ec4519_2161_1_32 cse_7 cse_11 cse_26) (cse_21 cse_3 ec4519_2161_1_63 (nat_lit 130) cse_28) (cse_4 ec4519_2161_1_12 (@Eq.refl Bool Bool.true)).2.2.1))))) (cse_23 ec4519_2161_1_109 ec4519_2161_1_108 Bool.false Bool.false (cse_23 ec4519_2161_1_89 ec4519_2161_1_104 Bool.false Bool.false (cse_25 ec4519_2161_1_86 Bool.false (nat_lit 319) (cse_19 ec4519_2161_1_7 ec4519_2161_1_65 ec4519_2161_1_45 ec4519_2161_1_71 (cse_17 ec4519_2161_1_1 ec4519_2161_1_7 ec4519_2161_1_25 cse_35) (cse_16 ec4519_2161_1_34 ec4519_2161_1_65 cse_12 cse_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec4519_2161_1_62 Bool.false (nat_lit 10000) (nat_lit 1) ec4519_2161_1_50))) (cse_23 ec4519_2161_1_100 ec4519_2161_1_81 Bool.false Bool.false (cse_25 ec4519_2161_1_99 Bool.false (nat_lit 319) (cse_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_2161_1_17 ec4519_2161_1_5) ec4519_2161_1_7 ec4519_2161_1_83 ec4519_2161_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_14 ec4519_2161_1_17 ec4519_2161_1_5 ec4519_2161_1_53 ec4519_2161_1_55 (cse_22 ec4519_2161_1_8 ec4519_2161_1_52 (nat_lit 4) (cse_17 ec4519_2161_1_20 ec4519_2161_1_8 ec4519_2161_1_72 cse_32)) (cse_17 ec4519_2161_1_24 ec4519_2161_1_5 ec4519_2161_1_82 cse_31)) (cse_16 ec4519_2161_1_1 ec4519_2161_1_7 ec4519_2161_1_25 cse_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_25 ec4519_2161_1_76 Bool.false (nat_lit 1279) (cse_19 ec4519_2161_1_37 ec4519_2161_1_8 ec4519_2161_1_47 ec4519_2161_1_49 cse_34 (cse_16 ec4519_2161_1_20 ec4519_2161_1_8 ec4519_2161_1_72 cse_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (cse_23 ec4519_2161_1_88 ec4519_2161_1_103 Bool.false Bool.false (cse_25 ec4519_2161_1_85 Bool.false (nat_lit 319) (cse_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_2161_1_6) ec4519_2161_1_5 ec4519_2161_1_59 ec4519_2161_1_54 (cse_22 ec4519_2161_1_6 ec4519_2161_1_56 (nat_lit 4) (cse_17 ec4519_2161_1_26 ec4519_2161_1_6 ec4519_2161_1_92 cse_30)) (cse_16 ec4519_2161_1_24 ec4519_2161_1_5 ec4519_2161_1_82 cse_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (cse_23 ec4519_2161_1_87 ec4519_2161_1_98 Bool.false Bool.false (cse_25 ec4519_2161_1_84 Bool.false (nat_lit 4) (cse_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4519_2161_1_37) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4519_2161_1_6) ec4519_2161_1_51 ec4519_2161_1_60 (cse_22 ec4519_2161_1_37 ec4519_2161_1_47 (nat_lit 594) cse_34) (cse_21 ec4519_2161_1_6 ec4519_2161_1_57 (nat_lit 256) (cse_16 ec4519_2161_1_26 ec4519_2161_1_6 ec4519_2161_1_92 cse_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (cse_25 ec4519_2161_1_95 Bool.false (nat_lit 319) (cse_20 ec4519_2161_1_65 cse_3 ec4519_2161_1_70 ec4519_2161_1_63 (cse_17 ec4519_2161_1_34 ec4519_2161_1_65 cse_12 cse_15) cse_28 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec4519_2161_1_62 cse_1 cse_0 ec4519_2161_1_112))))))) (@Eq.refl Bool Bool.true))
  exact ⟨(neg_le_neg hU).trans hi.neg_U_le_lo, hi.hi_le_U.trans hU⟩

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

/-! ## Packet certificates -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}

namespace Extract

theorem overlap (P : Plane) :
    Nat.card {a : Keys p // (sector a).interior P} ≤ 2 := by
  let f (a : {a : Keys p // (sector a).interior P}) := a.val.1
  have inj : Function.Injective f := by
    rintro ⟨⟨b, i, hi⟩, hiP⟩ ⟨⟨c, j, hj⟩, hjP⟩ h
    refine Subtype.ext (Prod.ext h (Subtype.ext ?_))
    exact Params.Bin.eq_of_sector (hi.clockSector_iff.mp hiP) (hj.clockSector_iff.mp hjP)
  simpa using Nat.card_le_card_of_injective f inj

theorem _root_.ec4519_4562_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec4519_4562_1_48 ec4519_4562_1_14) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec4519_4562_1_14) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec4519_4562_1_14) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec4519_4562_1_48 ec4519_4562_1_14 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec4519_4562_1_96 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87 ec4519_4562_1_16 ec4519_4562_1_87 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87

theorem _root_.ec4519_4562_1_100 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_4562_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87

theorem _root_.ec4519_4562_1_101 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_4562_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87

theorem _root_.ec4519_4562_1_137 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87 ec4519_4562_1_0 ec4519_4562_1_38 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87 ec4519_4562_1_0 ec4519_4562_1_64 ec4519_4562_1_38 ec4519_4562_1_96

theorem _root_.ec4519_4562_1_151 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_4562_1_64 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec4519_4562_1_16 ec4519_4562_1_87 (Nat.add ec4519_4562_1_41 ec4519_4562_1_46) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_4562_1_64 (nat_lit 0) (ec4519_4562_1_22 ec4519_4562_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4519_4562_1_99) (ec4519_4562_1_101 ec4519_4562_1_0 ec4519_4562_1_64 ec4519_4562_1_38 ec4519_4562_1_96) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4519_4562_1_99 ec4519_4562_1_41 ec4519_4562_1_46 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4519_4562_1_99 ec4519_4562_1_34 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4519_4562_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_4562_1_18 (nat_lit 0) ec4519_4562_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4519_4562_1_99) (ec4519_4562_1_100 (nat_lit 1) ec4519_4562_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_4562_1_137) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4519_4562_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec4519_4562_1_18) ec4519_4562_1_64 ec4519_4562_1_35 ec4519_4562_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4519_4562_1_99 ec4519_4562_1_18 ec4519_4562_1_27 (nat_lit 10000) (ec4519_4562_1_101 (nat_lit 1) ec4519_4562_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_4562_1_137)) (ec4519_4562_1_100 ec4519_4562_1_0 ec4519_4562_1_64 ec4519_4562_1_38 ec4519_4562_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_4562_1_64 ec4519_4562_1_18 Bool.false (nat_lit 10000) (nat_lit 0) ec4519_4562_1_55)))

theorem _root_.ec4519_4721_1_57 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec4519_4721_1_49 ec4519_4721_1_12) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec4519_4721_1_12) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec4519_4721_1_12) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec4519_4721_1_49 ec4519_4721_1_12 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

theorem _root_.ec4519_4721_1_90 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4519_4721_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82

theorem _root_.ec4519_4721_1_93 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82 ec4519_4721_1_18 ec4519_4721_1_82 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82

theorem _root_.ec4519_4721_1_94 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4519_4721_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82

theorem _root_.ec4519_4721_1_153 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82 ec4519_4721_1_6 ec4519_4721_1_39 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82 ec4519_4721_1_6 ec4519_4721_1_61 ec4519_4721_1_39 ec4519_4721_1_93

theorem _root_.ec4519_4721_1_180 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_4721_1_61 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec4519_4721_1_18 ec4519_4721_1_82 (Nat.add ec4519_4721_1_43 ec4519_4721_1_47) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_4721_1_61 (nat_lit 0) (ec4519_4721_1_24 ec4519_4721_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4519_4721_1_91) (ec4519_4721_1_90 ec4519_4721_1_6 ec4519_4721_1_61 ec4519_4721_1_39 ec4519_4721_1_93) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4519_4721_1_91 ec4519_4721_1_43 ec4519_4721_1_47 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4519_4721_1_91 ec4519_4721_1_36 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4519_4721_1_91 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_4721_1_23 (nat_lit 0) ec4519_4721_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4519_4721_1_91) (ec4519_4721_1_94 (nat_lit 1) ec4519_4721_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_4721_1_153) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4519_4721_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec4519_4721_1_23) ec4519_4721_1_61 ec4519_4721_1_37 ec4519_4721_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4519_4721_1_91 ec4519_4721_1_23 ec4519_4721_1_28 (nat_lit 10000) (ec4519_4721_1_90 (nat_lit 1) ec4519_4721_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec4519_4721_1_153)) (ec4519_4721_1_94 ec4519_4721_1_6 ec4519_4721_1_61 ec4519_4721_1_39 ec4519_4721_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_4721_1_61 ec4519_4721_1_23 Bool.false (nat_lit 10000) (nat_lit 0) ec4519_4721_1_57)))

set_option maxRecDepth 4000000 in
open scoped Classical in
theorem card_le (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    Fintype.card (Keys p) ≤ m ^ C ∧ Fintype.card (Bool × Triples p) ≤ m ^ C := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  constructor
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow m C;
let cse_2 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_3 := ec4519_4562_1_40 cse_2;
let cse_4 := ec4519_4562_1_40 (ec4519_4562_1_3 m) C;
let cse_5 := cse_3 ec4519_4562_1_17;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_2;
let cse_7 := cse_3 ec4519_4562_1_11;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_2;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_4;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_5;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_7;
let cse_12 := @Fintype.card (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin q p);
let cse_13 := ec4519_4562_1_3 cse_12;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec4519_4562_1_13 cse_12;
let cse_15 := (cse_8 ec4519_4562_1_11 (@Eq.refl Bool Bool.true)).2;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_13;
let cse_17 := @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) m C;
let cse_18 := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec4519_4562_1_13 cse_12;
let cse_19 := ec4519_4562_1_3 cse_17;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4519_4562_1_29 cse_13 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec4519_4562_1_13);
let cse_21 := ec4519_4562_1_3 cse_18;
let cse_22 := @HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec4519_4562_1_29 cse_13;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_19;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_21;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_22;
let cse_26 := cse_15.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_4562_1_64 cse_2 ec4519_4562_1_151 cse_0);
let cse_27 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_28 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_6 cse_23 ec4519_4562_1_39;
let cse_29 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec4519_4562_1_2 cse_13 cse_27;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec4519_4562_1_15 cse_29;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4519_4562_1_15 cse_29;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec4519_4562_1_15 cse_29;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec4519_4562_1_15 cse_29;
let cse_34 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_12 cse_24 cse_28;
let cse_35 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_26 cse_25 cse_34;
let cse_36 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_30 ec4519_4562_1_49 cse_35;
let cse_37 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_37 ec4519_4562_1_10 cse_36;
let cse_38 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_42 ec4519_4562_1_7 cse_37;
let cse_39 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_43 ec4519_4562_1_8 cse_38;
let cse_40 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_44 ec4519_4562_1_9 cse_39;
let cse_41 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_45 cse_11 cse_40;
let cse_42 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec4519_4562_1_15 cse_29 ec4519_4562_1_2 cse_13 cse_27 cse_30;
let cse_43 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_50 cse_6 cse_41;
let cse_44 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_51 cse_9 cse_43;
let cse_45 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_52 cse_10 cse_44;
let cse_46 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_53 ec4519_4562_1_68 cse_45;
let cse_47 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16081584) ec4519_4562_1_54 cse_16 cse_46;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16081584) ec4519_4562_1_56 cse_47;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16081584) ec4519_4562_1_56 cse_47;
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16081584) ec4519_4562_1_56 cse_47;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16081584) ec4519_4562_1_56 cse_47;
let cse_52 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16081584) ec4519_4562_1_56 cse_47;
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_51;
let cse_54 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_51;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_51;
let cse_56 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_51;
let cse_57 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_51;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_51;
let cse_59 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_51;
let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_51;
let cse_61 := cse_49 ec4519_4562_1_54 cse_16 cse_46 cse_50;
let cse_62 := cse_49 ec4519_4562_1_53 ec4519_4562_1_68 cse_45 cse_61;
let cse_63 := cse_49 ec4519_4562_1_52 cse_10 cse_44 cse_62;
let cse_64 := cse_49 ec4519_4562_1_51 cse_9 cse_43 cse_63;
let cse_65 := cse_52 ec4519_4562_1_50 cse_6 cse_41 cse_64;
let cse_66 := cse_49 ec4519_4562_1_50 cse_6 cse_41 cse_64;
let cse_67 := cse_49 ec4519_4562_1_45 cse_11 cse_40 cse_66;
let cse_68 := cse_49 ec4519_4562_1_44 ec4519_4562_1_9 cse_39 cse_67;
let cse_69 := cse_49 ec4519_4562_1_43 ec4519_4562_1_8 cse_38 cse_68;
let cse_70 := cse_49 ec4519_4562_1_42 ec4519_4562_1_7 cse_37 cse_69;
let cse_71 := cse_52 ec4519_4562_1_42 ec4519_4562_1_7 cse_37 cse_69;
let cse_72 := cse_49 ec4519_4562_1_37 ec4519_4562_1_10 cse_36 cse_70;
let cse_73 := cse_48 ec4519_4562_1_30 ec4519_4562_1_49 cse_35 cse_72;
let cse_74 := cse_49 ec4519_4562_1_30 ec4519_4562_1_49 cse_35 cse_72;
let cse_75 := cse_49 ec4519_4562_1_26 cse_25 cse_34 cse_74;
let cse_76 := cse_49 ec4519_4562_1_12 cse_24 cse_28 cse_75;
let cse_77 := cse_49 ec4519_4562_1_6 cse_23 ec4519_4562_1_39 cse_76;
@Classical.byContradiction (@LE.le Nat (@Preorder.toLE Nat Nat.instPreorder) cse_18 cse_17) fun (h : Not (@LE.le Nat (@Preorder.toLE Nat Nat.instPreorder) cse_18 cse_17)) ↦
  let cse_0_1 := (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe cse_18 cse_17 h).1;
  let cse_1_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec4519_4562_1_15 cse_29 (Nat.add ec4519_4562_1_32 ec4519_4562_1_47) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_13 (nat_lit 0) (ec4519_4562_1_19 ec4519_4562_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_31) (cse_32 ec4519_4562_1_2 cse_13 cse_27 cse_30) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_31 ec4519_4562_1_32 ec4519_4562_1_47 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_31 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_22 (nat_lit 0) ec4519_4562_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_31) (cse_33 (nat_lit 1) cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_42) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_21 cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_19 cse_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules cse_17).1 cse_0_1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe cse_21 cse_22 cse_14))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_31 cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_13) ec4519_4562_1_24 ec4519_4562_1_36 (cse_32 (nat_lit 1) cse_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_31 cse_13 ec4519_4562_1_31 (nat_lit 2) (cse_33 ec4519_4562_1_2 cse_13 cse_27 cse_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_22 cse_13 Bool.false (nat_lit 2) (nat_lit 0) cse_20)));
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 16081584) ec4519_4562_1_56 cse_47 (Nat.add ec4519_4562_1_149 ec4519_4562_1_150) (cse_57 ec4519_4562_1_149 ec4519_4562_1_150 Bool.true Bool.true (cse_57 ec4519_4562_1_145 ec4519_4562_1_146 Bool.true Bool.false (cse_57 ec4519_4562_1_136 ec4519_4562_1_140 Bool.true Bool.false (cse_57 ec4519_4562_1_131 ec4519_4562_1_67 Bool.false Bool.true (cse_55 ec4519_4562_1_130 Bool.false (nat_lit 63) (cse_53 cse_16 cse_10 ec4519_4562_1_103 ec4519_4562_1_95 (cse_48 ec4519_4562_1_54 cse_16 cse_46 cse_50) (cse_52 ec4519_4562_1_52 cse_10 cse_44 cse_62) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true cse_13 cse_5 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.card_bin_le q p) cse_1_1))) (cse_55 ec4519_4562_1_62 Bool.true (nat_lit 1376085) (cse_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_4562_1_18 (nat_lit 0) ec4519_4562_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_51) (cse_52 (nat_lit 1) ec4519_4562_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16081584)) cse_77) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_57 ec4519_4562_1_108 ec4519_4562_1_125 Bool.false Bool.false (cse_55 ec4519_4562_1_105 Bool.false (nat_lit 1376085) (cse_59 ec4519_4562_1_18 ec4519_4562_1_49 ec4519_4562_1_59 ec4519_4562_1_71 (cse_48 (nat_lit 1) ec4519_4562_1_18 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16081584)) cse_77) (cse_52 ec4519_4562_1_30 ec4519_4562_1_49 cse_35 cse_72) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_4562_1_49 ec4519_4562_1_18 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_55 ec4519_4562_1_121 Bool.false (nat_lit 63) (cse_59 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2000) cse_6) cse_11 ec4519_4562_1_90 ec4519_4562_1_86 (cse_60 cse_6 ec4519_4562_1_89 (nat_lit 2000) (cse_48 ec4519_4562_1_50 cse_6 cse_41 cse_64)) (cse_52 ec4519_4562_1_45 cse_11 cse_40 cse_66) cse_15.2.1)))) (cse_57 ec4519_4562_1_142 ec4519_4562_1_138 Bool.false Bool.false (cse_57 ec4519_4562_1_128 ec4519_4562_1_113 Bool.false Bool.false (cse_55 ec4519_4562_1_127 Bool.false (nat_lit 63) (cse_58 cse_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381) cse_6) ec4519_4562_1_94 ec4519_4562_1_93 (cse_48 ec4519_4562_1_52 cse_10 cse_44 cse_62) (cse_56 cse_6 ec4519_4562_1_88 (nat_lit 381) cse_65) (cse_8 ec4519_4562_1_17 (@Eq.refl Bool Bool.true)).2.2.1)) (cse_55 ec4519_4562_1_112 Bool.false (nat_lit 63) (cse_59 cse_9 cse_23 ec4519_4562_1_91 ec4519_4562_1_61 (cse_48 ec4519_4562_1_51 cse_9 cse_43 cse_63) (cse_52 ec4519_4562_1_6 cse_23 ec4519_4562_1_39 cse_76) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_19 cse_4 cse_1)))) (cse_57 ec4519_4562_1_109 ec4519_4562_1_120 Bool.false Bool.false (cse_55 ec4519_4562_1_107 Bool.false (nat_lit 63) (cse_58 cse_24 cse_25 ec4519_4562_1_66 ec4519_4562_1_69 (cse_48 ec4519_4562_1_12 cse_24 cse_28 cse_75) (cse_52 ec4519_4562_1_26 cse_25 cse_34 cse_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_21 cse_22 cse_14))) (cse_55 ec4519_4562_1_119 Bool.false (nat_lit 103615) (cse_59 ec4519_4562_1_10 ec4519_4562_1_68 ec4519_4562_1_74 ec4519_4562_1_97 (cse_48 ec4519_4562_1_37 ec4519_4562_1_10 cse_36 cse_70) (cse_52 ec4519_4562_1_53 ec4519_4562_1_68 cse_45 cse_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec4519_4562_1_64 Bool.false (nat_lit 10000) (nat_lit 1) ec4519_4562_1_55)))))) (cse_57 ec4519_4562_1_147 ec4519_4562_1_148 Bool.false Bool.true (cse_57 ec4519_4562_1_143 ec4519_4562_1_141 Bool.false Bool.false (cse_57 ec4519_4562_1_133 ec4519_4562_1_111 Bool.false Bool.false (cse_55 ec4519_4562_1_132 Bool.false (nat_lit 103615) (cse_59 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_4562_1_23 ec4519_4562_1_8) ec4519_4562_1_10 ec4519_4562_1_115 ec4519_4562_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_51 ec4519_4562_1_23 ec4519_4562_1_8 ec4519_4562_1_79 ec4519_4562_1_80 (cse_60 ec4519_4562_1_7 ec4519_4562_1_77 (nat_lit 4) (cse_48 ec4519_4562_1_42 ec4519_4562_1_7 cse_37 cse_69)) (cse_48 ec4519_4562_1_43 ec4519_4562_1_8 cse_38 cse_68)) (cse_52 ec4519_4562_1_37 ec4519_4562_1_10 cse_36 cse_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_55 ec4519_4562_1_110 Bool.false (nat_lit 414399) (cse_59 ec4519_4562_1_49 ec4519_4562_1_7 ec4519_4562_1_72 ec4519_4562_1_76 cse_73 cse_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))) (cse_57 ec4519_4562_1_118 ec4519_4562_1_116 Bool.false Bool.false (cse_55 ec4519_4562_1_117 Bool.false (nat_lit 103615) (cse_59 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_4562_1_9) ec4519_4562_1_8 ec4519_4562_1_84 ec4519_4562_1_78 (cse_60 ec4519_4562_1_9 ec4519_4562_1_82 (nat_lit 4) (cse_48 ec4519_4562_1_44 ec4519_4562_1_9 cse_39 cse_67)) (cse_52 ec4519_4562_1_43 ec4519_4562_1_8 cse_38 cse_68) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (cse_55 ec4519_4562_1_114 Bool.false (nat_lit 1618) (cse_53 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4519_4562_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4519_4562_1_9) ec4519_4562_1_75 ec4519_4562_1_83 (cse_60 ec4519_4562_1_49 ec4519_4562_1_72 (nat_lit 594) cse_73) (cse_56 ec4519_4562_1_9 ec4519_4562_1_81 (nat_lit 256) (cse_52 ec4519_4562_1_44 ec4519_4562_1_9 cse_39 cse_67)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)))) (cse_57 ec4519_4562_1_144 ec4519_4562_1_139 Bool.false Bool.true (cse_57 ec4519_4562_1_129 ec4519_4562_1_135 Bool.false Bool.false (cse_55 ec4519_4562_1_126 Bool.false (nat_lit 103615) (cse_53 ec4519_4562_1_68 cse_6 ec4519_4562_1_98 ec4519_4562_1_88 (cse_48 ec4519_4562_1_53 ec4519_4562_1_68 cse_45 cse_61) cse_65 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec4519_4562_1_64 cse_2 cse_0 ec4519_4562_1_151))) (cse_55 ec4519_4562_1_134 Bool.false (nat_lit 63) (cse_58 cse_25 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_16 ec4519_4562_1_7) ec4519_4562_1_70 ec4519_4562_1_123 (cse_48 ec4519_4562_1_26 cse_25 cse_34 cse_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_51 cse_16 ec4519_4562_1_7 ec4519_4562_1_102 ec4519_4562_1_76 (cse_52 ec4519_4562_1_54 cse_16 cse_46 cse_50) cse_71) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true cse_22 cse_13 Bool.false (nat_lit 2) (nat_lit 1) cse_20 (@Eq.refl Bool Bool.true)).1 cse_1_1)))) (cse_57 ec4519_4562_1_124 ec4519_4562_1_106 Bool.false Bool.true (cse_55 ec4519_4562_1_122 Bool.false (nat_lit 63) (cse_53 cse_11 cse_9 ec4519_4562_1_85 ec4519_4562_1_92 (cse_48 ec4519_4562_1_45 cse_11 cse_40 cse_66) (cse_52 ec4519_4562_1_51 cse_9 cse_43 cse_63) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true cse_7 cse_4 hsize cse_26))) (cse_55 ec4519_4562_1_104 Bool.true (nat_lit 63) (cse_54 cse_23 cse_24 ec4519_4562_1_63 ec4519_4562_1_65 (cse_48 ec4519_4562_1_6 cse_23 ec4519_4562_1_39 cse_76) (cse_52 ec4519_4562_1_12 cse_24 cse_28 cse_75) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_19 cse_21 cse_0_1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_4 cse_19 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_7 cse_4 cse_26 hsize) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe cse_19 cse_4 cse_1))))))))) (@Eq.refl Bool Bool.true))
  · apply le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
    rw [Fintype.card_prod, Fintype.card_prod]
    exact (let cse_0 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p;
let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow m C;
let cse_2 := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p;
let cse_3 := ec4519_4721_1_42 cse_0;
let cse_4 := ec4519_4721_1_42 (ec4519_4721_1_5 m) C;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true cse_0;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_0;
let cse_7 := cse_3 ec4519_4721_1_15;
let cse_8 := cse_3 ec4519_4721_1_16;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_4;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_7;
let cse_11 := @Fintype.card (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin q p);
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_8;
let cse_13 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul cse_11;
let cse_14 := ec4519_4721_1_30 cse_11;
let cse_15 := ec4519_4721_1_5 cse_11;
let cse_16 := ec4519_4721_1_26 cse_15;
let cse_17 := (cse_5 ec4519_4721_1_16 (@Eq.refl Bool Bool.true)).2;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_15;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true cse_15;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_18;
let cse_21 := @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) m C;
let cse_22 := cse_13 cse_11;
let cse_23 := cse_14 cse_11;
let cse_24 := ec4519_4721_1_5 cse_21;
let cse_25 := ec4519_4721_1_5 cse_23;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_24;
let cse_27 := cse_16 cse_15;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_25;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_27;
let cse_30 := cse_17.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_4721_1_61 cse_0 ec4519_4721_1_180 cse_2);
let cse_31 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8756240));
let cse_32 := cse_14 cse_23;
let cse_33 := cse_13 cse_23;
let cse_34 := ec4519_4721_1_5 cse_32;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec4519_4721_1_17 cse_32;
let cse_36 := ec4519_4721_1_30 ec4519_4721_1_17 cse_32;
let cse_37 := cse_16 cse_25;
let cse_38 := ec4519_4721_1_26 ec4519_4721_1_32 cse_34;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_34;
let cse_40 := ec4519_4721_1_5 cse_36;
let cse_41 := cse_16 cse_27;
let cse_42 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_0 ec4519_4721_1_23 cse_31;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_37;
let cse_44 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_38;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_40;
let cse_46 := (cse_19 cse_25).2.2.2.2.2.2;
let cse_47 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) cse_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4519_4721_1_32 cse_34 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec4519_4721_1_17);
let cse_49 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_13 cse_29 cse_42;
let cse_50 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_31 ec4519_4721_1_52 cse_49;
let cse_51 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_38 ec4519_4721_1_63 cse_50;
let cse_52 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec4519_4721_1_1 cse_34 cse_47;
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec4519_4721_1_14 cse_52;
let cse_54 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4519_4721_1_14 cse_52;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec4519_4721_1_14 cse_52;
let cse_56 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec4519_4721_1_14 cse_52;
let cse_57 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_41 cse_26 cse_51;
let cse_58 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_44 cse_45 cse_57;
let cse_59 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_45 cse_44 cse_58;
let cse_60 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_46 cse_39 cse_59;
let cse_61 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_48 ec4519_4721_1_11 cse_60;
let cse_62 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_51 ec4519_4721_1_10 cse_61;
let cse_63 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec4519_4721_1_14 cse_52 ec4519_4721_1_1 cse_34 cse_47 cse_53;
let cse_64 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_53 cse_12 cse_62;
let cse_65 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_54 ec4519_4721_1_8 cse_64;
let cse_66 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_55 cse_6 cse_65;
let cse_67 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_56 ec4519_4721_1_9 cse_66;
let cse_68 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_58 cse_9 cse_67;
let cse_69 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_59 cse_10 cse_68;
let cse_70 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_60 cse_43 cse_69;
let cse_71 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756240) ec4519_4721_1_62 cse_18 cse_70;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756240) ec4519_4721_1_64 cse_71;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8756240) ec4519_4721_1_64 cse_71;
let cse_74 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8756240) ec4519_4721_1_64 cse_71;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8756240) ec4519_4721_1_64 cse_71;
let cse_76 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8756240) ec4519_4721_1_64 cse_71;
let cse_77 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul cse_72;
let cse_78 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_72;
let cse_79 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM cse_72;
let cse_80 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev cse_72;
let cse_81 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_72;
let cse_82 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_72;
let cse_83 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE cse_72;
let cse_84 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_72;
let cse_85 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP cse_72;
let cse_86 := cse_85 cse_18;
let cse_87 := cse_74 ec4519_4721_1_62 cse_18 cse_70 cse_73;
let cse_88 := cse_75 ec4519_4721_1_62 cse_18 cse_70 cse_73;
let cse_89 := cse_75 ec4519_4721_1_60 cse_43 cse_69 cse_88;
let cse_90 := cse_75 ec4519_4721_1_59 cse_10 cse_68 cse_89;
let cse_91 := cse_75 ec4519_4721_1_58 cse_9 cse_67 cse_90;
let cse_92 := cse_75 ec4519_4721_1_56 ec4519_4721_1_9 cse_66 cse_91;
let cse_93 := cse_74 ec4519_4721_1_55 cse_6 cse_65 cse_92;
let cse_94 := cse_75 ec4519_4721_1_55 cse_6 cse_65 cse_92;
let cse_95 := cse_75 ec4519_4721_1_54 ec4519_4721_1_8 cse_64 cse_94;
let cse_96 := cse_75 ec4519_4721_1_53 cse_12 cse_62 cse_95;
let cse_97 := cse_75 ec4519_4721_1_51 ec4519_4721_1_10 cse_61 cse_96;
let cse_98 := cse_74 ec4519_4721_1_51 ec4519_4721_1_10 cse_61 cse_96;
let cse_99 := cse_75 ec4519_4721_1_48 ec4519_4721_1_11 cse_60 cse_97;
let cse_100 := cse_75 ec4519_4721_1_46 cse_39 cse_59 cse_99;
let cse_101 := cse_75 ec4519_4721_1_45 cse_44 cse_58 cse_100;
let cse_102 := cse_75 ec4519_4721_1_44 cse_45 cse_57 cse_101;
let cse_103 := cse_75 ec4519_4721_1_41 cse_26 cse_51 cse_102;
let cse_104 := cse_75 ec4519_4721_1_38 ec4519_4721_1_63 cse_50 cse_103;
let cse_105 := cse_75 ec4519_4721_1_31 ec4519_4721_1_52 cse_49 cse_104;
let cse_106 := cse_76 ec4519_4721_1_31 ec4519_4721_1_52 cse_49 cse_104;
let cse_107 := cse_75 ec4519_4721_1_13 cse_29 cse_42 cse_105;
let cse_108 := cse_75 ec4519_4721_1_0 ec4519_4721_1_23 cse_31 cse_107;
@Classical.byContradiction (@LE.le Nat (@Preorder.toLE Nat Nat.instPreorder) cse_36 cse_21) fun (h : Not (@LE.le Nat (@Preorder.toLE Nat Nat.instPreorder) cse_36 cse_21)) ↦
  let cse_0_1 := (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe cse_36 cse_21 h).1;
  let cse_1_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec4519_4721_1_14 cse_52 (Nat.add ec4519_4721_1_33 ec4519_4721_1_50) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_34 (nat_lit 0) (ec4519_4721_1_21 ec4519_4721_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP cse_54) (cse_55 ec4519_4721_1_1 cse_34 cse_47 cse_53) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum cse_54 ec4519_4721_1_33 ec4519_4721_1_50 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT cse_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_38 (nat_lit 0) ec4519_4721_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_54) (cse_56 (nat_lit 1) cse_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_63) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_40 cse_38 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_24 cse_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules cse_21).1 cse_0_1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe cse_40 cse_38 cse_35))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq cse_54 cse_38 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_34) ec4519_4721_1_25 ec4519_4721_1_40 (cse_55 (nat_lit 1) cse_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP cse_54 cse_34 ec4519_4721_1_34 (nat_lit 2) (cse_56 ec4519_4721_1_1 cse_34 cse_47 cse_53)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear cse_38 cse_34 Bool.false (nat_lit 2) (nat_lit 0) cse_48)));
  let cse_2_1 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_34 cse_37 cse_1_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe cse_34 cse_37 cse_33);
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8756240) ec4519_4721_1_64 cse_71 (Nat.add ec4519_4721_1_178 ec4519_4721_1_179) (cse_82 ec4519_4721_1_178 ec4519_4721_1_179 Bool.true Bool.true (cse_82 ec4519_4721_1_175 ec4519_4721_1_174 Bool.true Bool.false (cse_82 ec4519_4721_1_165 ec4519_4721_1_171 Bool.true Bool.false (cse_82 ec4519_4721_1_162 ec4519_4721_1_76 Bool.false Bool.true (cse_77 ec4519_4721_1_160 Bool.false (nat_lit 63) (cse_84 cse_29 (cse_20 cse_18) ec4519_4721_1_71 ec4519_4721_1_152 (cse_76 ec4519_4721_1_13 cse_29 cse_42 cse_105) (cse_86 cse_18 ec4519_4721_1_116 ec4519_4721_1_116 cse_87 cse_87) ((cse_19 cse_15).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe cse_27 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_27 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_41 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((cse_19 cse_27).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules cse_11).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_37 cse_41 cse_2_1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe cse_37 cse_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist cse_15 cse_25 cse_27 cse_37 cse_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_37) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_41) cse_22)))))))) (cse_77 ec4519_4721_1_73 Bool.true (nat_lit 728385) (cse_78 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4519_4721_1_23 (nat_lit 0) ec4519_4721_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM cse_72) (cse_74 ec4519_4721_1_0 ec4519_4721_1_23 cse_31 cse_107) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (cse_82 ec4519_4721_1_122 ec4519_4721_1_167 Bool.false Bool.false (cse_77 ec4519_4721_1_121 Bool.false (nat_lit 728385) (cse_80 ec4519_4721_1_23 ec4519_4721_1_52 ec4519_4721_1_69 ec4519_4721_1_74 (cse_76 ec4519_4721_1_0 ec4519_4721_1_23 cse_31 cse_107) (cse_74 ec4519_4721_1_31 ec4519_4721_1_52 cse_49 cse_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4519_4721_1_52 ec4519_4721_1_23 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (cse_82 ec4519_4721_1_144 ec4519_4721_1_149 Bool.false Bool.false (cse_77 ec4519_4721_1_141 Bool.false (nat_lit 63) (cse_80 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2000) cse_6) cse_12 ec4519_4721_1_107 ec4519_4721_1_98 (cse_79 cse_6 ec4519_4721_1_103 (nat_lit 2000) (cse_76 ec4519_4721_1_55 cse_6 cse_65 cse_92)) (cse_74 ec4519_4721_1_53 cse_12 cse_62 cse_95) cse_17.2.1)) (cse_77 ec4519_4721_1_148 Bool.false (nat_lit 191) (cse_84 cse_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 381) cse_6) ec4519_4721_1_112 ec4519_4721_1_105 (cse_76 ec4519_4721_1_59 cse_10 cse_68 cse_89) (cse_81 cse_6 ec4519_4721_1_102 (nat_lit 381) cse_93) (cse_5 ec4519_4721_1_15 (@Eq.refl Bool Bool.true)).2.2.1))))) (cse_82 ec4519_4721_1_163 ec4519_4721_1_169 Bool.false Bool.false (cse_82 ec4519_4721_1_138 ec4519_4721_1_130 Bool.false Bool.false (cse_77 ec4519_4721_1_136 Bool.false (nat_lit 63) (cse_80 cse_9 cse_26 ec4519_4721_1_109 ec4519_4721_1_80 (cse_76 ec4519_4721_1_58 cse_9 cse_67 cse_90) (cse_74 ec4519_4721_1_41 cse_26 cse_51 cse_102) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_24 cse_4 cse_1))) (cse_77 ec4519_4721_1_126 Bool.false (nat_lit 63) (cse_84 cse_45 cse_44 ec4519_4721_1_84 ec4519_4721_1_85 (cse_76 ec4519_4721_1_44 cse_45 cse_57 cse_101) (cse_74 ec4519_4721_1_45 cse_44 cse_58 cse_100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_40 cse_38 cse_35)))) (cse_82 ec4519_4721_1_143 ec4519_4721_1_161 Bool.false Bool.false (cse_77 ec4519_4721_1_140 Bool.false (nat_lit 63) (cse_84 cse_39 cse_43 ec4519_4721_1_88 ec4519_4721_1_114 (cse_76 ec4519_4721_1_46 cse_39 cse_59 cse_99) (cse_74 ec4519_4721_1_60 cse_43 cse_69 cse_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_34 cse_37 cse_33))) (cse_82 ec4519_4721_1_120 ec4519_4721_1_128 Bool.false Bool.false (cse_77 ec4519_4721_1_119 Bool.false (nat_lit 63) (cse_84 cse_28 cse_29 ec4519_4721_1_67 ec4519_4721_1_72 (cse_76 (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8756240)) cse_108) (cse_74 ec4519_4721_1_13 cse_29 cse_42 cse_105) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true cse_25 cse_27 cse_22))) (cse_77 ec4519_4721_1_125 Bool.false (nat_lit 54847) (cse_80 ec4519_4721_1_11 ec4519_4721_1_63 ec4519_4721_1_92 ec4519_4721_1_79 (cse_76 ec4519_4721_1_48 ec4519_4721_1_11 cse_60 cse_97) (cse_74 ec4519_4721_1_38 ec4519_4721_1_63 cse_50 cse_103) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec4519_4721_1_61 Bool.false (nat_lit 10000) (nat_lit 1) ec4519_4721_1_57))))))) (cse_82 ec4519_4721_1_176 ec4519_4721_1_177 Bool.false Bool.true (cse_82 ec4519_4721_1_168 ec4519_4721_1_172 Bool.false Bool.false (cse_82 ec4519_4721_1_157 ec4519_4721_1_129 Bool.false Bool.false (cse_77 ec4519_4721_1_156 Bool.false (nat_lit 54847) (cse_80 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_4721_1_22 ec4519_4721_1_8) ec4519_4721_1_11 ec4519_4721_1_139 ec4519_4721_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM cse_72 ec4519_4721_1_22 ec4519_4721_1_8 ec4519_4721_1_99 ec4519_4721_1_101 (cse_79 ec4519_4721_1_10 ec4519_4721_1_96 (nat_lit 4) (cse_76 ec4519_4721_1_51 ec4519_4721_1_10 cse_61 cse_96)) (cse_76 ec4519_4721_1_54 ec4519_4721_1_8 cse_64 cse_94)) (cse_74 ec4519_4721_1_48 ec4519_4721_1_11 cse_60 cse_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))) (cse_77 ec4519_4721_1_127 Bool.false (nat_lit 219327) (cse_80 ec4519_4721_1_52 ec4519_4721_1_10 ec4519_4721_1_75 ec4519_4721_1_95 cse_106 cse_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))) (cse_82 ec4519_4721_1_147 ec4519_4721_1_164 Bool.false Bool.false (cse_77 ec4519_4721_1_145 Bool.false (nat_lit 54847) (cse_80 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_4721_1_9) ec4519_4721_1_8 ec4519_4721_1_108 ec4519_4721_1_100 (cse_79 ec4519_4721_1_9 ec4519_4721_1_104 (nat_lit 4) (cse_76 ec4519_4721_1_56 ec4519_4721_1_9 cse_66 cse_91)) (cse_74 ec4519_4721_1_54 ec4519_4721_1_8 cse_64 cse_94) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (cse_82 ec4519_4721_1_137 ec4519_4721_1_134 Bool.false Bool.false (cse_77 ec4519_4721_1_135 Bool.false (nat_lit 856) (cse_83 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4519_4721_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4519_4721_1_9) ec4519_4721_1_77 ec4519_4721_1_111 (cse_79 ec4519_4721_1_52 ec4519_4721_1_75 (nat_lit 594) cse_106) (cse_81 ec4519_4721_1_9 ec4519_4721_1_106 (nat_lit 256) (cse_74 ec4519_4721_1_56 ec4519_4721_1_9 cse_66 cse_91)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (cse_77 ec4519_4721_1_131 Bool.false (nat_lit 54847) (cse_83 ec4519_4721_1_63 cse_6 ec4519_4721_1_78 ec4519_4721_1_102 (cse_76 ec4519_4721_1_38 ec4519_4721_1_63 cse_50 cse_103) cse_93 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec4519_4721_1_61 cse_0 cse_2 ec4519_4721_1_180)))))) (cse_82 ec4519_4721_1_170 ec4519_4721_1_173 Bool.false Bool.true (cse_82 ec4519_4721_1_159 ec4519_4721_1_155 Bool.false Bool.false (cse_77 ec4519_4721_1_158 Bool.false (nat_lit 63) (cse_84 cse_43 (cse_20 cse_28) ec4519_4721_1_115 ec4519_4721_1_133 (cse_76 ec4519_4721_1_60 cse_43 cse_69 cse_88) (cse_86 cse_28 ec4519_4721_1_116 ec4519_4721_1_68 cse_87 (cse_74 (nat_lit 1) cse_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8756240)) cse_108)) (cse_46.2.2.2.2.1 cse_2_1))) (cse_77 ec4519_4721_1_154 Bool.false (nat_lit 63) (cse_84 cse_44 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_39 ec4519_4721_1_10) ec4519_4721_1_86 ec4519_4721_1_132 (cse_76 ec4519_4721_1_45 cse_44 cse_58 cse_100) (cse_85 cse_39 ec4519_4721_1_10 ec4519_4721_1_87 ec4519_4721_1_95 (cse_74 ec4519_4721_1_46 cse_39 cse_59 cse_99) cse_98) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true cse_38 cse_34 Bool.false (nat_lit 2) (nat_lit 1) cse_48 (@Eq.refl Bool Bool.true)).1 cse_1_1)))) (cse_82 ec4519_4721_1_146 ec4519_4721_1_166 Bool.false Bool.true (cse_77 ec4519_4721_1_142 Bool.false (nat_lit 63) (cse_83 cse_12 cse_9 ec4519_4721_1_97 ec4519_4721_1_110 (cse_76 ec4519_4721_1_53 cse_12 cse_62 cse_95) (cse_74 ec4519_4721_1_58 cse_9 cse_67 cse_90) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true cse_8 cse_4 hsize cse_30))) (cse_82 ec4519_4721_1_151 ec4519_4721_1_124 Bool.false Bool.true (cse_77 ec4519_4721_1_150 Bool.false (nat_lit 191) (cse_83 cse_18 cse_10 ec4519_4721_1_117 ec4519_4721_1_113 (cse_76 ec4519_4721_1_62 cse_18 cse_70 cse_73) (cse_74 ec4519_4721_1_59 cse_10 cse_68 cse_89) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true cse_15 cse_7 (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.card_bin_le q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe cse_15 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_15 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_37 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_15 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_25) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_37 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_46.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules cse_23).1) cse_2_1))))) (cse_77 ec4519_4721_1_123 Bool.true (nat_lit 63) (cse_78 cse_26 cse_45 ec4519_4721_1_81 ec4519_4721_1_83 (cse_76 ec4519_4721_1_41 cse_26 cse_51 cse_102) (cse_74 ec4519_4721_1_44 cse_45 cse_57 cse_101) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true cse_24 cse_40 cse_0_1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_4 cse_24 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_8 cse_4 cse_30 hsize) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe cse_24 cse_4 cse_1)))))))))) (@Eq.refl Bool Bool.true))

variable {walls : Walls p}

/-- Seed wall bound from the pulse wall bound. -/
theorem wall (walls : Walls p) {i : p.Bin} (hi : i.reg)
    (P : Plane) (hp : ¬ hi.clockSector.interior P) :
    p.seedM ^ 10 * ‖P‖ ≤ (walls.poly i).support P :=
  (mul_le_mul_of_nonneg_right p.seedM_pow_le (norm_nonneg _)).trans
    (walls.wall i P (hp <| hi.clockSector_iff.mpr ·))

section Projection

open Filter

variable {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} {P : Momentum}

/-- In particular, packet localization. -/
theorem localize (ht : t.Available V)
    {i : p.Bin} {z : E → 𝓞 K} (hz : V.center.HoldsOn (walls.poly i) z)
    (hi : i.reg) (hh : P.ClockHoriz)
    (hp : ¬ hi.clockSector.Endpoint P) :
    A.Pass m (t.eval z) P := by
  apply pass_q846 ht hz hh
  filter_upwards [Momentum.stable_clockHoriz_q846.eventually hh,
    hi.clockSector.stable_endpoint.not.eventually hp] with r hr hr' hr''
  exact hr' (ClockSector.endpoint_of.mpr
    ⟨Momentum.clockHoriz_of_q846.mp hr, hi.clockSector_iff.mpr hr''⟩)

/-- Projected product rule, for any such splitting. -/
theorem agree (ht : t.Available V)
    {z : p.Bin → Sig n E (𝓞 K)} {x y : Sig n E (𝓞 K)}
    (hs : ∑ i, z i = x * y) (hz : ∀ i, Held V (walls.poly i) (z i))
    {i : p.Bin} (hi : i.reg)
    (j : Fin n) (hp : hi.clockSector.Endpoint P) :
    A.Pass m (t.eval (z i j - x j * y j)) P := by
  classical
  have he : z i j - x j * y j = -(∑ l ∈ Finset.univ.erase i, z l j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), neg_sub, ← Finset.sum_apply, hs]
    rfl
  rw [he, map_neg, map_sum]
  refine SpectralAlgebra.Pass.neg (A.pass_sum (fun l hl ↦ pass_q846 ht (hz l j) hp.1 ?_))
  filter_upwards [hi.clockSector.stable_endpoint.eventually hp] with r hr hr'
  exact (Finset.mem_erase.mp hl).1 (Params.Bin.eq_of_sector hr'
    (hi.clockSector_iff.mp (ClockSector.endpoint_of.mp hr).2))

end Projection

open scoped Classical in
/-- Write the output as a sum over triples. -/
theorem out_eq {R : Type} [CommRing R] (g : Branch p n E R) :
    g.out p.k = ∑ a : Triples p, g.w a.val.1 a.val.2.1 a.val.2.2 := by
  let s : Finset (p.Bin × p.Bin × p.Bin) := {a | a.1.Retain a.2.1 a.2.2 p.k}
  refine Eq.trans ?_ (Finset.sum_subtype s (by simp [s]) (fun a ↦ g.w a.1 a.2.1 a.2.2))
  simp only [s, Branch.out, retained, Finset.sum_filter, Fintype.sum_prod_type]

/-- Extraction given packets meeting the splitting conditions.
Here `b : Bool` is the branch. We suppose any minus signs have already
been absorbed into `y` and `w`. -/
theorem of_packets
    (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C)
    (walls : Walls p)
    (g : Bool → Branch p n E (𝓞 K))
    (π : Bool → E → Equiv.Perm (Fin n))
    (hx : ∀ b i, Held V (walls.poly i) ((g b).x i))
    (hy : ∀ b i, Held V (walls.poly i) ((g b).y i))
    (hw : ∀ b i i' i'', Held V (walls.poly i'') ((g b).w i i' i''))
    (hπ : ∀ b, V.center.HoldsOn p.S (π b))
    (hs : ∀ b i i', ∑ i'', (g b).w i i' i'' = (g b).x i * (g b).y i')
    (width_x : ∀ b i j e, WidthLE ((g b).x i j e) (Real.log m ^ C))
    (width_y : ∀ b i j e, WidthLE ((g b).y i j e) (Real.log m ^ C))
    {o : Sig n E (𝓞 K)}
    (heq : o = ∑ b, scramble (π b) ((g b).out p.k)) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V o := by
  classical
  let bank : SeedBank K n E := {
    M := p.seedM
    X := Keys p
    W := Bool × Triples p
    key a := (a.1, ⟨a.2.val.1, a.2.prop.regX⟩)
    Ix := sector
    Iy a := a.2.prop.regY.clockSector
    Iw a := a.2.prop.regW.clockSector
    Ux a := walls.poly a.2.val
    Uy a := walls.poly a.2.val.2.1
    x a := (g a.1).x a.2.val
    y a := (g a.1).y a.2.val.2.1
    w a := (g a.1).w a.2.val.1 a.2.val.2.1 a.2.val.2.2
    perm a := π a.1 }
  refine ⟨bank, {
    M_lower := p.seedM_lower
    M_upper := p.seedM_le.trans hsize
    card_X := (card_le hsize).1
    card_W := (card_le hsize).2
    sectors a := a.2.prop.toClock_q846 hk
    ix_bound a := a.2.prop.seedBound
    overlap := overlap
    width_x a := width_x _ _
    width_y a := width_y _ _
    holds_x a := hx _ _
    holds_y a := hy _ _
    x_wall a := wall walls a.2.prop
    y_wall a := wall walls a.2.prop.regY
    perm_pos a := hπ _ _ p.smul_axis_mem_S
    perm_neg a := hπ _ _ p.neg_smul_axis_mem_S
    eq := ?_
    agree t ht a j P hp :=
      agree ht (hs _ _ _) (hw _ _ _) a.2.prop.regW j hp
    localize t ht a j P hh hp :=
      localize ht (hw _ _ _ _ j) a.2.prop.regW hh hp }⟩
  rw [heq]
  dsimp only [bank]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [out_eq]
  funext j e
  simp only [scramble_apply, Finset.sum_apply]

variable {R : Type} [CommRing R]

theorem flipY_out (g : Branch p n E R) :
    (flipY g).out p.k = -g.out p.k := by
  simp [flipY, Branch.out, Finset.sum_neg_distrib]

end Extract

open Extract

/-- There is a raw seed bank for the leading output of the last multiplication. -/
theorem Fork.Final.seed
    {s : Setup p V n (𝓞 K × 𝓞 K)} {f : Fork p n E (𝓞 K × 𝓞 K)} (hf : f.Final s)
    {H : ℝ} (hfst : BranchNarrow f.fst H) (hsnd : BranchNarrow f.snd H)
    (hwidth : H ≤ Real.log m ^ C) (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V (lead (f.raw s.ctrl p.k)) := by
  let φ := RingHom.fst (𝓞 K) (𝓞 K)
  let F := f.map φ
  rw [show lead = sigMap φ from rfl, ← Fork.map_raw]
  obtain ⟨_, _, _, _, hv⟩ := hf.map φ (V' := V) le_rfl
  -- True = permuted branch, false = subtracted branch.
  let g : Bool → Branch p n E (𝓞 K) := fun b ↦ cond b F.fst (flipY F.snd)
  refine of_packets hk hsize s.walls g (fun b ↦ cond b s.ctrl 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|_) i
    · exact (hv.snd.held_x i).mono le_sup_right
    · exact (hv.fst.held_x i).mono le_sup_right
  · rintro (_|_) i
    · exact ((hv.snd.held_y i).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_y i).mono le_sup_right
  · rintro (_|_) i j l
    · exact ((hv.snd.held_w i j l).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_w i j l).mono le_sup_right
  · rintro (_|_)
    · exact fun z _ ↦ V.center.holds_const z 1
    · exact s.hctrl
  · rintro (_|_) i j
    · change ∑ l, -(f.map φ).snd.w i j l = _ * -_
      rw [Finset.sum_neg_distrib, hv.snd.sum_w, mul_neg]
      rfl
    · exact hv.fst.sum_w _ _
  · rintro (_|_) i j e
    · exact (hsnd.1 i j e).1.mono hwidth
    · exact (hfst.1 i j e).1.mono hwidth
  · rintro (_|_) i j e
    · exact (hsnd.2 i j e).1.neg.mono hwidth
    · exact (hfst.2 i j e).1.mono hwidth
  · rw [Fintype.sum_bool, Fork.raw, sub_eq_add_neg]
    exact congrArg (_ + ·) (flipY_out F.snd).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Digits
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Completing the digits

Combine the pulse price estimates with low propagation or extraction
of seed geometry. We get the low and high halves, the latter before
further splitting.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes

variable {K : Type} [Field K] [NumberField K]

/-!
## Low signals and low digits

In a low digit circuit, before or after extensions, we take one low
signal per lane: the full input value. Its residue is exactly `A`.
We check the size conditions and that the total charge is the toll
for copying the label vector `A`. With the low propagation theorem
and the required price estimates, we get a full circuit.
-/

section

variable (Q : DigitPrime K) (p : Params Q.q)
variable {sa : ScaleParams} (s : Scale Q.q sa) {n : ℕ}

namespace Initial

lemma lows_res (l : Fin n) (e : Labels Q.q n) :
    (lows Q p s l).res e = e.2 l :=
  res_snd Q l e

lemma lows_view {E : Type} (V : View Plane E) (f : E → Labels Q.q n) :
    V.withLows (fun l ↦ (lows Q p s l).comap f) = V ⊔ (extra (destinations p)).comap f := by
  ext r e e'
  simp only [View.rel_withLows, Low.dest_comap, Low.res_comap, Function.comp_apply, lows_res,
    View.rel_sup, View.rel_comap, extra, destinations, View.rel_copies, Finset.mem_singleton]
  exact and_congr_right fun _ ↦
    ⟨fun h hr ↦ funext fun l ↦ h l hr, fun h l hr ↦ congrFun (h hr) l⟩

variable {Q p s} {d : Digit s}

/-- Budget term after bounding the angular integral over the whole circle. -/
private lemma budget_bound (h : Tuned Q p d) (hl : d.low) (l : Fin n) :
    (lows Q p s l).budget ≤ s.m * (s.b : ℝ) ^ 10 := by
  have hb : (2 : ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have h₁ : 1 + height Q ≤ (s.b : ℝ) ^ 2 := by nlinarith [h.input_le]
  refine (lows Q p s l).budget_le.trans ?_
  change (1 + height Q) / (1 / s.b / p.k) * 2 ≤ _
  rw [h.k_low hl, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  calc
    _ ≤ (s.b : ℝ) ^ 2 * s.m * s.b * s.b := by gcongr
    _ = s.m * (s.b : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr <;> linarith

variable (n)

lemma lowsOK (h : Tuned Q p d) (hl : d.low) :
    LowOK (start p n).view n (lows Q p s)
      (s.m * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ exponent) := by
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have bound (i : ℕ) (hi : i ≤ exponent) : (s.m : ℝ) ^ i ≤ (s.m : ℝ) ^ exponent :=
    pow_le_pow_right₀ (by linarith) hi
  constructor
  · exact fun l ↦ (held_input n Q p l).map Prod.snd
  · simpa [nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ budget_bound h hl l
  · rw [Fintype.card_fin]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
  · intro _
    change 10 * (p.k : ℝ) ≤ _
    rw [h.k_low hl]
    refine le_trans ?_ (bound 5 (by decide))
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (by norm_num : (10 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hm _)
  · intro _
    change (1 / s.b / (p.k : ℝ))⁻¹ ≤ _
    rw [h.k_low hl, div_div, one_div, inv_inv]
    refine le_trans ?_ (bound 2 (by decide))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.b_le_m) (Nat.cast_nonneg _)
  · intro l
    refine le_trans ?_ (bound 100 (by decide))
    simp only [lows, Band.card_div]
    exact_mod_cast s.regL.card_le

end Initial

namespace Realization

open NumberField

variable {Q p} (r : Realization Q p n)

lemma lows_view :
    r.T.view.withLows (r.lows s) = r.star (Initial.destinations p) :=
  Initial.lows_view Q p s r.T.view r.f

lemma lows_charge :
    charge (r.lows s) = n * Initial.toll p (Initial.destinations p) := by
  have per (l : Fin n) : (r.lows s l).charge = Initial.toll p (Initial.destinations p) :=
    (r.lows s l).charge_eq
  simp only [charge, per, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma lows_copy (l : Fin n) :
    (r.lows s l).x = full r.setup.Y l := by
  rw [r.input]
  rfl

lemma lows_residual (l : Fin n) (e : r.T.E) :
    Q.repOne ((r.lows s l).res e) = full r.setup.Y l e - Q.α * lead r.setup.Y l e := by
  rw [r.input]
  exact (Initial.residual Q l _).symm

variable {s}

variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {d : Digit s} {F : Profile}

/-- A successful realization gives a full circuit at a low digit. -/
theorem fullDigit (lowProp : LowPropagation) (h : Tuned Q p d)
    (hl : d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    FullDigit Q H J exponent d F r.T.view (r.lows s) r.o (r.z d) where
  low := by
    refine (Initial.lowsOK n h hl).pull (f := r.f) ?_
    exact fun _ _ _ hx ↦ (r.f.map hx).1
  height l e := by
    rw [ite_eq_left hl]
    exact h.low_width hl (r.narrow l e).2
  tag t ht l P _ hs := by
    refine lowProp.tag r.pulse (h.k_low hl) (h.B_low hl).ge (r.lows_copy s)
      (fun _ ↦ rfl) ?_ t ht _ l (Momentum.of P) ?_
    · intro _ f hf'
      exact (Band.mem_carrier_div _ (by exact_mod_cast p.k_pos)).mpr (by rw [mul_comm]; exact hf')
    · simp [hs]
  birth := by rw [r.lows_charge, r.lows_view]; exact hp.birth _
  peel l := by
    have hq : Q.quotPow d.j 1 p.k * Q.α ^ p.k = Q.β d.j :=
      Q.quotPow_mul (by rw [one_mul, h.k_low hl]; exact d.ge)
    exact (lowProp.peel r.pulse (lows := r.lows s)
      (fun _ ↦ rfl) (fun i ↦ ⟨_, r.lows_residual s i⟩) hq s.N l).weaken hf.le
  standalone := by rw [r.lows_view]; exact hp.saturation _ hf

end Realization

end

/-! ## High seeds -/

namespace Realization

variable {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

/-- A successful realization gives a raw seed at a high digit. -/
theorem rawSeed (r : Realization Q p n) (h : Tuned Q p d)
    (hl : ¬ d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    IsRawSeed Q H J exponent d F r.T.view r.o where
  birth := by
    simpa only [star_empty, Initial.toll_empty, mul_zero, add_zero] using hp.birth ∅
  standalone := by simpa only [star_empty] using hp.saturation ∅ hf
  height l e := (r.narrow l e).1.mono (h.raw_width hl)
  bank :=
    r.final.seed r.narrow_fst r.narrow_snd (h.raw_bank_width hl) (h.k_high hl) h.raw_size

end Realization

/-! ## Result -/

open Reflection.Mirror

/-- Both halves (high seeds before further splitting). -/
theorem digits_q846_oai (hm : MirrorBound) (hc : Construction)
    (lowProp : LowPropagation) (hs : PulseSaturation)
    (Q : DigitPrime K) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    CanLowDigit Q sa H J ∧ CanRawSeed Q sa H J := by
  constructor
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d F hl hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced_q846 H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, Fin n, inferInstance, _, _, _, _,
      r.fullDigit lowProp h hl hf (hn r)⟩
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d hl F hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced_q846 H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, _, _, r.rawSeed h hl hf (hn r)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.digits_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.digits_q846_oai
