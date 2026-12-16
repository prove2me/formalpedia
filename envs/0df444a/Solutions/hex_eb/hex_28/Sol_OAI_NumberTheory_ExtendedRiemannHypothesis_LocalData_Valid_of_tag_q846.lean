-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.Valid.of_tag_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:17:41.139386+00:00
-- url     : https://prove2.me/submissions/745fbd6c-e0d1-448b-a027-8a8b4b33993d

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_b0.hex_49.Def_OAIQ846ER009
import Definitions.hex_a0.hex_31.Def_OAIQ846ER021

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Signal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signals

Signals in a Bose system: a polynomial for each label. A few pointwise algebra maps
used throughout ERH Chapters on pressure and its applications.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Signal

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

theorem var_apply (x : X) (l : L) :
    var (R := R) x l = MvPolynomial.X x := rfl

theorem rename_apply (f : X → Y) (z : Signal R L X) (l : L) :
    rename f z l = MvPolynomial.rename f (z l) := rfl

theorem map_apply (f : R →+* S) (z : Signal R L X) (l : L) :
    map f z l = MvPolynomial.map f (z l) := rfl

@[simp]
theorem rename_id (z : Signal R L X) : rename id z = z := by
  funext l
  simp [rename_apply]

theorem rename_rename (f : X → Y) (g : Y → Z) (z : Signal R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPolynomial.rename_rename _ _ _

theorem map_rename (f : X → Y) (g : R →+* S) (z : Signal R L X) :
    map g (rename f z) = rename f (map g z) :=
  funext fun _ => MvPolynomial.map_rename _ _ _

end Signal

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Weight
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weights

Weights used with Bose systems: one power series for each label.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace BoseWeight

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

theorem rename_apply [Finite X] (f : X → Y) (z : BoseWeight R L X) (l : L) :
    rename f z l = MvPowerSeries.rename f (z l) := rfl

@[simp]
theorem rename_id [Finite X] (z : BoseWeight R L X) : rename id z = z := by
  funext l
  simp [rename_apply]

theorem rename_rename [Finite X] [Finite Y] (f : X → Y) (g : Y → Z) (z : BoseWeight R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPowerSeries.rename_rename _ _ _

end BoseWeight

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Pair
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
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

lemma rescale_apply {t : ℝ} (ht : t ≠ 0) (P : Plane) :
    p.rescale t P = p (t • P) / t := by
  simp only [apply_def, rescale_site, rescale_b, real_inner_smul_right]
  field_simp

lemma rescale_rescale (s t : ℝ) :
    (p.rescale s).rescale t = p.rescale (s * t) :=
  Pair.ext rfl (div_div ..)

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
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

namespace PL
variable (f g : PL) (c : ℝ) (P : Plane)

lemma rescale_rescale (s t : ℝ) : (f.rescale s).rescale t = f.rescale (s * t) := by
  ext
  simp only [rescale_apply, smul_smul, div_div]

lemma rescale_mono (hc : 0 ≤ c) : Monotone (fun f : PL => f.rescale c) := by
  intro f g h P
  simp only [rescale_apply]
  exact div_le_div_of_nonneg_right (h _) hc

end PL

namespace Pair
variable (p q : Pair) (r : ℝ)

lemma pl_smul : (r • p).pl = r • p.pl := by ext; simp

lemma pl_rescale {r : ℝ} (hr : r ≠ 0) : (p.rescale r).pl = p.pl.rescale r := by
  ext; simp [rescale_apply p hr]

end Pair

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tap rules

Functoriality of taps under embeddings, coefficient maps and label pullbacks,
and elementary closure properties.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y}
  {x y : Signal R L X} {a : Pair} {f g : PL}

/-! ## Functoriality -/

section transport

variable {V : Bose S L' Y}

/-- Transport tap derivations when primitive taps can be transported. -/
lemma Taps.transport (hx : T.Taps x a) (F : Signal R L X →+* Signal S L' Y)
    (ht : ∀ i, V.Taps (F (T.tap i)) (T.loc i))
    (hr : ∀ x, V.Taps (F (Signal.var x)) (T.row x))
    (hc : ∀ {z : L → R} {s}, T.label.center.Has s z → V.Taps (F (Signal.C z)) ⟨s, 0⟩) :
    V.Taps (F x) a := by
  induction hx with
  | tap i => exact ht i
  | row x => exact hr x
  | has hz => exact hc hz
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | mul _ _ ix iy => rw [map_mul]; exact .mul ix iy
  | convex _ _ hu hv huv ia ib => exact .convex ia ib hu hv huv
  | lower _ h ix => exact .lower ix h

end transport

lemma Embeds.taps {e : X → Y} (h : T.Embeds U e) (hx : T.Taps x a) :
    U.Taps (Signal.rename e x) a := by
  refine hx.transport (Signal.rename e).toRingHom h.tap (fun u => ?_) (fun hz => ?_)
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_var, ← h.row]
    exact .row _
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_C]
    exact .has fun _ _ hr => hz (h.label hr)

lemma Embeds.tapped {e : X → Y} (h : T.Embeds U e) (hx : T.Tapped x f) :
    U.Tapped (Signal.rename e x) f :=
  ⟨hx.1, fun _ ha => h.taps (hx.2 _ ha)⟩

/-! ## Embeddings -/

lemma embeds_id {T' : Bose R L X}
    (hl : T.label.center ≤ T'.label.center) (hr : T'.row = T.row)
    (ht : ∀ i, T'.Taps (T.tap i) (T.loc i)) :
    T.Embeds T' id where
  inj := Function.injective_id
  label := hl
  row u := congrFun hr u
  tap i := by simpa only [Signal.rename_id] using ht i

lemma Embeds.refl (T : Bose R L X) : T.Embeds T id := embeds_id le_rfl rfl Taps.tap

lemma Embeds.trans {V : Bose R L Z} {e : X → Y} {d : Y → Z}
    (h : T.Embeds U e) (h' : U.Embeds V d) : T.Embeds V (d ∘ e) where
  inj := h'.inj.comp h.inj
  label := h.label.trans h'.label
  row u := (h'.row _).trans (h.row _)
  tap i := by rw [← Signal.rename_rename]; exact h'.taps (h.tap i)

lemma embeds_addRows (T : Bose R L X) (r : Y → Pair) :
    T.Embeds (T.addRows r) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := Taps.tap (T := T.addRows r) i

lemma Embeds.addRows {r : Z → Pair} {e : X ⊕ Z → Y}
    (h : T.Embeds U (e ∘ Sum.inl)) (hi : Function.Injective e)
    (hr : ∀ z, U.row (e (.inr z)) = r z) : (T.addRows r).Embeds U e where
  inj := hi
  label := h.label
  row := Sum.rec h.row hr
  tap i := by
    change U.Taps (Signal.rename e (Signal.rename Sum.inl (T.tap i))) (T.loc i)
    rw [Signal.rename_rename]
    exact h.tap i

section
variable {J : Type} [Finite J] (T : Bose R L X) (b : J → Pair) (z : J → Signal R L X)

lemma embeds_addTaps : T.Embeds (T.addTaps b z) id :=
  embeds_id le_rfl rfl fun i => Taps.tap (T := T.addTaps b z) (Sum.inl i)

end

lemma Embeds.addTaps {J : Type} [Finite J] {b : J → Pair} {z : J → Signal R L X}
    {e : X → Y} (h : T.Embeds U e)
    (ht : ∀ j, U.Taps (Signal.rename e (z j)) (b j)) :
    (T.addTaps b z).Embeds U e where
  inj := h.inj
  label := h.label
  row := h.row
  tap := by
    rintro (i | j)
    · exact h.tap i
    · exact ht j

/-! ## Linear operations -/

lemma Taps.smul (hx : T.Taps x a) (r : R) : T.Taps (r • x) a := by
  have h : T.Taps (algebraMap R (Signal R L X) r) ⟨a.site, 0⟩ :=
    Taps.has (z := fun _ => r) (fun _ _ _ => rfl)
  rw [Algebra.smul_def]
  simpa only [zero_add] using Taps.mul (b := a.b) h hx

lemma Taps.neg (hx : T.Taps x a) : T.Taps (-x) a := by
  simpa using hx.smul (-1 : R)

lemma Taps.sub (hx : T.Taps x a) (hy : T.Taps y a) : T.Taps (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Coeff
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic identities on coefficients and scores
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R S S' K L X : Type} [CommRing R] [CommRing S] [CommRing S'] [Field K]
  (T : Bose R L X)

theorem ext {T U : Bose R L X} (label : T.label = U.label) (row : T.row = U.row)
    (I : T.I = U.I) (loc : T.loc ≍ U.loc) (tap : T.tap ≍ U.tap) : T = U := by
  cases T; cases U; dsimp at *
  cases I
  cases loc; cases tap
  subst_vars
  rfl

lemma powers_map (φ : R →+* S) (d : T.I →₀ ℕ) :
    (T.map φ).powers d = Signal.map φ (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
  rfl

variable (t : ℝ)

lemma graded_coeff (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    (T.graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * (T.powers d.2 l : MvPowerSeries X R)) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sector rates and optimizing over sectors
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} (a : Graded K L X I)
    {n : ℕ} {d : Deg X I}

variable [Finite X] [Finite I]

theorem degreeView_separates : a.degreeView.Separates := by
  intro d e h
  exact Prod.ext (Finsupp.ext fun x => (h (a.row x)).1 x rfl)
    (Finsupp.ext fun i => (h (a.tap i)).2 i rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_API
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Using the Bose laws

Some specializations, including additivity on adding a linear model.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L L' X Y I J : Type} [CommRing R] [Field K]
  {P : Pricing R K} {t : ℝ}

namespace LawAt

variable [Finite L] [Finite X] (h : LawAt P t)
include h

lemma press_mono_id {T U : Bose R L X} (e : T.Embeds U id) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t w := by
  simpa only [BoseWeight.rename_id] using h.press_mono e w

lemma press_addTaps [Finite J] {T : Bose R L X}
    {b : J → Pair} {z : J → Signal R L X} (hz : ∀ j, T.Taps (z j) (b j)) (w : BoseWeight K L X) :
    (T.addTaps b z).press P t w = T.press P t w := by
  refine le_antisymm (h.press_mono_id ?_ w) (h.press_mono_id (T.embeds_addTaps b z) w)
  exact (Embeds.refl T).addTaps fun j => by simpa using hz j

end LawAt

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

theorem Has.comp (h : V.Has s f) (a : A → B) : V.Has s (fun x => a (f x)) :=
  fun _ _ k => congrArg a (h k)

/-! ## Label changes and site changes -/

/-! ## Products -/

/-! ## Centering -/

/-! ## Separation -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Pure
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pure factors on views

A product of local factors is called pure. Adapts parts of
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` to views.

Warning: a pure factor with integral values need not be pure over
the subring; the view may not have all combinations. Use purity over
the intended scalar type.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' X Y K : Type} {V : View S X} {W : View S Y}

/-! ## Extending a local function -/

/-! ## Closure operations -/

section Monoid
variable [CommMonoid K] {T U : X → K}

theorem pure_const (V : View S X) (c : K) : V.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ => has_const .., by simp⟩

theorem Has.pure {s : S} (h : V.Has s T) : V.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h e
  · rfl

theorem Pure.mul (h : V.Pure T) (k : V.Pure U) :
    V.Pure (fun x => T x * U x) := by
  classical
  obtain ⟨s, c, f, hf, he⟩ := h
  obtain ⟨t, d, g, hg, he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i e, hg i e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {I : Type*} {s : Finset I} {T : I → X → K}
    (h : ∀ i ∈ s, V.Pure (T i)) : V.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.hom {K' : Type} [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : V.Pure T) (f : F) : V.Pure (fun x => f (T x)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).comp f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩

end Monoid

/-- Equality between quantities computable locally in each component. -/
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h]
    simp only [one_mul, Finset.prod_boole, he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Bridge
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From sector operations to Bose pressure comparisons

We give some variants of the sector kernel lemma used to prove the Bose laws.
For coefficient calculations it helps to work over the pricing field after
sending each signal to a series.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]

/-! ## Coefficient formulas -/

section
variable (P : Pricing R K) (l : L)

lemma series_def (z : Signal R L X) :
    series P l z = ↑(Signal.map P.map z l) := rfl

lemma series_var (x : X) : series P l (Signal.var x) = MvPowerSeries.X x := by
  rw [series_def, Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]

lemma series_rename [Finite X] (f : X → Y) (z : Signal R L X) :
    series P l (Signal.rename f z) = MvPowerSeries.rename f (series P l z) := by
  rw [series_def, Signal.map_rename, Signal.rename_apply,
    series_def, MvPowerSeries.rename_coe]

end

section

variable (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)

/-- We can always work with this array. -/
lemma table_pressure [Finite L] [Finite X] :
    (T.table P t w).pressure P.price = T.press P t w := by
  have h : T.table P t w = (T.map P.map).graded t w := by
    refine Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => ?_)
    exact congrArg (fun z : Signal K L X =>
      MvPowerSeries.coeff d.1 (w l * (z l : MvPowerSeries X K))) (T.powers_map P.map d.2).symm
  rw [h]
  rfl

end

/-! ## Kernel comparisons -/

open Function

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_ShiftBasic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra of row translations

Basic identities for shifting signals and weights.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries

variable {σ τ ρ R : Type*} [CommRing R] [Finite σ]

lemma subst_rename (e : σ → τ) {a : τ → MvPowerSeries ρ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) : subst a (rename e f) = subst (a ∘ e) f := by
  rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) ha]
  congr 1
  funext i
  exact subst_X ha _

lemma subst_rename_of_eq (e : σ → τ) {a : τ → MvPowerSeries τ R} (ha : HasSubst a)
    (h : ∀ i, a (e i) = X (e i)) (f : MvPowerSeries σ R) :
    subst a (rename e f) = rename e f := by
  have he : a ∘ e = X ∘ e := funext h
  rw [subst_rename e ha, he, rename_eq_subst]

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R S L X Y : Type} [CommRing R] [CommRing S] (z : Y → Signal R L X)

namespace Signal

lemma shift_apply (p : Signal R L (X ⊕ Y)) (l : L) :
    shift z p l = MvPolynomial.aeval (fun i => shiftVar z i l) (p l) := rfl

lemma shift_var (i : X ⊕ Y) : shift z (var i) = shiftVar z i := by
  funext l
  rw [shift_apply, var_apply, MvPolynomial.aeval_X]

lemma shift_rename (p : Signal R L X) :
    shift z (rename Sum.inl p) = rename Sum.inl p := by
  funext l
  rw [shift_apply, rename_apply, MvPolynomial.aeval_rename, MvPolynomial.rename_eq_aeval]
  rfl

lemma map_shiftVar (φ : R →+* S) (i : X ⊕ Y) :
    map φ (shiftVar z i) = shiftVar (fun y => map φ (z y)) i := by
  cases i <;> simp [shiftVar, map_rename]

lemma map_shift (φ : R →+* S) (p : Signal R L (X ⊕ Y)) :
    map φ (shift z p) = shift (fun y => map φ (z y)) (map φ p) := by
  funext l
  rw [map_apply, shift_apply, shift_apply, map_apply]
  simp_rw [← map_shiftVar, map_apply]
  exact MvPolynomial.map_eval₂ ..

open MvPowerSeries

lemma subst_shiftVar (l : L) (p : Signal R L (X ⊕ Y)) :
    subst (fun i => (↑(shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (p l : MvPowerSeries _ R) =
      (↑(shift z p l) : MvPowerSeries (X ⊕ Y) R) := by
  rw [subst_coe, shift_apply]
  simpa using (MvPolynomial.comp_aeval_apply (fun i => shiftVar z i l)
    (MvPolynomial.coeToMvPowerSeries.algHom R) (p l)).symm

lemma hasSubst_shiftVar [Finite X] [Finite Y] {z : Y → Signal R L X}
    (h : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0) (l : L) :
    HasSubst (fun i => (↑(shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) := by
  refine hasSubst_of_constantCoeff_zero (fun i => ?_)
  change MvPolynomial.constantCoeff (shiftVar z i l) = 0
  cases i <;> simp [shiftVar, var_apply, Signal.rename_apply, h]

end Signal

namespace BoseWeight

lemma shift_apply (w : BoseWeight R L (X ⊕ Y)) (l : L) :
    shift z w l = MvPowerSeries.subst
      (fun i => (↑(Signal.shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (w l) := rfl

variable {z} [Finite X] [Finite Y]
  (h : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)

include h

lemma shift_mul (w w' : BoseWeight R L (X ⊕ Y)) :
    shift z (w * w') = shift z w * shift z w' :=
  funext fun l => MvPowerSeries.subst_mul (Signal.hasSubst_shiftVar h l) _ _

lemma shift_rename (w : BoseWeight R L X) :
    shift z (rename Sum.inl w) = rename Sum.inl w := by
  funext l
  rw [shift_apply, rename_apply, SeriesBlocks.subst_rename_of_eq _
    (Signal.hasSubst_shiftVar h l)]
  exact fun i => MvPolynomial.coe_X _

lemma shift_neg_shift (w : BoseWeight R L (X ⊕ Y)) : shift (-z) (shift z w) = w := by
  have hn : ∀ y l, MvPolynomial.constantCoeff ((-z) y l) = 0 := by simpa
  have he (i) : Signal.shift (-z) (Signal.shiftVar z i) = Signal.var i := by
    cases i <;> simp [Signal.shiftVar, Signal.shift_var, Signal.shift_rename]
  funext l
  rw [shift_apply, shift_apply, MvPowerSeries.subst_comp_subst_apply
    (Signal.hasSubst_shiftVar h l) (Signal.hasSubst_shiftVar hn l)]
  simp only [Signal.subst_shiftVar, he, Signal.var_apply, MvPolynomial.coe_X,
    MvPowerSeries.subst_self, id_eq]

end BoseWeight

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Split
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_block _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_i _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_j _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_x _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_y _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting tap and row degrees

When adding a family of taps, `Graded.splitTaps` splits the new degrees into
the old degrees and a finsupp of degrees for the new taps. `splitTap` is
the one-tap version with a natural-number index. Similarly `splitRows` splits
off new row degrees.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Graded

variable {X I J : Type}

lemma splitTap_symm (d : Deg X I × ℕ) :
    splitTap.symm d = (d.1.1, d.1.2.sumElim (Finsupp.single () d.2)) := rfl

end Graded

namespace Bose

open Graded

variable {R S L X : Type} [CommRing R] [CommRing S] (T : Bose R L X)

section
variable {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X)

lemma map_addTaps (φ : R →+* S) :
    (T.addTaps a z).map φ = (T.map φ).addTaps a (fun j => Signal.map φ (z j)) := by
  simp only [map, addTaps]
  congr 1
  funext i
  cases i <;> rfl

lemma powers_addTaps (e : T.I →₀ ℕ) (n : J →₀ ℕ) :
    (T.addTaps a z).powers (e.sumElim n) =
      T.powers e * n.prod (fun j k => z j ^ k) :=
  Finsupp.prod_sumElim ..

lemma score_addTaps (t : ℝ) (d : Deg X T.I) (n : J →₀ ℕ) :
    (T.addTaps a z).score t (splitTaps.symm (d, n)) =
      T.score t d + n.sum (fun j k => k * (a j).b) / t := by
  change
    ((d.2.sumElim n).sum (fun i k => (k : ℝ) * (Sum.elim T.loc a i).b) -
      d.1.sum (fun x k => (k : ℝ) * (T.row x).b)) / t = _
  rw [Finsupp.sum_sumElim, add_sub_right_comm, add_div]
  rfl

end

section
variable (a : Pair) (z : Signal R L X)

lemma map_addTap (φ : R →+* S) :
    (T.addTap a z).map φ = (T.map φ).addTap a (Signal.map φ z) :=
  T.map_addTaps _ _ φ

lemma powers_addTap (e : T.I →₀ ℕ) (n : ℕ) :
    (T.addTap a z).powers (e.sumElim (Finsupp.single () n)) =
      T.powers e * z ^ n := by
  unfold addTap
  rw [powers_addTaps, Finsupp.prod_single_index (by simp)]

lemma score_addTap (t : ℝ) (d : Deg X T.I) (n : ℕ) :
    (T.addTap a z).score t (splitTap.symm (d, n)) =
      T.score t d + n * a.b / t := by
  refine (T.score_addTaps (fun _ => a) (fun _ => z) t d (Finsupp.single () n)).trans ?_
  rw [Finsupp.sum_single_index (by simp)]

end

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Cvx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Convex decomposition and recession

Every PL function is a difference of convex PL functions (finite maxima of affine
pairs), hence also a finite minimum of convex PL functions. A positively homogeneous
`f` admits such decompositions with all functions positively homogeneous; to see this we
define recession (`f` at infinity) by replacing each pair by its linear part.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PL
variable {ι : Type*} {f g : PL} {a : ℝ}

lemma cvx_sup'_pl {s : Finset Pair} (hs : s.Nonempty) :
    (s.sup' hs Pair.pl).Cvx := ⟨_, _, rfl⟩

lemma Cvx.sub_const (hf : f.Cvx) (a) : (f - const a).Cvx := by
  rw [sub_eq_add_neg]
  exact hf.add (cvx_const (-a))

lemma Cvx.smul (hf : f.Cvx) (ha : 0 ≤ a) : (a • f).Cvx := by
  induction hf using Cvx.induction with
  | pair p => rw [← Pair.pl_smul]; exact Pair.cvx _
  | sup _ _ _ _ h k =>
    convert h.sup k
    ext; exact mul_max_of_nonneg _ _ ha

lemma Cvx.preScale (hf : f.Cvx) (a) : (f.preScale a).Cvx := by
  induction hf using Cvx.induction with
  | pair p =>
    convert (Pair.mk (a • p.site) p.b).cvx
    ext
    simp [Pair.apply_def, real_inner_smul_left, real_inner_smul_right]
  | sup _ _ _ _ h k => exact h.sup k

lemma Cvx.rescale (hf : f.Cvx) (ha : 0 ≤ a) : (f.rescale a).Cvx :=
  (hf.preScale a).smul (inv_nonneg.mpr ha)

lemma Cvx.exists_pair_le (hf : f.Cvx) (P : Plane) :
    ∃ p : Pair, p.pl ≤ f ∧ p P = f P := by
  obtain ⟨s, hs, rfl⟩ := hf
  rw [sup'_apply]
  obtain ⟨p,hp,e⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
  exact ⟨p, Finset.le_sup' _ hp, e.symm⟩

/-! ### Recession -/

open Filter Topology

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Match
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching affine pairs

For finite sets of pairs `s` and `t`, Fourier--Motzkin elimination supplies a
finite set of matches in the convex hulls (`Pair.matching`). Any upper bound on
the matched evaluations at `X` can be realized as an upper bound for all
`p ∈ s`, `q ∈ t` on a common splitting `P + Q = X` of the momentum. We'll use it
both for exact infimal convolution and to recognize affine minorants of finite
maxima (needed to interpolate taps).
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


namespace Pair

variable {s : Finset Pair}

/-- Any pair below an envelope is dominated by interpolation in the convex
hull (same site, possibly lower intercept). -/
lemma dominated_of_le {a : Pair} (hs : s.Nonempty) (ha : a.pl ≤ s.sup' hs Pair.pl) :
    ∃ p ∈ convexHull ℝ (s : Set Pair), p.site = a.site ∧ a.b ≤ p.b := by
  let q : Pair := ⟨a.site, -a.b⟩
  obtain ⟨u, hu, elim⟩ := matching s {q}
  -- If all matches cost at most `r` at zero, then `0 ≤ r` by elimination.
  have h (r) (hr : ∀ x ∈ u, x.1 0 + x.2.b ≤ r) : 0 ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim 0 r hr
    have he : Q = -P := by linear_combination (norm := abel) e
    subst Q
    have hp := ha P
    rw [PL.sup'_apply] at hp
    obtain ⟨p, hp', hp⟩ := (Finset.le_sup'_iff hs).mp hp
    specialize h p hp' q (Finset.mem_singleton_self _)
    have : q (-P) = -a P := by simp [q, apply_def] <;> ring
    rw [this] at h
    change a P ≤ p P at hp
    linarith only [h, hp]
  have hn : u.Nonempty := by
    by_contra hempty
    specialize h (-1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    linarith
  obtain ⟨x, hx, hmax⟩ := u.exists_max_image (fun x => x.1 0 + x.2.b) hn
  specialize h _ hmax
  obtain ⟨h₁, h₂, he⟩ := hu x hx
  have hq : x.2 = q := by simpa using h₂
  rw [hq] at h he
  exact ⟨_, h₁, he, sub_nonneg.mp (by simpa [q, sub_eq_add_neg] using h)⟩

lemma mem_of_le {A : Set Pair} (hA : Convex ℝ A)
    (down : ∀ x a b, b ≤ a → Pair.mk x a ∈ A → Pair.mk x b ∈ A)
    (hs : s.Nonempty) (h : (s : Set Pair) ⊆ A)
    {p : Pair} (hp : p.pl ≤ s.sup' hs Pair.pl) : p ∈ A := by
  obtain ⟨q, hq, e, hb⟩ := dominated_of_le hs hp
  apply down p.site q.b p.b hb
  rw [← e]
  exact convexHull_min h hA hq

lemma pl_le_iff (p q : Pair) :
    p.pl ≤ q.pl ↔ p.site = q.site ∧ p.b ≤ q.b := by
  constructor
  · intro h
    obtain ⟨r, hr, he, hb⟩ := dominated_of_le (a := p) (Finset.singleton_nonempty q) (by simpa)
    have : r = q := by simpa using hr
    subst r
    exact ⟨he.symm, hb⟩
  · rintro ⟨he, hb⟩ P
    simpa [apply_def, he]

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_TapPL
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tap/read calculus

Elementary sums and powers of reads and tapped reads. In particular in
characteristic `p`, we can raise an arbitrary read to a `p`-power.
Also, closure of tapped reads under maxima and products.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R L X : Type} [CommRing R] {T : Bose R L X}
  {x y : Signal R L X} {f g : PL} {ι : Type*}

/-! ## Sums and comparisons -/

lemma Read.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Read x (f i)) : T.Read x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h

namespace Tapped

lemma smul (hx : T.Tapped x f) (r : R) : T.Tapped (r • x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).smul r⟩

/-- A tapped read implies a read. -/
lemma read (hx : T.Tapped x f) : T.Read x f := by
  obtain ⟨⟨s, hs, rfl⟩, h⟩ := hx
  exact .sup' hs fun _ ha => .tap (h _ (Finset.le_sup' _ ha))

end Tapped

/-! ## Powers -/

lemma Taps.one (s : Plane) : T.Taps 1 ⟨s, 0⟩ := by
  rw [← map_one (Signal.C (R := R) (L := L) (X := X))]
  exact .has fun _ _ _ => rfl

lemma Taps.pow {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) ⟨a.site, n * a.b⟩ := by
  induction n with
  | zero => simpa using Taps.one (T := T) a.site
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma Taps.pow_rescale {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) (a.rescale (n : ℝ)⁻¹) := by
  simpa only [Pair.rescale, div_inv_eq_mul, mul_comm] using hx.pow n

lemma Tapped.pow (hx : T.Tapped x f) {n : ℕ} (hn : 0 < n) :
    T.Tapped (x ^ n) (f.rescale (n : ℝ)⁻¹) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hx.1.rescale (by positivity), fun a ha => ?_⟩
  have ha' := PL.rescale_mono _ h.le ha
  simp only [← Pair.pl_rescale _ h.ne', PL.rescale_rescale, inv_mul_cancel₀ h.ne',
    PL.rescale_one] at ha'
  simpa only [Pair.rescale_rescale, mul_inv_cancel₀ h.ne', Pair.rescale_one] using
    (hx.2 _ ha').pow_rescale n

/-! ## Maxima and products of tapped reads -/

lemma Taps.tapped {a : Pair} (hx : T.Taps x a) : T.Tapped x a.pl := by
  refine ⟨a.cvx, fun b hb => ?_⟩
  obtain ⟨e, h⟩ := (b.pl_le_iff a).mp hb
  change T.Taps x ⟨b.site, b.b⟩
  rw [e]
  exact hx.lower h

/-- A finite set of taps gives all taps under the corresponding profile.
Uses the downward convex hull characterization. -/
lemma tapped_sup'_pl {s : Finset Pair} (hs : s.Nonempty) (h : ∀ a ∈ s, T.Taps x a) :
    T.Tapped x (s.sup' hs Pair.pl) :=
  ⟨PL.cvx_sup'_pl hs, fun _ ha =>
    Pair.mem_of_le (A := {a | T.Taps x a})
      (fun _ ha _ hb _ _ => Taps.convex ha hb)
      (fun _ _ _ hab ha => Taps.lower ha hab) hs (fun {_} => h _) ha⟩

lemma Tapped.sup (hf : T.Tapped x f) (hg : T.Tapped x g) :
    T.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)

lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Tapped x (f i)) : T.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Universal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal properties of Bose system constructions

Embeddings out of a system extended by new rows or taps are specified
simply by exhibiting an embedding of the old system and the corresponding
rows or taps in the target system.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X Y Z J : Type} [CommRing R] [Finite J]
  {T : Bose R L X} {U : Bose R L Y}

lemma addRows_embeds_iff {r : Z → Pair} {e : X ⊕ Z → Y} (he : Function.Injective e) :
    (T.addRows r).Embeds U e ↔
      T.Embeds U (e ∘ Sum.inl) ∧ ∀ z, U.row (e (.inr z)) = r z :=
  ⟨fun h => ⟨(T.embeds_addRows r).trans h, fun z => h.row (.inr z)⟩,
    fun h => h.1.addRows he h.2⟩

lemma addTaps_embeds_iff {b : J → Pair} {z : J → Signal R L X} {e : X → Y} :
    (T.addTaps b z).Embeds U e ↔
      T.Embeds U e ∧ ∀ j, U.Taps (Signal.rename e (z j)) (b j) :=
  ⟨fun h => ⟨(T.embeds_addTaps b z).trans h, fun j => h.tap (.inr j)⟩,
    fun h => h.1.addTaps h.2⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Data
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison parameters

In the chapter "Frobenius and the pressure of a product", the phase argument
has a marker variable. We implement its accounting with an actual element of the
priced field at the desired valuation. In addition to the root `pi`, we adjoin
a root `s` with valuation `-(p-1) / p²`. The phases used will all have exponents with
zero constant term in the rows. Thus the exponential weight is well-defined over `K`
as a formal series **in the rows alone**, with no formal marker.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace LocalData

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} (D : LocalData R K p)

theorem beta_pos [Fact p.Prime] : 0 < D.beta := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact mul_pos (mul_pos D.pos (div_pos (sub_pos.mpr hp) (pow_pos (lt_trans zero_lt_one hp) _)))
    (Real.log_pos hp)

section
variable [CharZero K]

theorem coeff_exp (n j : ℕ) :
    PowerSeries.coeff j (D.exp n) = D.coeff j * (D.s ^ n) ^ j := by
  simp only [exp, coeff, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_pow, map_div₀,
    map_one, map_natCast]
  ring

variable [Fact p.Prime]

theorem pi_ne_zero : D.pi ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have h' := D.pi_spec
  rw [h, zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne'] at h'
  exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm

theorem coeff_ne_zero (j : ℕ) : D.coeff j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ D.pi_ne_zero) (Nat.cast_ne_zero.mpr j.factorial_ne_zero)

theorem s_ne_zero : D.s ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have h' := D.s_spec
  rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h'
  exact pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm

end

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local comparison and paired rows

We need pressure comparison only up to o(1), uniformly over admissible
pairs of prices. This file also states the paired-rows cancellation law
(`PairedLaw`). Paired rows are used in the two-sided product rule of the
certificate argument.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

namespace Rel

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} {D : LocalData R K p}
  {f g f' g' : Pricing R K → ℝ → EReal}

lemma mono (h : D.Rel f g)
    (hl : ∀ t P H, D.Admissible t P H → f' P t ≤ f P t)
    (hr : ∀ t P H, D.Admissible t P H → g H t ≤ g' H t) :
    D.Rel f' g' := by
  intro ε he
  filter_upwards [h ε he] with t ht P H ha
  exact (hl t P H ha).trans ((ht P H ha).trans (add_le_add_left (hr t P H ha) _))

lemma sub (h : D.Rel f g) (d : ℝ → ℝ) :
    D.Rel (fun P t => f P t - d t) (fun H t => g H t - d t) := by
  intro ε he
  filter_upwards [h ε he] with t ht P H ha
  simp only [sub_eq_add_neg]
  rw [add_right_comm]
  exact add_le_add_left (ht P H ha) _

end Rel
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Masks for symmetric-algebra pressures

Masks are auxiliary independent rows with taps. When applied
to a signal they provide a decomposition into shares (each a polynomial),
tapped according to the respective clause profiles.

Here are bare masks and their profile calculus, independent of the signal.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Mask

variable (M : Mask)


lemma profile_le_side (y : M.Y) : M.profile ≤ M.sideProfile y :=
  finInf_le M.clause (some y)

lemma side_le (y : M.Y) (j : M.J y) :
    (M.side y j).pl ≤ M.sideProfile y :=
  le_finSup (fun j => (M.sideFacet y j).pl) (some j)

end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Apply
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying masks

Adding one mask or a finite family to a Bose system. When adding
a family, the inputs of the masks must all be signals of the original
system (hence no input depends on the new rows of another mask).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X α : Type} [CommRing R]

namespace Mask

variable (M : Mask)

lemma sum_share (j : M.Y → X) (z : Signal R L X) :
    ∑ c, M.share j z c = z := by
  rw [Fintype.sum_option]
  simp

end Mask

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Cancel
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mask cancellation in thermal comparisons
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ} [Finite L] [Finite X]
    {D : LocalData R K p} {T : Bose R L X} [Mask.Law]

/-- Cancel a mask below an existing read. -/
lemma mask_cancel {M : Mask} {η : Signal R L X} {h : PL}
    (ht : T.Read η h) (hM : ∀ P, M.profile P < h P) {w : BoseWeight K L X}
    (hb : D.Balanced (T.mask M η) (BoseWeight.rename Sum.inl w)) :
    D.Balanced T w := by
  refine Rel.mono (Rel.sub hb M.dummy) (fun t P _ ha => ?_) (fun t _ H ha => ?_)
  · rw [EReal.le_sub_iff_add_le (by simp) (by simp)]
    exact Mask.Law.lower _ _ ha.pos _ _ _
  · rw [EReal.sub_le_iff_le_add (by simp) (by simp)]
    refine (Mask.Law.upper _ _ ha.pos _ _ ht (hM 0)).trans ?_
    have he (P) : (M.profile P - h P)⁺ = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr (hM P).le)
    simp [he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Diagonal
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_block _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_i _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_j _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_x _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_y _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lossless diagonal maps
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {L K X I Y J : Type} [Field K] [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
    {v : AbsoluteValue K ℝ} {p : PlanePrice v}

/-- If the factors in a diagonal map are invertible and the scores
exact, we have equality of pressures. -/
lemma Laws.diagonal_eq (h : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hn : ∀ d, u d ≠ 0)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center = a.label.center)
    (hc : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    (hs : ∀ e, b.score e + Real.log (v (u (r e))) = a.score (r e)) :
    b.pressure p = a.pressure p := by
  apply le_antisymm
  · simpa using h.diagonal a b r u hu hr hl.le hc (η := 0) (by simp [hs])
  rw [← add_zero (b.pressure p), ← EReal.coe_zero]
  refine h.diagonal b a r.symm (fun e => (u (r e))⁻¹) ?_ ?_ hl.ge ?_ ?_
  · rw [hr]; exact (hu.comap r).hom invMonoidHom
  · ext; simp only [hr, View.rel_comap, AddEquiv.apply_symm_apply]
  · intro l d; simp [hc, hn]
  · intro d _; simpa using (hs (r.symm d)).ge

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Approx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Perturbation into masks

A mask approximates any finite nonempty minimum of PL profiles from
strictly below, with each clause itself dominating its assigned target (minus
the same error). This controls which profile belongs to each share,
needed for splitting using a mask.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable {ι : Type} [Finite ι] [Nonempty ι] {ε : ℝ}

private theorem exists_approx_cvx (f : ι → PL) (hf : ∀ i, (f i).Cvx) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  -- Obtain a support pair exact at zero for each profile.
  choose p hp hzero using fun i => (hf i).exists_pair_le 0
  simp only [Pair.apply_zero] at hzero
  -- Realize each profile minus ε by taps. Include a side clause for
  -- every profile, giving the row an intercept bonus ε/2.
  choose s hs heq using fun i => (hf i).sub_const ε
  have bound i (j : s i) : j.val.pl ≤ f i - PL.const ε := by
    rw [heq]
    exact Finset.le_sup' _ j.prop
  obtain ⟨a, ha⟩ := exists_eq_finInf (fun i => f i 0)
  let := Fintype.ofFinite ι
  let M : Mask :=
    { Y := ι
      I := s a
      J := fun y => s y
      nonemptyI := (hs a).to_subtype
      row := fun y => p y - ⟨0, ε / 2⟩
      head := fun j => j
      side := fun _ j => j
      head_lt := by
        intro j y
        have hj := bound a j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith [finInf_le (fun i => f i 0) y]
      side_lt := by
        intro y j
        have hj := bound y j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith }
  -- The set of taps guarantees the clause has the required lower bound.
  refine ⟨M, fun c => c.elim a id, ?_, ?_⟩
  · intro c
    suffices f (c.elim a id) - PL.const ε ≤ M.clause c by exact this
    cases c with
    | none =>
      change f a - PL.const ε ≤ M.headProfile
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.head_le ⟨j, hj⟩
    | some y =>
      change f y - PL.const ε ≤ M.sideProfile y
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.side_le y ⟨j, hj⟩
  -- Test just side clause i for the upper bound on profile i.
  · intro i x
    refine (M.profile_le_side i x).trans_lt ?_
    rw [sideProfile, PL.finSup_apply, finSup_lt_iff]
    rintro (_ | j)
    · change (p i - ⟨0, ε / 2⟩) x < f i x
      simpa using (sub_lt_self (p i x) (half_pos hε)).trans_le (hp i x)
    · exact (bound i j x).trans_lt (sub_lt_self _ hε)

/-- Mask approximation with simultaneous targets and control of every clause.

For each clause `c`, select an input profile index `π c`; the clause
achieves at least this target minus `ε`. On the other hand the overall
mask profile is strictly below *every* input profile. -/
theorem exists_approx (f : ι → PL) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  -- Apply convex approximation to all clauses of all the inputs.
  choose s hs hc heq using fun i => (f i).exists_inf'_cvx
  have : Nonempty (Σ i, s i) := by
    let i := Classical.arbitrary ι
    exact ⟨⟨i, (hs i).to_subtype.some⟩⟩
  let g : (Σ i, s i) → PL := fun j => j.2
  obtain ⟨M, π, hlo, hhi⟩ := exists_approx_cvx g (fun j => hc j.1 _ j.2.prop) hε
  refine ⟨M, fun c => (π c).1, ?_, ?_⟩
  · have h (j : Σ i, s i) : f j.1 ≤ g j := by
      rw [heq]
      exact Finset.inf'_le id j.2.prop
    exact fun c x => le_trans (sub_le_sub_right (h (π c) x) ε) (hlo c x)
  · intro i x
    rw [heq, PL.inf'_apply, Finset.lt_inf'_iff]
    exact fun k hk => hhi ⟨i, k, hk⟩ x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Embedding
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applied masks and their universal property

The predicate `M.Applied T j z` expresses that the system `T` has the
rows and taps associated to applying mask `M` to signal `z`, with
rows indexed by `j`. In this file we use it to characterize embeddings
out of `T.mask M z` or `T.masks M z`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Z α : Type} [CommRing R] [Finite α]

namespace Mask

variable (M : Mask)

lemma rename_share (f : X → Z) (j : M.Y → X) (z : Signal R L X) (c : Option M.Y) :
    Signal.rename f (M.share j z c) = M.share (f ∘ j) (Signal.rename f z) c := by
  cases c <;> simp

lemma rename_tapSig (f : X → Z) (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    Signal.rename f (M.tapSig j z i) = M.tapSig (f ∘ j) (Signal.rename f z) i := by
  cases i
  · exact M.rename_share f j z none
  · exact Signal.rename_var f _

namespace Applied

variable {M} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X} (h : M.Applied T j z)

include h

lemma head (i : M.I) : T.Taps (M.share j z none) (M.head i) :=
  h.tap (.inl i)

lemma side (y : M.Y) (i : M.J y) : T.Taps (Signal.var (j y)) (M.side y i) :=
  h.tap (.inr ⟨y, i⟩)

lemma sideFacet (y : M.Y) (i : Option (M.J y)) :
    T.Taps (Signal.var (j y)) (M.sideFacet y i) := by
  cases i with
  | none => rw [sideFacet_none, ← h.row]; exact .row _
  | some i => exact h.side y i

end Applied
end Mask

namespace Bose

lemma mask_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : Mask} {z : Signal R L X} {f : X ⊕ M.Y → Z}
    (hf : Function.Injective f) :
    (T.mask M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      M.Applied U (f ∘ Sum.inr) (Signal.rename (f ∘ Sum.inl) z) := by
  simp only [mask, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc]
  exact and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩

variable (T : Bose R L X)

lemma embeds_mask (M : Mask) (z : Signal R L X) :
    T.Embeds (T.mask M z) Sum.inl :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).1

lemma applied_mask (M : Mask) (z : Signal R L X) :
    M.Applied (T.mask M z) Sum.inr (Signal.rename Sum.inl z) :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).2

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Read
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading from applied masks

For each clause we can read its share at the corresponding profile,
indeed by taps because the clause is convex. Thus we can read
the input signal at the whole mask profile.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R]

namespace Mask.Applied

variable {M : Mask} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X}
  (h : M.Applied T j z)

include h

lemma tappedShare (c : Option M.Y) :
    T.Tapped (M.share j z c) (M.clause c) := by
  cases c with
  | none => exact Bose.Tapped.finSup fun i => (h.head i).tapped
  | some y => exact Bose.Tapped.finSup fun i => (h.sideFacet y i).tapped

end Mask.Applied

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Exp
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential under addition for formal power series
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open PowerSeries

open scoped MvPowerSeries.WithPiTopology

private lemma nonarch_of_linear (A : Type*) [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsLinearTopology A A] : NonarchimedeanRing A where
  is_nonarchimedean U hU := by
    obtain ⟨N, hN, h⟩ := (IsLinearTopology.hasBasis_open_submodule A).mem_iff.mp hU
    exact ⟨⟨N.toAddSubgroup, hN⟩, h⟩

private lemma sum_mul {A : Type*} [CommRing A] [UniformSpace A]
    [IsTopologicalRing A] [IsUniformAddGroup A] [IsLinearTopology A A] [T2Space A]
    {f g : PowerSeries A} {s t u : A}
    (sf : HasSum (fun n => coeff n f) s) (sg : HasSum (fun n => coeff n g) t)
    (su : HasSum (fun n => coeff n (f * g)) u) : u = s * t := by
  have := nonarch_of_linear A
  have h := sf.summable.mul_of_nonarchimedean sg.summable
  rw [← su.tsum_eq, ← sf.tsum_eq, ← sg.tsum_eq,
    sf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal sg.summable h]
  simp only [coeff_mul]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {σ : Type*}

private lemma exp_sum [UniformSpace R] [DiscreteUniformity R]
    {f : MvPowerSeries σ R} (hf : HasSubst f) :
    HasSum (fun n => coeff n (rescale f (exp (MvPowerSeries σ R))))
      (subst f (exp R)) := by
  rw [← coe_substAlgHom hf, substAlgHom_eq_aeval]
  convert! hasSum_aeval hf.hasEval (exp R) using 1
  all_goals try with_reducible_and_instances rfl
  ext n : 1
  rw [coeff_rescale, ← map_exp (algebraMap R (MvPowerSeries σ R)), coeff_map,
    Algebra.smul_def, mul_comm]

/-- Exponential of a sum, obtained by the Cauchy product in the coefficientwise topology
with discrete coefficient ring. -/
theorem subst_exp_add {f g : MvPowerSeries σ R} (hf : HasSubst f) (hg : HasSubst g) :
    subst (f + g) (exp R) = subst f (exp R) * subst g (exp R) := by
  let : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  apply sum_mul (f := rescale f (exp (MvPowerSeries σ R)))
    (g := rescale g (exp (MvPowerSeries σ R))) (exp_sum hf) (exp_sum hg)
  rw [exp_mul_exp_eq_exp_add]
  exact exp_sum (hf.add hg)

omit [Algebra ℚ R] in
theorem subst_rescale (r : R) {f : MvPowerSeries σ R} (hf : HasSubst f)
    (g : PowerSeries R) :
    subst f (rescale r g) = subst (r • f) g := by
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' r) hf, subst_smul hf, subst_X hf]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Valuation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Legendre estimates for local comparison

We state the bounds on **logarithmic charges** used in mask exchange. Uniformity
about which place lies over the prime is important here: the hot price (including
the absolute value) may vary with `t`, with our control coming entirely from its value
on the rational integer `p`.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {p : ℕ}

section
variable {K : Type*} [Field K]

/-! ## Restriction of a hot absolute value -/

lemma av_natCast_of_not_dvd (hp : p.Prime) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hv' : v p < 1) {n : ℕ} (hn : ¬p ∣ n) : v n = 1 := by
  refine le_antisymm (hv.apply_natCast_le_one) ?_
  by_contra! hvn
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  have h : (a : K) * p + (b : K) * n = 1 := by
    simpa using congrArg (fun z : ℤ => (z : K)) hab
  apply lt_irrefl (1 : ℝ)
  calc
    1 = v ((a : K) * p + (b : K) * n) := by rw [h, map_one]
    _ ≤ max (v ((a : K) * p)) (v ((b : K) * n)) := hv _ _
    _ < 1 := by
      simp only [map_mul, max_lt_iff]
      have hbnd (z : ℤ) : v z ≤ 1 :=
        hv.apply_intCast_le_one
      exact ⟨(mul_le_of_le_one_left (v.nonneg _) (hbnd a)).trans_lt hv',
        (mul_le_of_le_one_left (v.nonneg _) (hbnd b)).trans_lt hvn⟩

variable [hp : Fact p.Prime]

lemma av_natCast {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    {n : ℕ} (hn : n ≠ 0) : v n = v p ^ padicValNat p n := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, map_mul, av_natCast_of_not_dvd hp.out hv hv'
    (Nat.not_dvd_ordCompl hp.out hn), mul_one, Nat.cast_pow, map_pow,
    Nat.factorization_def _ hp.out]

end

variable [hp : Fact p.Prime]

/-! ## Legendre defect -/

lemma defect_nonneg (j : ℕ) : 0 ≤ defect p j := by
  by_cases hj : j = 0
  · simp [hj, defect]
  unfold defect
  rw [sub_nonneg, le_div_iff₀' (sub_pos.mpr (by exact_mod_cast hp.out.one_lt) :
    0 < (p : ℝ) - 1)]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le]
  exact_mod_cast (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj).le

/-! ## Charges of the roots and exponential -/

variable {R K : Type} [CommRing R] [Field K] (D : LocalData R K p)

lemma log_pi (v : AbsoluteValue K ℝ) :
    Real.log (v D.pi) = Real.log (v p) / ((p : ℝ) - 1) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  apply (eq_div_iff (sub_pos.mpr h).ne').mpr
  rw [mul_comm]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le,
    ← Real.log_pow, ← map_pow, D.pi_spec, v.map_neg]

lemma log_s (v : AbsoluteValue K ℝ) :
    Real.log (v D.s) = -Real.log (v p) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h := congrArg (fun x => Real.log (v x)) D.s_spec
  simp only [map_pow, Real.log_pow, map_inv₀, Real.log_inv, Nat.cast_sub hp.out.one_lt.le,
    Nat.cast_one, Nat.cast_pow] at h
  field_simp
  linarith only [h]

lemma log_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    Real.log (v (D.coeff j)) = defect p j * Real.log (v p) := by
  rw [coeff, map_div₀, Real.log_div (v.pos (pow_ne_zero _ D.pi_ne_zero)).ne'
    (v.pos (Nat.cast_ne_zero.mpr j.factorial_ne_zero)).ne', map_pow,
    av_natCast hv hv' j.factorial_ne_zero, Real.log_pow, Real.log_pow, log_pi, defect]
  ring

lemma av_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    v (D.coeff j) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), D.log_coeff hv hv']
  exact mul_nonpos_of_nonneg_of_nonpos (defect_nonneg _) (Real.log_nonpos (v.nonneg _) hv'.le)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_ArtinHasse
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Artin–Hasse integrality

We prove the integrality using the Dwork criterion rather than the Euler product.
-/

noncomputable section
open PowerSeries

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## The Dwork criterion -/

section Criterion

private lemma coeff_mul_leading {K : Type*} [CommRing K] (n : ℕ) (f g : PowerSeries K)
    (hz : ∀ i < n, coeff i f = 0) :
    coeff n (f * g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hij hn
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [hz, zero_mul]
    simp only [Ne, Prod.mk.injEq] at hn
    change i < n
    omega

private lemma expand_zmod (f : PowerSeries (ZMod p)) :
    expand p hp.out.ne_zero f = f ^ p := by
  have h : map (frobenius (ZMod p) p) (expand p hp.out.ne_zero f) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p hp.out.ne_zero
  rw [Subsingleton.elim (frobenius (ZMod p) p) (RingHom.id _), map_id] at h
  exact h

/-- Evaluate the error of a partial solution to the functional equation.
At the next coefficient, the expansion part still matches and the mismatch
comes from taking the p-th power. -/
private lemma coeff_error {K : Type*} [CommRing K] {f g t : PowerSeries K}
    (h0 : constantCoeff f = 1)
    (heq : expand p hp.out.ne_zero f * g = f ^ p)
    {n : ℕ} (hn : 0 < n)
    (hl : ∀ i < n, coeff i (f - t) = 0) :
    coeff n (expand p hp.out.ne_zero t * g - t ^ p) = coeff n (f - t) * p := by
  have hz (i : ℕ) (hi : i ≤ n) : coeff i (expand p hp.out.ne_zero (f - t)) = 0 := by
    rw [coeff_expand]
    exact ite_eq_right_iff.mpr fun _ =>
      hl _ ((Nat.div_le_div_right hi).trans_lt (Nat.div_lt_self hn hp.out.one_lt))
  have h : coeff n (expand p hp.out.ne_zero (f - t) * g) = 0 := by
    rw [coeff_mul_leading _ _ _ (fun i hi => hz i hi.le), hz n le_rfl, zero_mul]
  rw [map_sub, sub_mul, heq, map_sub, sub_eq_zero] at h
  have ht : constantCoeff t = 1 := by
    symm
    simpa [sub_eq_zero, h0] using hl 0 hn
  rw [map_sub, ← h, ← map_sub, ← (Commute.all f t).mul_geom_sum₂,
    coeff_mul_leading _ _ _ hl]
  simp [h0, ht]

/-- Dwork criterion: suppose `f` has constant term 1 over `K`, `A` has
residue field `𝔽_p` modulo `p`, and
`f(T)^p / f(T^p)` comes from `1 + p A[[T]]`.
Then every coefficient of `f` comes from `A`. -/
private theorem dwork {K A : Type*} [Field K] [CharZero K] [CommRing A]
    (φ : A →+* K) (r : A →+* ZMod p)
    (hr : ∀ a, r a = 0 → (p : A) ∣ a)
    {f : PowerSeries K} {g : PowerSeries A}
    (hg : map r g = 1)
    (h0 : constantCoeff f = 1)
    (heq : expand p hp.out.ne_zero f * map φ g = f ^ p)
    (n : ℕ) :
    ∃ a, φ a = coeff n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨1, by simp [h0]⟩
    -- Lift the preceding coefficients.
    let t : PowerSeries A := mk fun i => if hi : i < n then (ih i hi).choose else 0
    have ht (i) (hi : i < n) : coeff i (f - map φ t) = 0 := by
      simp only [map_sub, coeff_map, t, coeff_mk, dite_eq_left hi, (ih i hi).choose_spec, sub_self]
    -- The error over A vanishes mod p by Frobenius.
    let E := expand p hp.out.ne_zero t * g - t ^ p
    have hE : map r E = 0 := by
      rw [show E = _ - _ from rfl, map_sub, map_mul, hg, map_pow, map_expand, expand_zmod,
        mul_one, sub_self]
    obtain ⟨a, ha⟩ := hr (coeff n E) (by rw [← coeff_map, hE, map_zero])
    refine ⟨a, mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr hp.out.ne_zero) ?_⟩
    calc
      _ = coeff n (map φ E) := by rw [coeff_map, ha, map_mul, map_natCast]
      _ = _ := by
        unfold E
        rw [map_sub, map_mul, map_pow, map_expand, coeff_error h0 heq hn ht, mul_comm]
        simp [t]

end Criterion

/-! ## Functional equation of the Artin–Hasse exponential -/

variable {K : Type*} [Field K]

open scoped Classical in
lemma coeff_logSeries (q n : ℕ) :
    coeff n (logSeries K q) = if ∃ j : ℕ, n = q ^ j then (n : K)⁻¹ else 0 :=
  coeff_mk _ _

lemma constantCoeff_logSeries (q : ℕ) : constantCoeff (logSeries K q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logSeries]
  simp

lemma hasSubst_logSeries (q : ℕ) : HasSubst (logSeries K q) :=
  .of_constantCoeff_zero' (constantCoeff_logSeries q)

variable [CharZero K]

private lemma logSeries_eq :
    expand p hp.out.ne_zero (logSeries K p) + (p : K) • X = (p : K) • logSeries K p := by
  classical
  ext n
  rw [map_add, map_smul, map_smul, coeff_X]
  by_cases h : p ∣ n
  · have hn : n ≠ 1 := fun e => hp.out.not_dvd_one (e ▸ h)
    obtain ⟨m, rfl⟩ := h
    have he : (∃ j : ℕ, p * m = p ^ j) ↔ (∃ j : ℕ, m = p ^ j) := by
      constructor
      · rintro ⟨_ | j, hj⟩
        · rw [pow_zero] at hj; contradiction
        · rw [pow_succ'] at hj
          exact ⟨j, mul_left_cancel₀ hp.out.ne_zero hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j + 1, (pow_succ' ..).symm⟩
    rw [coeff_expand_mul, ite_eq_right hn, smul_zero, add_zero, coeff_logSeries, coeff_logSeries]
    simp only [he]
    split
    · rw [Nat.cast_mul, mul_inv, smul_eq_mul,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    · rw [smul_zero]
  · rw [coeff_expand_of_not_dvd _ _ _ h, zero_add, coeff_logSeries]
    by_cases hn : n = 1
    · subst n
      rw [ite_eq_left rfl, ite_eq_left ⟨0, (pow_zero _).symm⟩, Nat.cast_one, inv_one]
    · rw [ite_eq_right hn, ite_eq_right]
      rintro ⟨_ | j, rfl⟩
      · exact hn (pow_zero _)
      · exact h (dvd_pow_self _ (Nat.succ_ne_zero _))

private lemma series_eq :
    expand p hp.out.ne_zero (series K p) * rescale (p : K) (exp K) = (series K p) ^ p := by
  rw [series, ← subst_pow (hasSubst_logSeries _), exp_pow_eq_rescale_exp,
    subst_rescale _ (hasSubst_logSeries _), ← logSeries_eq,
    subst_exp_add (.of_constantCoeff_zero' (by rw [constantCoeff_expand,
      constantCoeff_logSeries])) (.smul_X' _), rescale_eq_subst, expand_apply,
      subst_comp_subst_apply (hasSubst_logSeries _) (.X_pow hp.out.ne_zero), expand_apply]

private lemma constantCoeff_series (q : ℕ) : constantCoeff (series K q) = 1 := by
  rw [series, constantCoeff_eq, constantCoeff_subst (hasSubst_logSeries _),
    finsum_eq_single _ 0]
  · simp
  · intro i hi
    rw [map_pow, ← constantCoeff_eq, constantCoeff_logSeries, zero_pow hi, smul_zero]

/-! ## Integrality -/

private lemma coeff_rescale_aux {A : Type*} [CommRing A] (φ : A →+* K) (r : A →+* ZMod p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : A))
    (n : ℕ) :
    ∃ a, φ a = coeff n (rescale (p : K) (exp K)) ∧ r a = coeff n 1 := by
  rw [coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, mul_one_div]
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, by simp⟩
  let k := n.factorial.factorization p
  let m := ordCompl[p] n.factorial
  have hk : k < n := (Nat.factorization_def _ hp.out).trans_lt
    (padicValNat_factorial_lt_of_ne_zero p hn.ne')
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp
    (hu m (Nat.not_dvd_ordCompl hp.out n.factorial_ne_zero))
  refine ⟨b * p ^ (n - k), ?_, ?_⟩
  · have h : n.factorial = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm,
      ← map_natCast φ, ← map_mul]
    rw [h, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc (m : A), hb, one_mul,
      ← pow_add, Nat.add_sub_of_le hk.le, map_pow, map_natCast]
  · rw [map_mul, map_pow, map_natCast, ZMod.natCast_self,
      zero_pow (Nat.sub_pos_of_lt hk).ne', mul_zero, coeff_one, ite_eq_right hn.ne']

private lemma coeff_lift {A : Type*} [CommRing A] (φ : A →+* K) (r : A →+* ZMod p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : A)) (hr : ∀ a, r a = 0 → (p : A) ∣ a)
    (n : ℕ) :
    ∃ a, φ a = coeff n (series K p) := by
  choose g h₁ h₂ using coeff_rescale_aux φ r hu
  have hg : map φ (mk g) = rescale (p : K) (exp K) := by
    ext i; rw [coeff_map, coeff_mk, h₁]
  refine dwork (g := mk g) φ r hr ?_ (constantCoeff_series _) ?_ n
  · ext i; rw [coeff_map, coeff_mk, h₂]
  · rw [hg, series_eq]

/-- Integrality of the Artin–Hasse exponential for an absolute value above `p`. -/
theorem integral {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (hv' : v p < 1) (n : ℕ) :
    v (coeff n (series K p)) ≤ 1 := by
  -- Use the lifting result with the localization of ℤ.
  let M : Submonoid ℤ :=
    { carrier := {z | v z = 1 ∧ IsUnit (z : ZMod p)}
      one_mem' := by simp
      mul_mem' := by
        rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨by rw [Int.cast_mul, map_mul, hx, hy, mul_one],
          by rw [Int.cast_mul]; exact hx'.mul hy'⟩ }
  let A := Localization M
  let φ : A →+* K :=
    IsLocalization.lift (M := M) (g := Int.castRingHom K) fun z => isUnit_iff_ne_zero.mpr <| by
      have h : v z.val = 1 := z.property.1
      exact fun he => zero_ne_one <| by rwa [show (z.val : K) = 0 from he, map_zero] at h
  let r : A →+* ZMod p :=
    IsLocalization.lift (M := M) (g := Int.castRingHom (ZMod p)) fun z => z.property.2
  have hu (m : ℕ) (hm : ¬p ∣ m) : IsUnit (m : A) := by
    have hm' : (m : ℤ) ∈ M := by
      constructor
      · rw [Int.cast_natCast]
        exact LocalData.av_natCast_of_not_dvd hp.out hv hv' hm
      · rw [Int.cast_natCast, isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
        exact hm
    simpa using IsLocalization.map_units A (⟨_, hm'⟩ : M)
  have hr (a) (ha : r a = 0) : (p : A) ∣ a := by
    obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj M a
    have hb : (p : ℤ) ∣ b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast r]
      simp only [eq_intCast] at h
      rw [← h, map_mul, ha, zero_mul]
    rw [← (IsLocalization.map_units A d).dvd_mul_right, h]
    simpa using map_dvd (algebraMap ℤ A) hb
  obtain ⟨a, ha⟩ := coeff_lift φ r hu hr n
  obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj M a
  have hvd : v (d.val : K) = 1 := d.property.1
  have he := congrArg (fun z => v (φ z)) h
  simp only [eq_intCast, map_mul, ha, map_intCast, hvd, mul_one] at he
  rw [he]
  exact hv.apply_intCast_le_one

end OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Charge
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local pricing charges
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [hp : Fact p.Prime]

namespace Admissible

variable {D : LocalData R K p} {P H : Pricing R K} {t : ℝ}

omit [Fact p.Prime] in
lemma integral (h : D.Admissible t P H) (r : R) : P.v (D.φ r) ≤ 1 := by
  rw [← h.hot_map]
  exact P.integral r

lemma hot_s (h : D.Admissible t P H) : Real.log (P.v D.s) = D.beta / t := by
  rw [D.log_s, h.hot, beta]
  ring

lemma lt_one (h : D.Admissible t P H) : P.v p < 1 := by
  by_contra! he
  refine not_lt.mpr (Real.log_nonneg he) ?_
  rw [h.hot]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt)))) h.pos

lemma coeff_le_one [CharZero K] (h : D.Admissible t P H) (j : ℕ) : P.v (D.coeff j) ≤ 1 :=
  D.av_coeff P.price.ultra h.lt_one j

omit [Fact p.Prime] in
lemma cold (h : D.Admissible t P H) (x : K) : Real.log (H.v x) = 0 := by
  classical
  rw [h.trivial]
  change Real.log (if x = 0 then 0 else 1) = 0
  split <;> simp

end Admissible

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Contraction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_block _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_i _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_j _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_x _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_y _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contracting a graded degree

If the view is retained on the remaining degrees, we can sum out a degree
provided its score covers any multiplier. This is the contraction used
to delete individual phases.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {K L X I Y J B : Type} [Field K] {v : AbsoluteValue K ℝ} {p : PlanePrice v}
  [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
  [TopologicalSpace K] [DiscreteTopology K]

/-- Degree contraction with diagonal factor.

The `HasSum` hypothesis just says the sum has finite support and the
expected value: we use the **discrete** topology on K. -/
theorem Laws.contract [AddCommMonoid B] (law : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J) (r : Deg X I ≃+ Deg Y J × B)
    (u : Deg X I → K) (hu : a.degreeView.Pure u)
    (hl : b.label.center ≤ a.label.center)
    (hr : b.degreeView.comap (fun d => (r d).1) ≤ a.degreeView)
    (hsum : ∀ l e, HasSum (fun i => a.coeff l (r.symm (e, i)) * u (r.symm (e, i)))
      (b.coeff l e))
    (hscore : ∀ e i, u (r.symm (e, i)) ≠ 0 →
      b.score e + Real.log (v (u (r.symm (e, i)))) ≤ a.score (r.symm (e, i))) :
    b.pressure p ≤ a.pressure p := by
  classical
  -- First pay for and insert the scalar multiplier.
  let a' := { a with
    score := (b.score.comp (AddMonoidHom.fst ..)).comp r.toAddMonoidHom
    coeff := fun l d => a.coeff l d * u d }
  have h₁ : a'.pressure p ≤ a.pressure p := by
    rw [← add_zero (a.pressure p), ← EReal.coe_zero]
    refine law.diagonal a a' (.refl _) u hu ?_ le_rfl (fun _ _ => rfl) ?_
    · rfl
    · rintro d
      change u d ≠ 0 → b.score (r d).1 + Real.log (v (u d)) ≤ a.score d + 0
      simpa using hscore (r d).1 (r d).2
  -- Now apply the indicator kernel.
  apply le_trans _ h₁
  let U : L → Deg X I → Deg Y J → ℕ := fun _ d e => if (r d).1 = e then 1 else 0
  let φ := Nat.castRingHom K
  have hs (l) (e) : HasSum (fun d => a'.coeff l d * φ (U l d e)) (b.coeff l e) := by
    let f (i) := r.symm (e, i)
    have hi : Function.Injective f := fun _ _ h => (Prod.mk.inj (r.symm.injective h)).2
    refine (hi.hasSum_iff ?_).mp ?_
    · intro d hd
      have hne : (r d).1 ≠ e := fun h =>
        hd ⟨(r d).2, by simp [f, ← h]⟩
      simp [U, hne]
    · simpa [Function.comp_def, f, U, a'] using hsum l e
  have hf (l) (e) := (hs l e).summable.hasFiniteSupport_of_discreteTopology
  rw [← add_zero (a'.pressure p), ← EReal.coe_zero]
  refine law.kernel a' b φ (fun _ => p.ultra.apply_natCast_le_one)
    U hl ?_ hf ?_ ?_
  · exact View.pure_eq b.degreeView_separates (fun _ _ _ h => hr h.2.1) (fun _ _ _ h => h.2.2)
  · intro l e
    rw [← (hs l e).tsum_eq, tsum_eq_finsum (hf l e)]
  · intro l d e h
    by_cases h' : (r d).1 = e
    · change b.score e ≤ b.score (r d).1 + 0
      rw [h', add_zero]
    · simp [U, h'] at h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Integral
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral series for an absolute value
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MvPowerSeries

variable {K σ : Type*} [Field K]

namespace IntegralSeries

variable {v : AbsoluteValue K ℝ} {x y : MvPowerSeries σ K}

lemma one : IntegralSeries v (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split <;> simp

private lemma sum_le_one (hv : IsNonarchimedean v) {ι : Type*} {f : ι → K} (s : Finset ι)
    (h : ∀ i, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 :=
  Finset.sum_induction f (fun x => v x ≤ 1)
    (fun a b ha hb => (hv a b).trans (max_le ha hb)) (by simp) (fun i _ => h i)

lemma mul (hv : IsNonarchimedean v) (hx : IntegralSeries v x) (hy : IntegralSeries v y) :
    IntegralSeries v (x * y) := by
  classical
  intro d
  rw [coeff_mul]
  refine sum_le_one hv _ fun _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hx _)).trans (hy _)

lemma pow (hv : IsNonarchimedean v) (hx : IntegralSeries v x) (n : ℕ) :
    IntegralSeries v (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hv hx

lemma smul (hx : IntegralSeries v x) {a : K} (ha : v a ≤ 1) :
    IntegralSeries v (a • x) := by
  intro d
  rw [map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) ha).trans (hx _)

lemma rename [Finite σ] {τ : Type*} (hv : IsNonarchimedean v) (hx : IntegralSeries v x)
    (e : σ → τ) : IntegralSeries v (rename e x) := by
  intro d
  rw [coeff_rename]
  exact sum_le_one hv _ fun _ => hx _

lemma univariate {f : PowerSeries K} :
    IntegralSeries v f ↔ ∀ n, v (PowerSeries.coeff n f) ≤ 1 := by
  refine ⟨fun h n => h _, fun h d => ?_⟩
  rw [show d = Finsupp.single () (d ()) by ext; simp]
  exact h _

lemma subst (hv : IsNonarchimedean v) (hx : IntegralSeries v x)
    (hx' : PowerSeries.HasSubst x) {f : PowerSeries K} (hf : IntegralSeries v f) :
    IntegralSeries v (PowerSeries.subst x f) := by
  intro d
  rw [PowerSeries.coeff_subst hx', finsum_eq_sum _ (PowerSeries.coeff_subst_finite hx' f d)]
  refine sum_le_one hv _ fun i => ?_
  rw [smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (univariate.mp hf i)).trans (hx.pow hv i d)

end IntegralSeries

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Dwork
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The Dwork slope

The Dwork splitting function is integral after scaling at the precise slope
`(p - 1)/p²`. Here we prove this as integrality of
`exp(π(S X - S^p X^p))` for local comparison data.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open PowerSeries

variable {R K : Type} [CommRing R] [Field K] [CharZero K] {p : ℕ} [hp : Fact p.Prime]
  (D : LocalData R K p) {v : AbsoluteValue K ℝ}

lemma integral_exp_zero (hv : IsNonarchimedean v) (hv' : v p < 1) :
    IntegralSeries v (D.exp 0) := by
  refine IntegralSeries.univariate.mpr fun j => ?_
  rw [D.coeff_exp, pow_zero, one_pow, mul_one]
  exact D.av_coeff hv hv' j

lemma av_p_mul_s_pow (hv' : v p < 1) {n : ℕ} (hn : n ≤ p) : v (p * D.s ^ n) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), map_mul,
    Real.log_mul (v.pos (Nat.cast_ne_zero.mpr hp.out.ne_zero)).ne'
      (v.pos (pow_ne_zero _ D.s_ne_zero)).ne',
    map_pow, Real.log_pow, D.log_s, neg_mul, mul_neg, ← sub_eq_add_neg,
    mul_left_comm (n : ℝ), ← mul_one_sub]
  refine mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.nonneg _) hv'.le) ?_
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [sub_nonneg, ← mul_div_assoc, div_le_one (sq_pos_of_pos hp0), sq]
  exact mul_le_mul (by exact_mod_cast hn) (by linarith)
    (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le)) hp0.le

/-! ## Coefficient bound for the log-tail -/

private lemma slope (w : AbsoluteValue K ℝ) :
    (p : ℝ) ^ 2 * Real.log (w (D.pi * D.s)) =
      Real.log (w D.pi) + 2 * Real.log (w p) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [map_mul, Real.log_mul (w.pos D.pi_ne_zero).ne' (w.pos D.s_ne_zero).ne',
    D.log_pi, D.log_s]
  have hp0 := lt_trans zero_lt_one hp1
  field_simp [(sub_pos.mpr hp1).ne']
  ring

omit [CharZero K] in
private lemma log_pi_nonpos (hv' : v p < 1) : Real.log (v D.pi) ≤ 0 := by
  rw [D.log_pi]
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.nonneg _) hv'.le)
    (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le))

private lemma av_alpha (hv' : v p < 1) : v (D.pi * D.s) ≤ 1 := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [← Real.log_nonpos_iff (v.nonneg _),
    ← mul_le_mul_iff_right₀ (sq_pos_of_pos hp0), slope]
  linarith only [log_pi_nonpos D hv', Real.log_nonpos (v.nonneg _) hv'.le]

private lemma slope_large (hv' : v p < 1) (j : ℕ) (hj : 2 ≤ j) :
    (p : ℝ) ^ j * Real.log (v (D.pi * D.s)) ≤
      Real.log (v D.pi) + j * Real.log (v p) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  induction j, hj using Nat.le_induction with
  | base => rw [slope, Nat.cast_ofNat]
  | succ j hj ih =>
    rw [pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)).trans ?_
    rw [mul_add, ← mul_assoc (p : ℝ) j]
    refine add_le_add ?_ (mul_le_mul_of_nonpos_right ?_ (Real.log_nonpos (v.nonneg _) hv'.le))
    · exact (mul_le_mul_of_nonpos_right (by linarith : 1 ≤ (p : ℝ))
        (log_pi_nonpos D hv')).trans_eq (one_mul _)
    · have hj' : 2 ≤ (j : ℝ) := by exact_mod_cast hj
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg j)]

private lemma av_term (hv' : v p < 1) (j : ℕ) (hj : 2 ≤ j) :
    v (D.pi⁻¹ * ((D.pi * D.s) ^ (p ^ j) * ((p : K) ^ j)⁻¹)) ≤ 1 := by
  have h1 := pow_ne_zero j (Nat.cast_ne_zero (R := K) |>.mpr hp.out.ne_zero)
  have h2 := pow_ne_zero (p ^ j) (mul_ne_zero D.pi_ne_zero D.s_ne_zero)
  rw [← Real.log_nonpos_iff (v.nonneg _), map_mul,
    Real.log_mul (v.pos (inv_ne_zero D.pi_ne_zero)).ne'
      (v.pos (mul_ne_zero h2 (inv_ne_zero h1))).ne',
    map_mul, Real.log_mul (v.pos h2).ne' (v.pos (inv_ne_zero h1)).ne',
    map_inv₀, map_inv₀, map_pow, map_pow, Real.log_inv, Real.log_inv,
    Real.log_pow, Real.log_pow, Nat.cast_pow]
  linarith only [slope_large D hv' j hj]

/-! ## Splitting function -/

private lemma coeff_p :
    (D.pi * D.s) ^ p * (p : K)⁻¹ = -(D.pi * D.s ^ p) := by
  have h : D.pi ^ p = -p * D.pi := by
    rw [← D.pi_spec, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  rw [mul_pow, h, ← div_eq_mul_inv, div_eq_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  ring

private lemma tail_integral (hv' : v p < 1) : IntegralSeries v (tail D) := by
  refine IntegralSeries.univariate.mpr fun n => ?_
  simp only [tail, principal, map_smul, map_sub, coeff_X, coeff_X_pow, smul_eq_mul,
    coeff_rescale, ArtinHasse.coeff_logSeries]
  by_cases hn : n = 1
  · subst n
    rw [ite_eq_left rfl, ite_eq_right hp.out.one_lt.ne, ite_eq_left ⟨0, (pow_zero _).symm⟩]
    simp
  by_cases hp' : n = p
  · rw [ite_eq_right hn, ite_eq_left hp', ite_eq_left ⟨1, hp'.trans (pow_one _).symm⟩,
      hp', coeff_p]
    simp
  rw [ite_eq_right hn, ite_eq_right hp', mul_zero, mul_zero, sub_zero, zero_sub, mul_neg, v.map_neg]
  split
  · next h =>
      obtain ⟨j, rfl⟩ := h
      rw [Nat.cast_pow]
      apply av_term D hv'
      match j with
      | 0 => exact (hn (pow_zero _)).elim
      | 1 => exact (hp' (pow_one _)).elim
      | _+2 => omega
  · simp

omit [CharZero K] [Fact p.Prime] in
private lemma coeff_zero_log :
    constantCoeff (rescale (D.pi * D.s) (ArtinHasse.logSeries K p)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
    ArtinHasse.constantCoeff_logSeries, mul_zero]

omit [CharZero K] in
private lemma hasSubst_tail : HasSubst (tail D) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [tail, principal, PowerSeries.smul_eq_C_mul, coeff_zero_log, hp.out.ne_zero]

/-- Splitting function at the chosen slope. -/
lemma dwork_integral (hv : IsNonarchimedean v) (hv' : v p < 1) :
    IntegralSeries v (subst ((D.pi * D.s) • (X : PowerSeries K)
      - (D.pi * D.s ^ p) • X ^ p) (PowerSeries.exp K)) := by
  have h : principal D = rescale (D.pi * D.s) (ArtinHasse.logSeries K p) + D.pi • tail D := by
    rw [tail, smul_smul, mul_inv_cancel₀ D.pi_ne_zero, one_smul, add_sub_cancel]
  change IntegralSeries v (subst (principal D) _)
  rw [h, subst_exp_add (.of_constantCoeff_zero' (coeff_zero_log D))
    ((hasSubst_tail D).smul' D.pi)]
  apply IntegralSeries.mul hv
  · have he : subst (rescale (D.pi * D.s) (ArtinHasse.logSeries K p)) (PowerSeries.exp K) =
        rescale (D.pi * D.s) (ArtinHasse.series K p) := by
      rw [rescale_eq_subst, rescale_eq_subst, ArtinHasse.series,
        subst_comp_subst_apply (ArtinHasse.hasSubst_logSeries _) (.smul_X' _)]
    rw [he]
    refine IntegralSeries.univariate.mpr fun n => ?_
    rw [coeff_rescale, map_mul, map_pow]
    exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) (av_alpha D hv'))).trans
      (ArtinHasse.integral hv hv' _)
  · rw [← subst_rescale _ (hasSubst_tail D)]
    have e := D.integral_exp_zero hv hv'
    rw [exp, pow_zero, mul_one] at e
    exact (tail_integral D hv').subst hv (hasSubst_tail D) e

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Good
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary properties of good weights

Integral weights satisfy the comparison by the sectorwise inequality and
are therefore good. Good weights stay good on extension by rows and taps
and on multiplication by integral factors.
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
  {D : LocalData R K p} {T : Bose R L X} {U : Bose R L Y} {w v : BoseWeight K L X}

lemma Integral.one : D.Integral (1 : BoseWeight K L X) :=
  fun {_ _ _} _ _ => IntegralSeries.one

lemma Integral.mul (hw : D.Integral w) (hv : D.Integral v) : D.Integral (w * v) :=
  fun {_ P _} ha l => (hw ha l).mul P.price.ultra (hv ha l)

variable [Finite X]

lemma Integral.rename (hw : D.Integral w) (e : X → Y) : D.Integral (BoseWeight.rename e w) :=
  fun {_ P _} ha l => (hw ha l).rename P.price.ultra e

variable [Finite L]

namespace Good

lemma balanced (h : D.Good T w) : D.Balanced T w := by
  simpa using h (.refl T) Integral.one

lemma rename [Finite Y] {e : X → Y} (h : D.Good T w) (he : T.Embeds U e) :
    D.Good U (BoseWeight.rename e w) := by
  intro Z _ V e' he' v hv
  rw [BoseWeight.rename_rename]
  exact h (he.trans he') hv

lemma mul (h : D.Good T w) (hi : D.Integral v) : D.Good T (w * v) := by
  intro Y _ U e he u hu
  rw [map_mul, mul_assoc]
  exact h he ((hi.rename e).mul hu)

/-- Combine a finite family of insertions preserving goodness. -/
lemma mul_prod {ι : Type*} {s : Finset ι} {z : ι → BoseWeight K L X} (h : D.Good T w)
    (hi : ∀ i ∈ s, ∀ v, D.Good T v → D.Good T (v * z i)) :
    D.Good T (w * ∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simpa
  | @insert _ _ ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc]
    rw [Finset.forall_mem_insert] at hi
    exact ih (hi.1 w h) hi.2

end Good
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Phase
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra of phases

Lemmas here are purely formal power series identities. We never need
analytic convergence of weights.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Y : Type} [CommRing R] {x y : Signal R L X}

namespace Signal

namespace Vanishes

lemma zero : Vanishes (0 : Signal R L X) := fun _ => map_zero _

lemma var (i : X) : Vanishes (var i : Signal R L X) := fun _ => MvPolynomial.constantCoeff_X _ _

lemma rename (hx : x.Vanishes) (e : X → Y) : (rename e x).Vanishes :=
  fun _ => by simp [rename_apply, hx _]

lemma add (hx : x.Vanishes) (hy : y.Vanishes) : (x + y).Vanishes :=
  fun _ => by simp [hx _, hy _]

lemma sub (hx : x.Vanishes) (hy : y.Vanishes) : (x - y).Vanishes :=
  fun _ => by simp [hx _, hy _]

lemma neg (hx : x.Vanishes) : (-x).Vanishes :=
  fun _ => by simp [hx _]

lemma mul_left (hy : y.Vanishes) (x : Signal R L X) : (x * y).Vanishes :=
  fun _ => by simp [hy _]

lemma mul_right (hx : x.Vanishes) (y : Signal R L X) : (x * y).Vanishes :=
  fun _ => by simp [hx _]

lemma smul (hx : x.Vanishes) (r : R) : (r • x).Vanishes := by
  rw [Algebra.smul_def]
  exact hx.mul_left _

lemma pow (hx : x.Vanishes) {n : ℕ} (hn : n ≠ 0) : (x ^ n).Vanishes :=
  fun _ => by simp [hx _, hn]

lemma sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, (z i).Vanishes) : (∑ i ∈ s, z i).Vanishes :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Vanishes

end Signal

namespace LocalData

open PowerSeries

variable {K : Type} [Field K] {p : ℕ} (D : LocalData R K p)

lemma image_apply (l : L) (x : Signal R L X) :
    D.image l x = ↑(Signal.map D.φ x l) := rfl

lemma image_rename [Finite X] (l : L) (e : X → Y) (x : Signal R L X) :
    D.image l (Signal.rename e x) = MvPowerSeries.rename e (D.image l x) := by
  rw [image_apply, image_apply, MvPowerSeries.rename_coe, Signal.map_rename, Signal.rename_apply]

lemma image_var (l : L) (i : X) : D.image l (Signal.var i) = MvPowerSeries.X i := by
  rw [image_apply, Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]

lemma hasSubst_image (hx : x.Vanishes) (l : L) : HasSubst (D.image l x) := by
  apply HasSubst.of_constantCoeff_zero
  rw [image_apply]
  change MvPolynomial.constantCoeff (Signal.map D.φ x l) = 0
  simp [Signal.map_apply, hx l]

variable [CharZero K] (n : ℕ)

lemma phase_apply (x : Signal R L X) (l : L) :
    D.phase n x l = subst (D.image l x) (D.exp n) := rfl

lemma phase_eq_exp (hx : x.Vanishes) (l : L) :
    D.phase n x l =
      subst ((D.pi * D.s ^ n) • D.image l x) (PowerSeries.exp K) :=
  subst_rescale _ (D.hasSubst_image hx l) _

lemma phase_add (hx : x.Vanishes) (hy : y.Vanishes) :
    D.phase n (x + y) = D.phase n x * D.phase n y := by
  funext l
  rw [Pi.mul_apply, D.phase_eq_exp n (hx.add hy), D.phase_eq_exp n hx, D.phase_eq_exp n hy,
    map_add, smul_add]
  exact subst_exp_add ((D.hasSubst_image hx _).smul' _) ((D.hasSubst_image hy _).smul' _)

@[simp]
lemma phase_zero : D.phase n (0 : Signal R L X) = 1 := by
  funext l
  rw [Pi.one_apply, D.phase_eq_exp n .zero, map_zero, smul_zero,
    subst_zero_eq_C_constantCoeff, constantCoeff_exp, map_one, map_one]

lemma phase_mul_neg (hx : x.Vanishes) : D.phase n x * D.phase n (-x) = 1 := by
  rw [← D.phase_add n hx hx.neg, add_neg_cancel, phase_zero]

lemma phase_sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, (z i).Vanishes) :
    D.phase n (∑ i ∈ s, z i) = ∏ i ∈ s, D.phase n (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    rw [D.phase_add n h.1 (.sum h.2), ih h.2]

lemma subst_phase (hx : x.Vanishes) (l : L) {z : X → MvPowerSeries Y K}
    (hz : MvPowerSeries.HasSubst z) :
    MvPowerSeries.subst z (D.phase n x l) =
      subst (MvPowerSeries.subst z (D.image l x)) (D.exp n) :=
  MvPowerSeries.subst_comp_subst_apply (D.hasSubst_image hx l).const hz _

lemma rename_phase [Finite X] (hx : x.Vanishes) (e : X → Y) :
    BoseWeight.rename e (D.phase n x) = D.phase n (Signal.rename e x) := by
  funext l
  rw [BoseWeight.rename_apply, MvPowerSeries.rename_eq_subst,
    D.subst_phase n hx _ (.X_comp _), ← MvPowerSeries.rename_eq_subst,
    ← image_rename, phase_apply]

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_PhaseIntegral
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.powers_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral phases

These are terminal cases of the reductions: valuation gain exactly
or more than compensating for the scaling.
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open PowerSeries

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

lemma Admissible.image {D : LocalData R K p} {t P H}
    (ha : D.Admissible t P H) (l : L) (x : Signal R L X) :
    IntegralSeries P.v (D.image l x) := by
  intro d
  rw [image_apply, Signal.map_apply]
  simp only [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  exact ha.integral _

variable [CharZero K] [hp : Fact p.Prime] (D : LocalData R K p) {x : Signal R L X}

/-- No gain needed. -/
lemma integral_phase_unscaled (hx : x.Vanishes) : D.Integral (D.phase 0 x) := by
  intro t P H ha l
  exact (ha.image l x).subst P.price.ultra (D.hasSubst_image hx l)
    (D.integral_exp_zero P.price.ultra ha.lt_one)

/-- An ordinary p-divisibility pays up to p units. -/
lemma integral_phase_divisible {n : ℕ} (hn : n ≤ p) (hx : x.Vanishes)
    (hd : (p : Signal R L X) ∣ x) : D.Integral (D.phase n x) := by
  intro t P H ha l
  have hi := D.integral_exp_zero P.price.ultra ha.lt_one
  rw [exp, pow_zero, mul_one] at hi
  have hs := (D.hasSubst_image hx l).smul' (D.s ^ n)
  rw [D.phase_eq_exp n hx, mul_smul, ← subst_rescale _ hs]
  refine IntegralSeries.subst P.price.ultra ?_ hs hi
  obtain ⟨y, rfl⟩ := hd
  rw [map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_comm]
  exact (ha.image l y).smul (D.av_p_mul_s_pow ha.lt_one hn)

/-- Dwork gain after signal substitution. -/
lemma integral_phase_frob (hx : x.Vanishes) :
    D.Integral (D.phase 1 x * D.phase p (-(x ^ p))) := by
  intro t P H ha l
  rw [Pi.mul_apply, D.phase_eq_exp 1 hx, D.phase_eq_exp p (hx.pow hp.out.ne_zero).neg,
    ← subst_exp_add ((D.hasSubst_image hx l).smul' _)
      ((D.hasSubst_image (hx.pow hp.out.ne_zero).neg l).smul' _),
    pow_one, map_neg, map_pow, smul_neg, ← sub_eq_add_neg]
  have h := D.hasSubst_image hx l
  have ha' := (ha.image l x).subst P.price.ultra h (D.dwork_integral P.price.ultra ha.lt_one)
  rw [subst_comp_subst_apply (.of_constantCoeff_zero' _) h, subst_sub h,
    subst_smul h, subst_smul h, subst_pow h, subst_X h] at ha'
  · exact ha'
  · simp [PowerSeries.smul_eq_C_mul, hp.out.ne_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Valid
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semantic invariant of a certificate

We will show a certificate implies validity: whenever paired with a test
signal at a suitable tapped profile, its phase can be inserted into any
good weight, obtaining a balanced weight. This implies even that the new
weight is good, by quantifying over tests also in larger systems.

Here we prove the easy rules (all but maximum, tap, read and two-sided
product).
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y}
  {D : LocalData R K p} {x y z η : Signal R L X} {f g : PL} {n : ℕ}

/-! ## Test signals -/

namespace Test

lemma mono (h : D.Test T n f η) (hle : f ≤ g) : D.Test T n g η := by
  obtain ⟨h0, _, ht, _, hδ, h⟩ := h
  exact ⟨h0, _, ht, _, hδ, fun P => (h P).trans (add_le_add_left (hle P) _)⟩

lemma rename (h : D.Test T n f η) (he : T.Embeds U e) :
    D.Test U n f (Signal.rename e η) := by
  obtain ⟨h0, _, ht, h⟩ := h
  exact ⟨h0.rename _, _, he.tapped ht, h⟩

lemma smul (h : D.Test T n f η) (r : R) : D.Test T n f (r • η) := by
  obtain ⟨h0, _, ht, h⟩ := h
  exact ⟨h0.smul _, _, ht.smul _, h⟩

/-- In testing an affine pair, there's a tap at the same site. -/
lemma of_pair {a : Pair} (h : D.Test T n a.pl η) :
    ∃ b, n * D.beta < a.b + b ∧ T.Taps η ⟨a.site, b⟩ := by
  obtain ⟨_, _, ht, δ, hδ, h⟩ := h
  refine ⟨n * D.beta + δ - a.b, by linarith, ht.2 _ fun P => ?_⟩
  specialize h (-P)
  rw [Pair.pl_apply, Pair.apply_def, inner_neg_right, neg_neg] at h
  rw [Pair.pl_apply, Pair.mk_apply]
  linarith

lemma of_const {c : ℝ} (h : D.Test T n (.const c) η) :
    ∃ d, n * D.beta < c + d ∧ T.Taps η ⟨0, d⟩ := by
  have h' : D.Test T n (Pair.mk 0 c).pl η := h.mono fun _ => by simp
  exact h'.of_pair

lemma mk_const {c d : ℝ} (h0 : η.Vanishes) (ht : T.Taps η ⟨0, d⟩)
    (h : n * D.beta < c + d) : D.Test T n (.const c) η :=
  ⟨h0, _, ht.tapped, _, sub_pos.mpr h, by simp⟩

lemma frob [hp : Fact p.Prime] (h : D.Test T 1 f η)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : D.Test T p g (η ^ p) := by
  obtain ⟨h0, _, ht, δ, hδ, h⟩ := h
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine ⟨h0.pow hp.out.ne_zero, _, ht.pow hp.out.pos, _, mul_pos hp' hδ, fun P => ?_⟩
  specialize hfg ((p : ℝ)⁻¹ • P)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hp'.ne'] at hfg
  specialize h ((p : ℝ)⁻¹ • P)
  rw [Nat.cast_one, one_mul] at h
  rw [PL.rescale_apply, smul_neg, div_inv_eq_mul]
  linarith only [hfg, mul_le_mul_of_nonneg_left h hp'.le]

end Test

/-! ## Validity -/

variable [CharZero K] [Finite L]

namespace Valid

lemma rename (hx : D.Valid T n x f) (he : T.Embeds U e) :
    D.Valid U n (Signal.rename e x) f := by
  intro _ _ _ _ he' _ h _ hw
  rw [Signal.rename_rename]
  exact hx (he.trans he') h hw

/-- Passing from "balanced" to "good" makes validity composable. -/
lemma good [Finite X] (hx : D.Valid T n x f) (hη : D.Test T n f η)
    {w : BoseWeight K L X} (hw : D.Good T w) :
    D.Good T (w * D.phase n (x * η)) := by
  intro _ _ _ _ he _ hi
  rw [map_mul, D.rename_phase n (hη.1.mul_left x), map_mul, mul_right_comm]
  exact hx he (hη.rename he) ((hw.rename he).mul hi)

/-! ## Linear operations -/

lemma mono (hx : D.Valid T n x f) (hle : g ≤ f) : D.Valid T n x g := by
  intro _ _ _ _ he _ hη _ hw
  exact hx he (hη.mono hle) hw

lemma smul (hx : D.Valid T n x f) (r : R) : D.Valid T n (r • x) f := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_smul, smul_mul_assoc, ← mul_smul_comm]
  exact hx he (hη.smul r) hw

lemma add (hx : D.Valid T n x f) (hy : D.Valid T n y g) :
    D.Valid T n (x + y) (f ⊓ g) := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_add, add_mul, D.phase_add n (hη.1.mul_left _) (hη.1.mul_left _), ← mul_assoc]
  exact hy he (hη.mono inf_le_right) ((hx.rename he).good (hη.mono inf_le_left) hw)

/-- One-sided product: test x against y times the given test signal. -/
lemma mul {c : ℝ} (hx : D.Valid T n x (.const c)) (hy : T.Taps y 0) :
    D.Valid T n (x * y) (.const c) := by
  intro _ _ _ _ he _ hη _ hw
  obtain ⟨d, hd, ht⟩ := hη.of_const
  rw [map_mul, mul_assoc]
  refine hx he (.mk_const (hη.1.mul_left _) ?_ hd) hw
  simpa using Bose.Taps.mul (a := 0) (he.taps hy) ht

/-! ## Arithmetic rules -/

variable [Fact p.Prime]

lemma bottom : D.Valid T 0 x f := by
  intro _ _ _ _ _ _ hη _ hw
  exact (hw.mul (D.integral_phase_unscaled (hη.1.mul_left _))).balanced

lemma dvd (hx : (p : Signal R L X) ∣ x) (hn : n ≤ p) : D.Valid T n x f := by
  intro _ _ _ e _ η hη _ hw
  refine (hw.mul (D.integral_phase_divisible hn (hη.1.mul_left _) ?_)).balanced
  apply dvd_mul_of_dvd_left _ η
  simpa using map_dvd (Signal.rename e) hx

/-- Frobenius reduction.

By divisibility we get validity at tag p on the actual p-th power, not
just on the read signal z. Test with η^p. The ratio between the desired
phase and the resulting phase is integral by Dwork. -/
lemma frob (hz : D.Valid T p z g) (hd : (p : Signal R L X) ∣ x ^ p - z)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : D.Valid T 1 x f := by
  have hx : D.Valid T p (x ^ p) g := by
    rw [← sub_add_cancel (x ^ p) z]
    exact ((dvd hd le_rfl).add hz).mono (le_inf le_rfl le_rfl)
  intro _ _ _ e he _ hη w hw
  have h0 := hη.1.mul_left (Signal.rename e x)
  have h := hx he (hη.frob hfg) (hw.mul (D.integral_phase_frob h0))
  rw [map_pow, ← mul_pow, ← mul_assoc w, mul_right_comm, mul_assoc,
    D.phase_mul_neg p (h0.pow (Fact.out : p.Prime).ne_zero), mul_one] at h
  exact h

end Valid
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Maximum
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The maximum rule

Given a test signal `η` for the maximum of two certified profiles,
a cost-free (after normalization) mask breaks it into test signals
for the individual profiles.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open OAI.NumberTheory.Transcendence.Tensor

private lemma splitting_mask {f g h : PL} {b : ℝ}
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ P, b + δ ≤ (f ⊔ g) P + h (-P)) :
    ∃ M : Mask, (∀ P, M.profile P < h P) ∧
      ∀ c, ∃ k : PL, (k = f ∨ k = g) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ P, b + δ ≤ k P + M.clause c (-P) := by
  obtain ⟨δ, hδ, hgap⟩ := hgap
  let K : Bool → PL := fun i => cond i g f
  -- Cover the two profiles separately by targeting b + δ - k(-P).
  obtain ⟨M, π, hlo, hhi⟩ := Mask.exists_approx
    (fun i => PL.const (b + δ) + (K i).rescale (-1)) (half_pos hδ)
  refine ⟨M, fun P => ?_, fun c => ?_⟩
  · specialize hgap (-P)
    rw [neg_neg, PL.sup_apply] at hgap
    have h₁ := hhi false P
    have h₂ := hhi true P
    simp [K] at h₁ h₂
    rcases max_choice (f (-P)) (g (-P)) with h | h <;> rw [h] at hgap <;> linarith
  · refine ⟨K (π c), by cases π c <;> simp [K], _, half_pos hδ, fun P => ?_⟩
    specialize hlo c (-P)
    simp at hlo
    linarith

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ} [Finite L]
  {D : LocalData R K p} {T : Bose R L X}

variable [CharZero K] {n : ℕ} {x : Signal R L X} {f g : PL}

lemma Valid.sup [Mask.Law] (hf : D.Valid T n x f) (hg : D.Valid T n x g) :
    D.Valid T n x (f ⊔ g) := by
  intro Y _ U e he η hη w hw
  obtain ⟨h0, _, ht, hgap⟩ := hη
  obtain ⟨M, hM, hs⟩ := splitting_mask hgap
  refine mask_cancel ht.read hM ?_
  let y := M.share Sum.inr (Signal.rename Sum.inl η)
  have hy0 (c) : (y c).Vanishes := by
    cases c with
    | none => exact (h0.rename _).sub (.sum (fun _ _ => .var _))
    | some a => exact .var _
  have hsplit : Signal.rename Sum.inl η = ∑ c, y c := (M.sum_share _ _).symm
  have hU := U.embeds_mask M η
  rw [map_mul, D.rename_phase n (h0.mul_left _), map_mul, Signal.rename_rename, hsplit,
    Finset.mul_sum, D.phase_sum n (fun c _ => (hy0 c).mul_left _)]
  refine Good.balanced ((hw.rename hU).mul_prod fun c _ _ hv => ?_)
  obtain ⟨k, hk, hc⟩ := hs c
  have hk' : D.Valid T n x k := hk.elim (fun e => e.symm ▸ hf) (fun e => e.symm ▸ hg)
  exact (hk'.rename (he.trans hU)).good
    ⟨hy0 c, _, (U.applied_mask M η).tappedShare c, hc⟩ hv

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Rescale
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitRows_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTap_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_new _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_row _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.splitTaps_tap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.phase_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_block _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_i _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_j _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_x _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_y _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rescaling rows

Suppose we multiply each row variable by a nonzero scalar, and every
tap polynomial scales by some nonzero scalar too. The pressure is
unchanged if we

* act on the **weight** (not taps) by this row substitution,
* increase each pair intercept (rows and taps alike) by scale times
  the log absolute value of its scalar.

This follows from diagonal sector laws. We'll use it to implement the
marker charge calculation on paired rows.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K]

namespace BoseWeight

lemma rescale_apply (c : X → R) (w : BoseWeight R L X) (l : L) :
    rescale c w l = MvPowerSeries.rescale c (w l) := rfl

end BoseWeight

namespace Bose

open Graded

private lemma factor_ne_zero {c : X → K} (h : ∀ i, c i ≠ 0) (r) : factor c r ≠ 0 :=
  Finsupp.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)

variable (P : Pricing R K)

private lemma sum_adjust (t : ℝ) {c : X → K} (h : ∀ i, c i ≠ 0) (J : X → Pair)
    (r : X →₀ ℕ) :
    r.sum (fun i n => n * (P.adjust t (c i) (J i)).b) =
      r.sum (fun i n => n * (J i).b) + Real.log (P.v (factor c r)) * t := by
  rw [factor, map_finsuppProd, Finsupp.log_prod]
  · simp only [Pricing.adjust, mul_add, ← mul_assoc, map_pow, Real.log_pow, Finsupp.sum,
      Finset.sum_add_distrib, Finset.sum_mul]
  · simp [h]

variable (T : Bose R L X) (w : BoseWeight K L X) {c : X → K} {u : T.I → K}

private lemma entry_rescale (hu : ∀ i, u i ≠ 0)
    (h : ∀ l i, MvPowerSeries.rescale c (series P l (T.tap i)) =
      u i • series P l (T.tap i)) (l : L) (d : Deg X T.I) :
    T.entry P (BoseWeight.rescale c w) l d =
      T.entry P w l d * (factor c d.1 * (factor u d.2)⁻¹) := by
  have he : MvPowerSeries.rescale c (series P l (T.powers d.2)) =
      factor u d.2 • series P l (T.powers d.2) := by
    simp only [powers, factor, map_prod, map_pow, h, smul_pow, Finsupp.prod,
      Finset.prod_smul]
  rw [← mul_assoc, mul_comm (T.entry ..) (factor ..), ← div_eq_mul_inv,
    eq_div_iff (factor_ne_zero hu _), entry, entry, factor.eq_def c,
    ← MvPowerSeries.coeff_rescale, map_mul (MvPowerSeries.rescale _), he, mul_smul_comm,
    map_smul, smul_eq_mul, BoseWeight.rescale_apply, mul_comm]

attribute [local implicit_reducible] place

/-- Invariance under simultaneous row rescaling and intercept adjustment. -/
theorem press_rescale [Graded.Law] [Finite L] [Finite X] {t : ℝ} (ht : t ≠ 0)
    (hc : ∀ i, c i ≠ 0) (hu : ∀ i, u i ≠ 0)
    (h : ∀ l i, MvPowerSeries.rescale c (series P l (T.tap i)) =
      u i • series P l (T.tap i)) :
    (T.place (fun i => P.adjust t (c i) (T.row i)) (fun i => P.adjust t (u i) (T.loc i))).press
        P t (BoseWeight.rescale c w) =
      T.press P t w := by
  rw [← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).diagonal_eq _ _ (.refl _)
    (fun d => factor c d.1 * (factor u d.2)⁻¹)
    (fun d => mul_ne_zero (factor_ne_zero hc _) (inv_ne_zero (factor_ne_zero hu _)))
    ?_ (View.ext fun _ _ _ => Iff.rfl) rfl (entry_rescale P T w hu h) ?_
  · let := Fintype.ofFinite X
    let := Fintype.ofFinite T.I
    simp only [factor, Finsupp.prod_pow]
    refine View.Pure.mul ?_ (View.Pure.hom ?_ invMonoidHom)
    · refine View.pure_prod fun i _ => View.Has.pure (s := (T.row i).site) fun _ _ e => ?_
      exact congrArg _ (e.1 i rfl)
    · refine View.pure_prod fun i _ => View.Has.pure (s := (T.loc i).site) fun _ _ e => ?_
      exact congrArg _ (e.2 i rfl)
  · intro d
    simp only [table, place, score, AddEquiv.refl_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [sum_adjust P t hc, sum_adjust P t hu, ← div_eq_mul_inv, map_div₀,
      Real.log_div ((map_ne_zero _).mpr (factor_ne_zero hc _))
        ((map_ne_zero _).mpr (factor_ne_zero hu _))]
    field_simp
    ring

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Paired
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.phase_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pressure invariances on paired rows

On the paired system (`u,v` at `A,B`, tap of `u` at `J`), pressure
is invariant under:

* translating `u,v` in the weight by signals tapped at the requisite
  pairs;
* scaling `u,v` in the weight accompanied by the corresponding
  intercept adjustments.

Together these will allow translating by **scaled** signals,
accounting for the scales by taps at improved intercepts.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation

variable {R K L X : Type} [CommRing R] [Field K]
  {T : Bose R L X} {A J B : Pair}
  (P : Pricing R K) {t : ℝ} {w : BoseWeight K L (X ⊕ Bool)}

section Translate

variable {z : Bool → Signal R L X}

private lemma embeds_shifted :
    T.Embeds ((T.paired A J B).shift z) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := by
    rw [← Signal.shift_rename z]
    exact Bose.Taps.tap (T := (T.paired A J B).shift z) (Sum.inl i)

lemma embeds (T : Bose R L X) (A J B : Pair) :
    T.Embeds (T.paired A J B) Sum.inl :=
  (T.embeds_addRows _).trans (Bose.embeds_addTaps ..)

/-- The shifted system can restore the tap of u at J. -/
private lemma restore (hJ : T.Taps (z false) J) :
    (T.paired A J B).Embeds ((T.paired A J B).shift z) id := by
  refine Bose.embeds_id le_rfl rfl ?_
  rintro (i | _)
  · exact (embeds_shifted (T := T)).tap i
  · let V := (T.paired A J B).shift z
    have shifted : V.Taps (Signal.shift z (Signal.var (.inr false))) J :=
      Bose.Taps.tap (T := V) (Sum.inr ())
    change V.Taps (Signal.var (.inr false)) J
    simpa [Signal.shift_var, Signal.shiftVar] using shifted.sub (embeds_shifted.taps hJ)

variable [Bose.Law] [Finite X] [Finite L]

private lemma shift_le (ht : 0 < t)
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).press P t (BoseWeight.shift (fun i => Signal.map P.map (z i)) w) ≤
      (T.paired A J B).press P t w := by
  have law := Bose.Law.at_scale P ht
  refine (law.press_mono_id (restore hJ) _).trans (law.shift_le _ z ?_ h0 w)
  intro i
  apply (embeds ..).taps
  cases i
  · exact hA
  · exact hB

/-- Pressures equal after translating the paired rows in the weight. -/
lemma press_shift (ht : 0 < t)
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).press P t (BoseWeight.shift (fun i => Signal.map P.map (z i)) w) =
      (T.paired A J B).press P t w := by
  refine le_antisymm (shift_le P ht hA hJ hB h0)
    (le_trans ?_ (shift_le P (z := -z) ht hA.neg hJ.neg hB.neg (by simp [h0])))
  have e : (fun i => Signal.map P.map ((-z) i)) = -(fun i => Signal.map P.map (z i)) :=
    funext fun _ => map_neg ..
  rw [e, BoseWeight.shift_neg_shift]
  simp [Signal.map_apply, h0]

end Translate

section Scale

lemma rescale_X (c : X → K) (i : X) :
    MvPowerSeries.rescale c (MvPowerSeries.X i) = c i • MvPowerSeries.X i := by
  rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_X (.smul_X _)]
  rfl

variable [Finite X]

lemma rescale_factors_rename (a b : K) (f : MvPowerSeries X K) :
    MvPowerSeries.rescale (factors a b) (MvPowerSeries.rename Sum.inl f) =
      MvPowerSeries.rename Sum.inl f := by
  rw [MvPowerSeries.rescale_eq_subst, SeriesBlocks.subst_rename_of_eq _ (.smul_X _)]
  exact fun _ => one_smul K _

lemma rescale_rename (a b : K) (w : BoseWeight K L X) :
    BoseWeight.rescale (factors a b) (BoseWeight.rename Sum.inl w) = BoseWeight.rename Sum.inl w :=
  funext fun _ => rescale_factors_rename ..

/-- Scaling the paired rows in the weight preserves pressure
if we adjust their intercepts. -/
lemma press_rescale [Graded.Law] [Finite L] (ht : t ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (T.paired (P.adjust t a A) (P.adjust t a J) (P.adjust t b B)).press P t
        (BoseWeight.rescale (factors a b) w) =
      (T.paired A J B).press P t w := by
  let u : (T.paired A J B).I → K := Sum.elim (fun _ => 1) (fun _ => a)
  refine Eq.trans ?_ ((T.paired A J B).press_rescale P w ht (c := factors a b) (u := u) ?_ ?_ ?_)
  · refine congrArg (fun V => Bose.press V P t (BoseWeight.rescale (factors a b) w))
      (Bose.ext rfl (funext ?_) rfl (heq_of_eq (funext ?_)) HEq.rfl)
    · rintro (i | i)
      · exact (P.adjust_one _ _).symm
      · cases i <;> rfl
    · rintro (i | _)
      · exact (P.adjust_one _ _).symm
      · rfl
  · simp [factors, ha, hb]
  · rintro (i | _)
    · exact one_ne_zero
    · exact ha
  · rintro l (i | _)
    · change MvPowerSeries.rescale _ (Bose.series P l (Signal.rename Sum.inl (T.tap i))) =
        (1 : K) • Bose.series P l (Signal.rename Sum.inl (T.tap i))
      rw [Bose.series_rename, rescale_factors_rename, one_smul]
    · change MvPowerSeries.rescale (factors a b) (Bose.series P l (Signal.var (.inr false))) =
        a • Bose.series P l (Signal.var (.inr false))
      rw [Bose.series_var, rescale_X]
      rfl

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Separate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating phases

In the paired system we can replace

    e(S^(a+b) x y) e(-uv)

with

    e(-uv) e(S^a x v) e(S^b y u)

without changing pressure, if the row translations are available:
taps of `x` at u's pairs and `y` at v's pair, with intercepts
improved by `a β` and `b β`, respectively.

First scale u by `S^a` and v by `S^b` (in the weights) and do
the corresponding intercept adjustments, increasing intercepts by
`a β` and `b β` for thermal, zero for cold.

Now translate the scaled u by `-x` and v by `-y` in the first
scaled expression to obtain the second. This translation is with
integral signals, and preserves pressure thanks to the taps.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K] [CharZero K]
  {p : ℕ} (D : LocalData R K p)

omit [CharZero K] in
private lemma Signal.Vanishes.map {x : Signal R L X} (h : x.Vanishes) (φ : R →+* K) :
    (Signal.map φ x).Vanishes :=
  fun _ => by simp [Signal.map_apply, h _]

namespace LocalData

private lemma rescale_phase (c : X → K) (n m : ℕ) {x : Signal R L X} (hx : x.Vanishes)
    (h : ∀ l, MvPowerSeries.rescale c (D.image l x) = D.s ^ m • D.image l x) :
    BoseWeight.rescale c (D.phase n x) = D.phase (n + m) x := by
  funext l
  rw [BoseWeight.rescale_apply, MvPowerSeries.rescale_eq_subst,
    D.subst_phase n hx _ (.smul_X _), ← MvPowerSeries.rescale_eq_subst, h l, exp,
    subst_rescale _ ((D.hasSubst_image hx l).smul' _), smul_smul, mul_assoc,
    D.phase_eq_exp _ hx, pow_add]

private lemma shift_phase {Y : Type} [Finite X] [Finite Y] {z : Y → Signal R L X}
    (hz : ∀ i, (z i).Vanishes) (n : ℕ) {x : Signal R L (X ⊕ Y)} (hx : x.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (z i)) (D.phase n x) =
      D.phase n (Signal.shift z x) := by
  funext l
  rw [BoseWeight.shift_apply,
    D.subst_phase n hx _ (Signal.hasSubst_shiftVar (fun i => (hz i).map _) _),
    image_apply, Signal.subst_shiftVar, ← Signal.map_shift, phase_apply, image_apply]

open PairedTranslation

variable [Finite X] (w : BoseWeight K L X) (a b : ℕ)

local notation "U" => Signal.var (Sum.inr false)
local notation "V" => Signal.var (Sum.inr true)
local notation "ι" => Signal.rename Sum.inl

variable {x y : Signal R L X}

omit [Finite X] in
private lemma offset_vanishes (hx : x.Vanishes) (hy : y.Vanishes) (i) :
    (offset x y i).Vanishes := by
  cases i
  · exact hx.neg
  · exact hy.neg

/-- The translation identity in scaled coordinates. -/
private lemma conjugate (hx : x.Vanishes) (hy : y.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (offset x y i))
        (BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b))
          (D.pairedWeight (w * D.phase (a + b) (x * y)))) =
      BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b)) (D.separated w a b x y) := by
  have hu : (U : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have hv : (V : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have huv := hv.mul_left (-U)
  have hxv := hv.mul_left (ι x)
  have hyu := hu.mul_left (ι y)
  -- Rescale to the common tag a+b using the three eigenrelations.
  unfold separated pairedWeight
  simp only [map_mul (BoseWeight.rescale _), rescale_rename]
  rw [D.rescale_phase _ 0 (a + b) huv, zero_add, D.rescale_phase _ a b hxv,
    D.rescale_phase _ b a hyu, add_comm b a]
  · -- Shifting only affects the -uv phase; conclude by a polynomial identity.
    have hz := offset_vanishes hx hy
    have hz' := fun i => (hz i).map D.φ
    rw [BoseWeight.shift_mul hz', BoseWeight.shift_rename hz', map_mul,
      D.rename_phase _ (hx.mul_right y), map_mul, D.shift_phase hz _ huv]
    simp only [map_mul, map_neg, Signal.shift_var, Signal.shiftVar, Sum.elim_inr, offset,
      Bool.cond_false, Bool.cond_true, mul_assoc]
    rw [← D.phase_add _ hxv hyu, ← D.phase_add _ huv (hxv.add hyu),
      ← D.phase_add _ ((hx.rename _).mul_right _) ((hv.add (hy.rename _).neg).mul_left _)]
    congr 2
    ring
  rotate_right
  · intro l
    rw [map_mul, map_neg, image_var, image_var, map_mul, map_neg, rescale_X, rescale_X,
      ← smul_neg, smul_mul_smul_comm, pow_add]
    rfl
  all_goals
    intro l
    rw [map_mul, image_rename, image_var, map_mul, rescale_factors_rename, rescale_X,
      mul_smul_comm]
    rfl

section

variable [Fact p.Prime] [Finite L] [Bose.Law] {D w a b} {T : Bose R L X} {A J B : Pair}
  (hx : x.Vanishes) (hy : y.Vanishes)
  (hA : T.Taps x ⟨A.site, A.b + a * D.beta⟩)
  (hJ : T.Taps x ⟨J.site, J.b + a * D.beta⟩)
  (hB : T.Taps y ⟨B.site, B.b + b * D.beta⟩)

include hx hy hA hJ hB

private lemma press_separated {P : Pricing R K} {t : ℝ} (ht : 0 < t) (hm : P.map = D.φ)
    (hs : Real.log (P.v D.s) * t ≤ D.beta) :
    (T.paired A J B).press P t (D.pairedWeight (w * D.phase (a + b) (x * y))) =
      (T.paired A J B).press P t (D.separated w a b x y) := by
  have ha := pow_ne_zero a D.s_ne_zero
  have hb := pow_ne_zero b D.s_ne_zero
  have h {z : Signal R L X} {n : ℕ} {C : Pair} (hz : T.Taps z ⟨C.site, C.b + n * D.beta⟩) :
      T.Taps (-z) (P.adjust t (D.s ^ n) C) := by
    unfold Pricing.adjust
    rw [map_pow, Real.log_pow, mul_assoc]
    exact hz.neg.lower (add_le_add_right (mul_le_mul_of_nonneg_left hs n.cast_nonneg) _)
  conv_lhs =>
    rw [← press_rescale P ht.ne' ha hb,
      ← press_shift P (z := offset x y) ht (h hA) (h hJ) (h hB) (offset_vanishes hx hy)]
  rw [hm, D.conjugate w a b hx hy, press_rescale P ht.ne' ha hb]

/-- Can prove a comparison by separating the product phase. -/
lemma balanced_of_separated (h : D.Balanced (T.paired A J B) (D.separated w a b x y)) :
    D.Balanced (T.paired A J B) (D.pairedWeight (w * D.phase (a + b) (x * y))) := by
  refine Rel.mono h (fun _ _ _ ha => ?_) (fun _ _ _ ha => ?_)
  · refine (press_separated hx hy hA hJ hB ha.pos ha.hot_map ?_).le
    rw [ha.hot_s, div_mul_cancel₀ _ ha.pos.ne']
  · refine (press_separated hx hy hA hJ hB ha.pos ha.cold_map ?_).ge
    rw [ha.cold, zero_mul]
    exact D.beta_pos.le

end

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Tap
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.share_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_block _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_i _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_j _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_x _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.swap_y _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Validity for actual taps

A matching tap in the system allows insertion and removal of a phase,
by tapping the signal and using the score of the tap to pay for
the coefficients of the exponential.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded

variable {R K L X : Type} [Field K]

namespace Bose

attribute [local implicit_reducible] addTap addTaps

open scoped MvPowerSeries.WithPiTopology

/-- Multiplying the weight by a series in a signal amounts to contracting
a tap of the signal. The discrete topology gives finite coefficient sums. -/
private lemma sum_tap [UniformSpace K] [DiscreteUniformity K]
    (T : Bose K L X) (a : Pair) (z : Signal K L X) (f : PowerSeries K)
    (t : ℝ) (w w' : BoseWeight K L X)
    (l : L) (hz : PowerSeries.HasSubst (z l : MvPowerSeries X K))
    (hw : w' l = w l * PowerSeries.subst ↑(z l) f)
    (e : Deg X T.I) :
    HasSum (fun j => ((T.addTap a z).graded t w).coeff l (splitTap.symm (e, j)) *
      PowerSeries.coeff j f)
      ((T.graded t w').coeff l e) := by
  rw [graded_coeff, hw, mul_right_comm,
    ← PowerSeries.coe_substAlgHom hz, PowerSeries.substAlgHom_eq_aeval]
  convert! ((PowerSeries.hasSum_aeval hz.hasEval f).mul_left _).map
    (MvPowerSeries.coeff e.1) (MvPowerSeries.WithPiTopology.continuous_coeff K _) using 1
  all_goals try with_reducible_and_instances rfl
  funext j
  rw [graded_coeff, splitTap_symm, powers_addTap, Pi.mul_apply, Pi.pow_apply,
    MvPolynomial.coe_mul, MvPolynomial.coe_pow, ← mul_assoc, mul_comm]
  dsimp [Function.comp_apply]
  rw [mul_smul_comm, map_smul, smul_eq_mul]

variable [Finite L] [Finite X]

private lemma tap_contraction [Graded.Law] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (T : Bose K L X) (a : Pair) (z : Signal K L X) (f : PowerSeries K)
    (t : ℝ) (w w' : BoseWeight K L X)
    (hz : ∀ l, PowerSeries.HasSubst (z l : MvPowerSeries X K))
    (hw : ∀ l, w' l = w l * PowerSeries.subst ↑(z l) f)
    (hc : ∀ j, Real.log (v (PowerSeries.coeff j f)) ≤ j * a.b / t) :
    (T.graded t w').pressure p ≤ ((T.addTap a z).graded t w).pressure p := by
  let : UniformSpace K := ⊥
  have : DiscreteUniformity K := ⟨rfl⟩
  refine (Graded.Law.press p).contract _ _ splitTap (fun d =>
    PowerSeries.coeff (splitTap d).2 f) ?_ le_rfl ?_ ?_ ?_
  · refine View.Has.pure (s := a.site) (fun _ _ h => ?_)
    exact congrArg (fun j => PowerSeries.coeff j f) (h.2 (.inr ()) rfl)
  · exact fun _ _ _ h => ⟨h.1, fun i => h.2 (.inl i)⟩
  · intro l e
    simp only [AddEquiv.apply_symm_apply]
    exact sum_tap T a z f t w w' l (hz l) (hw l) e
  · intro e j _
    rw [AddEquiv.apply_symm_apply]
    change T.score t e + Real.log (v (PowerSeries.coeff j f)) ≤
      (T.addTap a z).score t (splitTap.symm (e, j))
    rw [score_addTap]
    gcongr
    exact hc _

end Bose

namespace LocalData

variable [CommRing R] [CharZero K] [Finite L] [Bose.Law] {p : ℕ}
  {D : LocalData R K p} {T : Bose R L X}

private lemma insert_le [Finite X] (P : Pricing R K) (hP : P.map = D.φ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (w : BoseWeight K L X)
    {z : Signal R L X} {a : Pair} (hz : T.Taps z a) (h0 : z.Vanishes)
    (hc : ∀ j, Real.log (P.v (PowerSeries.coeff j (D.exp n))) ≤ j * a.b / t) :
    T.press P t (w * D.phase n z) ≤ T.press P t w := by
  have he : (T.addTap a z).press P t w = T.press P t w :=
    (Bose.Law.at_scale P ht).press_addTaps (fun _ => hz) w
  let r (U : Bose K L X) := (U.graded t w).pressure P.price
  change r ((T.addTap a z).map P.map) = _ at he
  rw [Bose.map_addTap] at he
  rw [← he]
  refine Bose.tap_contraction _ _ _ _ (D.exp n) _ _ _ ?_ ?_ hc
  · rw [hP]
    exact D.hasSubst_image h0
  · intro l
    rw [hP]
    rfl

variable [hp : Fact p.Prime]

private lemma insertion [Finite X] {w : BoseWeight K L X}
    (hw : D.Balanced T w)
    {z : Signal R L X} {a : Pair} (hz : T.Taps z a) (h0 : z.Vanishes)
    {n : ℕ} (ha : n * D.beta ≤ a.b) :
    D.Balanced T (w * D.phase n z) := by
  refine Rel.mono hw (fun t P H h => ?_) (fun t P H h => ?_)
  · refine insert_le _ h.hot_map h.pos _ _ hz h0 (fun j => ?_)
    rw [D.coeff_exp, map_mul, Real.log_mul (P.v.pos (D.coeff_ne_zero j)).ne'
      (P.v.pos (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))).ne',
      map_pow, map_pow, Real.log_pow, Real.log_pow, h.hot_s,
      ← mul_div_assoc, ← mul_div_assoc]
    refine (add_le_of_nonpos_left (Real.log_nonpos (P.v.nonneg _) (h.coeff_le_one j))).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) h.pos.le
  · have hb : 0 ≤ a.b := (mul_nonneg (Nat.cast_nonneg _) D.beta_pos.le).trans ha
    have hc (j : ℕ) (x : K) : Real.log (H.v x) ≤ j * a.b / t := by
      rw [h.cold]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) h.pos.le
    have h' := insert_le _ h.cold_map h.pos n (w * D.phase n z) hz.neg h0.neg
      (fun j => hc j _)
    rwa [mul_assoc, D.phase_mul_neg _ h0, mul_one] at h'

/-- Tap case of validity. Match taps at the same site; the resulting tap
of the product has the intercept needed to pay for the scalar charge. -/
theorem Valid.tap {x : Signal R L X} {a : Pair} (hx : T.Taps x a) {n : ℕ} :
    D.Valid T n x a.pl := by
  intro _ _ _ _ he _ hη _ hw
  obtain ⟨b, hb, ht⟩ := hη.of_pair
  exact insertion hw.balanced (Bose.Taps.mul (a := a.b) (he.taps hx) ht) (hη.1.mul_left _) hb.le

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Proof
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.lin_unit _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of phase reduction along certificates

We finish the proof of `LocalData.PhaseLaw` from the mask and
paired-row cancellation laws, by proving the two-sided product case
and assembling by induction on certificates.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K L X : Type} [CommRing R] [Field K] [CharZero K] [Finite L]
  {p : ℕ} [Fact p.Prime] {D : LocalData R K p} {T : Bose R L X}
  {x y : Signal R L X} {n : ℕ} {f : PL}

namespace Valid

section Paired

variable [Bose.Law] [PairedLaw] {c : ℝ} {C : Pair} {a b : ℕ}
  (hx : D.Valid T a x (.const c)) (hy : D.Valid T b y (.const c))
  (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c) (hx0 : x.Vanishes)
  (hC : T.Taps x C) (hCc : c ≤ C.b)

include hx hy xt yt hc hx0 hC hCc

local notation "u" => Signal.var (Sum.inr false)
local notation "v" => Signal.var (Sum.inr true)
local notation "ι" => Signal.rename Sum.inl

private lemma paired [Finite X] {η : Signal R L X}
    (hη : D.Test T (a + b) (.const c) η) {w} (hw : D.Good T w) :
    D.Balanced T (w * D.phase (a + b) (x * (y * η))) := by
  obtain ⟨d, hd, ht⟩ := hη.of_const
  rw [Nat.cast_add, add_mul] at hd
  -- Choose auxiliary pairs. At A and J we can translate u by the
  -- scaled x, and at B we can translate v by the scaled yη.
  let A : Pair := ⟨C.site, C.b - a * D.beta⟩
  let J : Pair := ⟨0, 0 - a * D.beta⟩
  let B : Pair := ⟨0, d - b * D.beta⟩
  have hJ : J.b < A.b := sub_lt_sub_right (lt_of_lt_of_le hc hCc) _
  have hB : -B.b < A.b := by dsimp [A, B] <;> linarith
  change T.Taps x ⟨0, 0⟩ at xt
  change T.Taps y ⟨0, 0⟩ at yt
  refine PairedLaw.cancel hJ hB (balanced_of_separated hx0 (hη.1.mul_left y) ?_ ?_ ?_ ?_)
  · simpa only [A, sub_add_cancel] using hC
  · simpa only [J, sub_add_cancel] using xt
  · simpa only [B, sub_add_cancel, zero_add] using yt.mul ht
  -- For the separated weight we test a against v and b against ηu.
  have he := PairedTranslation.embeds T A J B
  have hv : D.Test (T.paired A J B) a (.const c) v :=
    Test.mk_const (.var _) (Bose.Taps.row (T := T.paired A J B) _) (by linarith)
  have hu : (T.paired A J B).Taps u J :=
    Bose.Taps.tap (T := T.paired A J B) (Sum.inr ())
  have hηu : D.Test (T.paired A J B) b (.const c) (ι η * u) :=
    Test.mk_const (.mul_left (.var _) _) ((he.taps ht).mul hu) (by linarith)
  unfold separated
  rw [map_mul, mul_assoc (ι y)]
  refine hy he hηu ((hx.rename he).good hv ?_)
  exact (hw.rename he).mul (D.integral_phase_unscaled (.mul_left (.var _) _))

private lemma mul_add : D.Valid T (a + b) (x * y) (.const c) := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_mul, mul_assoc]
  exact paired (hx.rename he) (hy.rename he) (he.taps xt) (he.taps yt)
    hc (hx0.rename _) (he.taps hC) hCc hη hw

end Paired

variable [Mask.Law]

private lemma read (hx : T.Read x f) : D.Valid T n x f := by
  induction hx with
  | tap h => exact tap h
  | add _ _ ix iy => exact add ix iy
  | sup _ _ if₁ if₂ => exact sup if₁ if₂
  | mono _ h i => exact mono i h

private lemma of_tag_q846_oai [PairedLaw] (hx : T.Tag p n x f) (hn : n ≤ p) : D.Valid T n x f := by
  induction hx with
  | bottom => exact bottom
  | read h => exact read h
  | dvd h => exact dvd h hn
  | frob hz hd h => exact frob (read hz) hd h
  | add _ _ ix iy => exact add (ix hn) (iy hn)
  | sup _ _ if₁ if₂ => exact sup (if₁ hn) (if₂ hn)
  | mono _ h i => exact mono (i hn) h
  | smul _ r i => exact smul (i hn) r
  | mul _ hy ix => exact mul (ix hn) hy
  | mul_add _ _ xt yt hc hx0 hC hCc ix iy =>
    exact mul_add (ix (by omega)) (iy (by omega)) xt yt hc hx0 hC hCc

end Valid

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.Valid.of_tag_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.Valid.of_tag_q846_oai
