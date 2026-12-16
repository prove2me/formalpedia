-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.multiply_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:49:59.966127+00:00
-- url     : https://prove2.me/submissions/80d8ac20-94be-49e3-8d57-aa78af940965

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_c6.hex_3d.Def_OAIQ846ER039
import Definitions.hex_ba.hex_c3.Def_OAIQ846ER041
import Definitions.hex_3f.hex_54.Def_OAIQ846ER042
import Theorems.hex_42.hex_3f.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_Ready_sector_q846
import Theorems.hex_22.hex_d3.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_product_high_q846
import Theorems.hex_96.hex_02.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_band_q846
import Theorems.hex_69.hex_c0.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_buffer_q846
import Theorems.hex_32.hex_24.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_pos_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Tree
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Depth
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Depth calculus for radial probes

Interface to the depth rules of ERH, ch. 14 (radial probes),
Definition `t:probe-def`. We expose an *algebra model* rather than a
derivation language:

* Splitting is internal to this algebra; no need to keep track of
  successive algebra extensions.
* We require splits only of genuine signals. This suffices here.
* A depth bound passed to the API can be an arbitrary function (not
  necessarily PL or nonnegative). In the semantics we implement,
  realizing `Has x f` to precision ε uses a PL witness dominating
  `f` and 0 up to ε (or the realized signal is zero). This
  allows, e.g., using crude, discontinuous lower bounds in the infimal
  convolution rule.

See the probe-cost interface and its implementation for how this is tied
to actual pressure and finite priced tensors.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

namespace Depth

variable {q : ℕ} {E : Type} {d : Depth q E}

variable {x y : d.A} {f g h : Plane → ℝ}

namespace Has

theorem add_same (v : d.Has x f) (w : d.Has y f) : d.Has (x + y) f := by
  simpa only [min_self] using v.add w

end Has

theorem sum {i : Type*} {s : Finset i} {x : i → d.A}
    (h : ∀ a ∈ s, d.Has (x a) f) : d.Has (∑ a ∈ s, x a) f :=
  Finset.sum_induction x (d.Has · f) (fun _ _ ↦ Has.add_same) (d.zero f) h

end Depth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Params
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Internal scales of a pulse

`Params q` matches "Parameters" (t:params). To keep circuit statements
small it contains just the powering exponent `k` (also the last stage)
and a single large parameter `B` in terms of which all geometric scales
are expressed; both depend on the digit position. The prime `q` is
fixed in asymptotics and not assumed prime here.

Geometry and exact pulse identities use just this finite setup.
When we build pulses for a whole family of digits we choose these
parameters and also use that `B` is sufficiently large.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

namespace Params

variable {q : ℕ} (p : Params q)

theorem g_pos : 0 < p.g := inv_pos.mpr (pow_pos p.B_pos _)

end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

theorem mesh_le : p.mesh ≤ p.wf := by
  rw [mesh, div_le_iff₀ (Nat.cast_pos.mpr p.count_pos), mul_comm p.wf,
    ← div_le_iff₀ p.wf_pos]
  rw [count_eq]
  exact Nat.le_ceil _

private theorem ec5220_1183_1_7 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec5220_1183_1_14 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1183_1_2 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1183_1_2 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1183_1_2 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1183_1_2 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1183_1_2 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1183_1_2 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1183_1_2 q p) → @LE.le Real Real.instLE (ec5220_1183_1_2 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1183_1_2 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec5220_1183_1_2 q p)

private theorem ec5220_1183_1_35 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1183_1_2 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1183_1_2 q p) ec5220_1183_1_15)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1183_1_2 q p) ec5220_1183_1_15)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec5220_1183_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1183_1_2 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1183_1_2 q p) → @LE.le Real Real.instLE (ec5220_1183_1_2 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec5220_1183_1_2 q p) ec5220_1183_1_15) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec5220_1183_1_14 q p ec5220_1183_1_15 (@Eq.refl Bool Bool.true)).2

private theorem ec5220_1183_1_48 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec5220_1183_1_43 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec5220_1183_1_43 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1183_1_43 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1183_1_43 q p))) (And (@LT.lt Real Real.instLT (ec5220_1183_1_43 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec5220_1183_1_43 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec5220_1183_1_43 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec5220_1183_1_43 q p))) (@LE.le Real Real.instLE (ec5220_1183_1_43 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec5220_1183_1_43 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec5220_1183_1_43 q p)

private theorem ec5220_1183_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec5220_1183_1_40 ec5220_1183_1_12) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec5220_1183_1_12) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec5220_1183_1_12) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec5220_1183_1_40 ec5220_1183_1_12 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec5220_1183_1_97 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1183_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95

private theorem ec5220_1183_1_98 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1183_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95

private theorem ec5220_1183_1_99 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95 ec5220_1183_1_16 ec5220_1183_1_95 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95

private theorem ec5220_1183_1_132 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95 ec5220_1183_1_4 ec5220_1183_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95 ec5220_1183_1_4 ec5220_1183_1_73 ec5220_1183_1_31 ec5220_1183_1_99

private theorem ec5220_1183_1_144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p)

private theorem ec5220_1183_1_146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1183_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p)

private theorem ec5220_1183_1_147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_52 (ec5220_1183_1_143 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p)

private theorem ec5220_1183_1_148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 272912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 272912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 272912) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1183_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p)

private theorem ec5220_1183_1_149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1183_1_145 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1183_1_145 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec5220_1183_1_145 q p)

private theorem ec5220_1183_1_150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1183_1_145 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1183_1_145 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec5220_1183_1_145 q p)

private theorem ec5220_1183_1_151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1183_1_145 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1183_1_145 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec5220_1183_1_145 q p)

private theorem ec5220_1183_1_152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec5220_1183_1_145 q p)

private theorem ec5220_1183_1_153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec5220_1183_1_145 q p)

private theorem ec5220_1183_1_154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1183_1_145 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1183_1_145 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec5220_1183_1_145 q p)

private theorem ec5220_1183_1_155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1183_1_145 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec5220_1183_1_145 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec5220_1183_1_145 q p)

private theorem ec5220_1183_1_158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_50 (ec5220_1183_1_141 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_50 (ec5220_1183_1_53 q p) (ec5220_1183_1_141 q p) (ec5220_1183_1_147 q p)

private theorem ec5220_1183_1_159 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1183_1_73 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec5220_1183_1_16 ec5220_1183_1_95 (Nat.add ec5220_1183_1_32 ec5220_1183_1_41) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1183_1_73 (nat_lit 0) (ec5220_1183_1_19 ec5220_1183_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec5220_1183_1_96) (ec5220_1183_1_98 ec5220_1183_1_4 ec5220_1183_1_73 ec5220_1183_1_31 ec5220_1183_1_99) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec5220_1183_1_96 ec5220_1183_1_32 ec5220_1183_1_41 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec5220_1183_1_96 ec5220_1183_1_27 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec5220_1183_1_96 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1183_1_22 (nat_lit 0) ec5220_1183_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec5220_1183_1_96) (ec5220_1183_1_97 (nat_lit 1) ec5220_1183_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec5220_1183_1_132) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec5220_1183_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec5220_1183_1_22) ec5220_1183_1_73 ec5220_1183_1_29 ec5220_1183_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec5220_1183_1_96 ec5220_1183_1_22 ec5220_1183_1_25 (nat_lit 10000) (ec5220_1183_1_98 (nat_lit 1) ec5220_1183_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec5220_1183_1_132)) (ec5220_1183_1_97 ec5220_1183_1_4 ec5220_1183_1_73 ec5220_1183_1_31 ec5220_1183_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1183_1_73 ec5220_1183_1_22 Bool.false (nat_lit 10000) (nat_lit 0) ec5220_1183_1_60)))

private theorem ec5220_1183_1_160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_45 (ec5220_1183_1_138 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_45 (ec5220_1183_1_46 q p) (ec5220_1183_1_138 q p) (ec5220_1183_1_158 q p)

private theorem ec5220_1183_1_161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_39 (ec5220_1183_1_137 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_39 (ec5220_1183_1_54 q p) (ec5220_1183_1_137 q p) (ec5220_1183_1_160 q p)

private theorem ec5220_1183_1_162 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_38 (ec5220_1183_1_134 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_38 ec5220_1183_1_11 (ec5220_1183_1_134 q p) (ec5220_1183_1_161 q p)

private theorem ec5220_1183_1_163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_36 (ec5220_1183_1_130 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_36 ec5220_1183_1_8 (ec5220_1183_1_130 q p) (ec5220_1183_1_162 q p)

private theorem ec5220_1183_1_164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_34 (ec5220_1183_1_128 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_34 ec5220_1183_1_9 (ec5220_1183_1_128 q p) (ec5220_1183_1_163 q p)

private theorem ec5220_1183_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_30 (ec5220_1183_1_127 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_30 ec5220_1183_1_10 (ec5220_1183_1_127 q p) (ec5220_1183_1_164 q p)

private theorem ec5220_1183_1_166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_28 (ec5220_1183_1_122 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_28 ec5220_1183_1_44 (ec5220_1183_1_122 q p) (ec5220_1183_1_165 q p)

private theorem ec5220_1183_1_167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1183_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1183_1_52 ec5220_1183_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_148 q p ec5220_1183_1_28 ec5220_1183_1_44 (ec5220_1183_1_122 q p) (ec5220_1183_1_165 q p)

private theorem ec5220_1183_1_168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_24 (ec5220_1183_1_94 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_24 ec5220_1183_1_77 (ec5220_1183_1_94 q p) (ec5220_1183_1_166 q p)

private theorem ec5220_1183_1_169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_18 (ec5220_1183_1_78 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_18 (ec5220_1183_1_17 q p) (ec5220_1183_1_78 q p) (ec5220_1183_1_168 q p)

private theorem ec5220_1183_1_170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p)) (ec5220_1183_1_17 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1183_1_52 ec5220_1183_1_18) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_146 q p ec5220_1183_1_18 (ec5220_1183_1_17 q p) (ec5220_1183_1_78 q p) (ec5220_1183_1_168 q p)

private theorem ec5220_1183_1_171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) ec5220_1183_1_5 (ec5220_1183_1_58 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_144 q p ec5220_1183_1_5 ec5220_1183_1_22 (ec5220_1183_1_58 q p) (ec5220_1183_1_169 q p)

private theorem ec5220_1183_1_172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.mul (Nat.succ (nat_lit 6399)) ec5220_1183_1_108) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_153 q p ec5220_1183_1_108 Bool.false (nat_lit 6399) (ec5220_1183_1_149 q p ec5220_1183_1_44 ec5220_1183_1_9 ec5220_1183_1_71 ec5220_1183_1_80 (ec5220_1183_1_167 q p) (ec5220_1183_1_146 q p ec5220_1183_1_34 ec5220_1183_1_9 (ec5220_1183_1_128 q p) (ec5220_1183_1_163 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))

private theorem ec5220_1183_1_173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) ec5220_1183_1_105 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_116 ec5220_1183_1_105) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_152 q p ec5220_1183_1_116 ec5220_1183_1_105 Bool.false Bool.false (ec5220_1183_1_153 q p ec5220_1183_1_114 Bool.false (nat_lit 24) (ec5220_1183_1_151 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec5220_1183_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec5220_1183_1_11) ec5220_1183_1_75 ec5220_1183_1_88 (ec5220_1183_1_150 q p ec5220_1183_1_44 ec5220_1183_1_71 (nat_lit 594) (ec5220_1183_1_167 q p)) (ec5220_1183_1_155 q p ec5220_1183_1_11 ec5220_1183_1_85 (nat_lit 256) (ec5220_1183_1_146 q p ec5220_1183_1_38 ec5220_1183_1_11 (ec5220_1183_1_134 q p) (ec5220_1183_1_161 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1))

private theorem ec5220_1183_1_174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) ec5220_1183_1_118 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_110 ec5220_1183_1_118) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_152 q p ec5220_1183_1_110 ec5220_1183_1_118 Bool.false Bool.false (ec5220_1183_1_172 q p)

private theorem ec5220_1183_1_175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1183_1_77 ec5220_1183_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_76 ec5220_1183_1_68) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_149 q p ec5220_1183_1_10 ec5220_1183_1_77 ec5220_1183_1_76 ec5220_1183_1_68 (ec5220_1183_1_148 q p ec5220_1183_1_30 ec5220_1183_1_10 (ec5220_1183_1_127 q p) (ec5220_1183_1_164 q p)) (ec5220_1183_1_146 q p ec5220_1183_1_24 ec5220_1183_1_77 (ec5220_1183_1_94 q p) (ec5220_1183_1_166 q p))

private theorem ec5220_1183_1_176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_76 ec5220_1183_1_68) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_175 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec5220_1183_1_73 Bool.false (nat_lit 10000) (nat_lit 1) ec5220_1183_1_60)

private theorem ec5220_1183_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.mul (Nat.succ (nat_lit 1599)) ec5220_1183_1_106) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_153 q p ec5220_1183_1_106 Bool.false (nat_lit 1599) (ec5220_1183_1_176 q p)

private theorem ec5220_1183_1_178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) ec5220_1183_1_126 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_107 ec5220_1183_1_126) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_152 q p ec5220_1183_1_107 ec5220_1183_1_126 Bool.false Bool.false (ec5220_1183_1_177 q p)

private theorem ec5220_1183_1_179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1183_1_44 ec5220_1183_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_61 ec5220_1183_1_72) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_149 q p ec5220_1183_1_22 ec5220_1183_1_44 ec5220_1183_1_61 ec5220_1183_1_72 (ec5220_1183_1_148 q p ec5220_1183_1_5 ec5220_1183_1_22 (ec5220_1183_1_58 q p) (ec5220_1183_1_169 q p)) (ec5220_1183_1_146 q p ec5220_1183_1_28 ec5220_1183_1_44 (ec5220_1183_1_122 q p) (ec5220_1183_1_165 q p))

private theorem ec5220_1183_1_180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_61 ec5220_1183_1_72) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_179 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec5220_1183_1_44 ec5220_1183_1_22 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec5220_1183_1_181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec5220_1183_1_77 (ec5220_1183_1_17 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_67 ec5220_1183_1_64) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_151 q p ec5220_1183_1_77 (ec5220_1183_1_17 q p) ec5220_1183_1_67 ec5220_1183_1_64 (ec5220_1183_1_148 q p ec5220_1183_1_24 ec5220_1183_1_77 (ec5220_1183_1_94 q p) (ec5220_1183_1_166 q p)) (ec5220_1183_1_170 q p)

private theorem ec5220_1183_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.mul (Nat.succ (nat_lit 21249)) ec5220_1183_1_103) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_153 q p ec5220_1183_1_103 Bool.false (nat_lit 21249) (ec5220_1183_1_180 q p)

private theorem ec5220_1183_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec5220_1183_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec5220_1183_1_20 ec5220_1183_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_113 ec5220_1183_1_74) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_149 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec5220_1183_1_20 ec5220_1183_1_8) ec5220_1183_1_10 ec5220_1183_1_113 ec5220_1183_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec5220_1183_1_145 q p) ec5220_1183_1_20 ec5220_1183_1_8 ec5220_1183_1_81 ec5220_1183_1_82 (ec5220_1183_1_150 q p ec5220_1183_1_9 ec5220_1183_1_79 (nat_lit 4) (ec5220_1183_1_148 q p ec5220_1183_1_34 ec5220_1183_1_9 (ec5220_1183_1_128 q p) (ec5220_1183_1_163 q p))) (ec5220_1183_1_148 q p ec5220_1183_1_36 ec5220_1183_1_8 (ec5220_1183_1_130 q p) (ec5220_1183_1_162 q p))) (ec5220_1183_1_146 q p ec5220_1183_1_30 ec5220_1183_1_10 (ec5220_1183_1_127 q p) (ec5220_1183_1_164 q p))

private theorem ec5220_1183_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_113 ec5220_1183_1_74) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_183 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec5220_1183_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_67 ec5220_1183_1_64) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_181 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec5220_1183_1_73 (ec5220_1183_1_2 q p) (ec5220_1183_1_7 q p) ec5220_1183_1_159)

private theorem ec5220_1183_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec5220_1183_1_47 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (ec5220_1183_1_17 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_69 ec5220_1183_1_59) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_149 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (ec5220_1183_1_17 q p)) (ec5220_1183_1_47 q p) ec5220_1183_1_69 ec5220_1183_1_59 (ec5220_1183_1_150 q p (ec5220_1183_1_17 q p) ec5220_1183_1_65 (nat_lit 250) (ec5220_1183_1_148 q p ec5220_1183_1_18 (ec5220_1183_1_17 q p) (ec5220_1183_1_78 q p) (ec5220_1183_1_168 q p))) (ec5220_1183_1_146 q p (nat_lit 1) (ec5220_1183_1_47 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 272912)) (ec5220_1183_1_171 q p))

private theorem ec5220_1183_1_187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_69 ec5220_1183_1_59) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_186 q p (ec5220_1183_1_14 q p ec5220_1183_1_13 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec5220_1183_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.mul (Nat.succ (nat_lit 1599)) ec5220_1183_1_102) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_153 q p ec5220_1183_1_102 Bool.false (nat_lit 1599) (ec5220_1183_1_185 q p)

private theorem ec5220_1183_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.mul (Nat.succ (nat_lit 1599)) ec5220_1183_1_125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_153 q p ec5220_1183_1_125 Bool.false (nat_lit 1599) (ec5220_1183_1_184 q p)

private theorem ec5220_1183_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.mul (Nat.succ (nat_lit 31)) ec5220_1183_1_100) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_153 q p ec5220_1183_1_100 Bool.false (nat_lit 31) (ec5220_1183_1_187 q p)

private theorem ec5220_1183_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) ec5220_1183_1_135 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_101 ec5220_1183_1_135) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_152 q p ec5220_1183_1_101 ec5220_1183_1_135 Bool.false Bool.false (ec5220_1183_1_190 q p)

private theorem ec5220_1183_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_110 ec5220_1183_1_118) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_174 q p (ec5220_1183_1_153 q p ec5220_1183_1_117 Bool.false (nat_lit 1599) (ec5220_1183_1_149 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec5220_1183_1_11) ec5220_1183_1_8 ec5220_1183_1_89 ec5220_1183_1_83 (ec5220_1183_1_150 q p ec5220_1183_1_11 ec5220_1183_1_84 (nat_lit 4) (ec5220_1183_1_148 q p ec5220_1183_1_38 ec5220_1183_1_11 (ec5220_1183_1_134 q p) (ec5220_1183_1_161 q p))) (ec5220_1183_1_146 q p ec5220_1183_1_36 ec5220_1183_1_8 (ec5220_1183_1_130 q p) (ec5220_1183_1_162 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))))

private theorem ec5220_1183_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_111 ec5220_1183_1_115) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_152 q p ec5220_1183_1_111 ec5220_1183_1_115 Bool.false Bool.false (ec5220_1183_1_153 q p ec5220_1183_1_109 Bool.false (nat_lit 31) (ec5220_1183_1_154 q p (ec5220_1183_1_53 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1183_1_47 q p)) ec5220_1183_1_92 ec5220_1183_1_57 (ec5220_1183_1_148 q p ec5220_1183_1_50 (ec5220_1183_1_53 q p) (ec5220_1183_1_141 q p) (ec5220_1183_1_147 q p)) (ec5220_1183_1_148 q p (nat_lit 1) (ec5220_1183_1_47 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 272912)) (ec5220_1183_1_171 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec5220_1183_1_42 q p)).1)) (ec5220_1183_1_153 q p ec5220_1183_1_112 Bool.false (nat_lit 31) (ec5220_1183_1_154 q p (ec5220_1183_1_46 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec5220_1183_1_17 q p)) ec5220_1183_1_90 ec5220_1183_1_66 (ec5220_1183_1_148 q p ec5220_1183_1_45 (ec5220_1183_1_46 q p) (ec5220_1183_1_138 q p) (ec5220_1183_1_158 q p)) (ec5220_1183_1_155 q p (ec5220_1183_1_17 q p) ec5220_1183_1_64 (nat_lit 200) (ec5220_1183_1_170 q p)) (ec5220_1183_1_35 q p).2.1))

private theorem ec5220_1183_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) ec5220_1183_1_129 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_133 ec5220_1183_1_129) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_152 q p ec5220_1183_1_133 ec5220_1183_1_129 Bool.false Bool.false (ec5220_1183_1_192 q p)

private theorem ec5220_1183_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_70 ec5220_1183_1_104) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_152 q p ec5220_1183_1_70 ec5220_1183_1_104 Bool.true Bool.false (ec5220_1183_1_153 q p ec5220_1183_1_63 Bool.true (nat_lit 21249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec5220_1183_1_145 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1183_1_22 (nat_lit 0) ec5220_1183_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec5220_1183_1_145 q p)) (ec5220_1183_1_146 q p ec5220_1183_1_5 ec5220_1183_1_22 (ec5220_1183_1_58 q p) (ec5220_1183_1_169 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec5220_1183_1_182 q p)

private theorem ec5220_1183_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_116 ec5220_1183_1_105) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_173 q p (ec5220_1183_1_188 q p)

private theorem ec5220_1183_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_121 ec5220_1183_1_131) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_152 q p ec5220_1183_1_121 ec5220_1183_1_131 Bool.false Bool.false (ec5220_1183_1_153 q p ec5220_1183_1_119 Bool.false (nat_lit 31) (ec5220_1183_1_149 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec5220_1183_1_46 q p)) (ec5220_1183_1_54 q p) ec5220_1183_1_91 ec5220_1183_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec5220_1183_1_145 q p) (ec5220_1183_1_46 q p) ec5220_1183_1_91 (ec5220_1183_1_146 q p ec5220_1183_1_45 (ec5220_1183_1_46 q p) (ec5220_1183_1_138 q p) (ec5220_1183_1_158 q p))) (ec5220_1183_1_146 q p ec5220_1183_1_39 (ec5220_1183_1_54 q p) (ec5220_1183_1_137 q p) (ec5220_1183_1_160 q p)) (ec5220_1183_1_48 q p).1)) (ec5220_1183_1_193 q p)

private theorem ec5220_1183_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_107 ec5220_1183_1_126) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_178 q p (ec5220_1183_1_189 q p)

private theorem ec5220_1183_1_199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_101 ec5220_1183_1_135) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_191 q p (ec5220_1183_1_198 q p)

private theorem ec5220_1183_1_200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) ec5220_1183_1_142 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_140 ec5220_1183_1_142) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_152 q p ec5220_1183_1_140 ec5220_1183_1_142 Bool.false Bool.false (ec5220_1183_1_199 q p)

private theorem ec5220_1183_1_201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_133 ec5220_1183_1_129) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_194 q p (ec5220_1183_1_196 q p)

private theorem ec5220_1183_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add ec5220_1183_1_140 ec5220_1183_1_142) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_200 q p (ec5220_1183_1_201 q p)

private theorem ec5220_1183_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec5220_1183_1_145 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec5220_1183_1_152 q p

private theorem ec5220_1183_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LT.lt Real Real.instLT (ec5220_1183_1_49 q p) (ec5220_1183_1_51 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LT.lt Real Real.instLT (ec5220_1183_1_49 q p) (ec5220_1183_1_51 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 272912) ec5220_1183_1_52 (ec5220_1183_1_143 q p) (Nat.add ec5220_1183_1_156 ec5220_1183_1_157) (ec5220_1183_1_205 q p ec5220_1183_1_156 ec5220_1183_1_157 Bool.true Bool.false (ec5220_1183_1_205 q p ec5220_1183_1_136 ec5220_1183_1_139 Bool.true Bool.false (ec5220_1183_1_205 q p ec5220_1183_1_123 ec5220_1183_1_124 Bool.false Bool.true (ec5220_1183_1_153 q p ec5220_1183_1_120 Bool.false (nat_lit 31) (ec5220_1183_1_151 q p (ec5220_1183_1_207 q p) (ec5220_1183_1_206 q p) ec5220_1183_1_86 ec5220_1183_1_93 (ec5220_1183_1_148 q p ec5220_1183_1_39 (ec5220_1183_1_207 q p) (ec5220_1183_1_137 q p) (ec5220_1183_1_160 q p)) (ec5220_1183_1_146 q p ec5220_1183_1_50 (ec5220_1183_1_206 q p) (ec5220_1183_1_141 q p) (ec5220_1183_1_147 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec5220_1183_1_203 q p) (ec5220_1183_1_204 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec5220_1183_1_204 q p) (ec5220_1183_1_203 q p) h) ((ec5220_1183_1_48 q p).2.1 ((ec5220_1183_1_35 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec5220_1183_1_73 (ec5220_1183_1_2 q p) ec5220_1183_1_159 (ec5220_1183_1_7 q p))))))) (ec5220_1183_1_195 q p)) (ec5220_1183_1_197 q p)) (ec5220_1183_1_202 q p)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem wf_lt_g : p.wf < p.g := by exact (@Classical.byContradiction (@LT.lt Real Real.instLT (ec5220_1183_1_49 q p) (ec5220_1183_1_51 q p)) (ec5220_1183_1_208 q p))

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

theorem reg.abs_le (h : i.reg) {t : ℝ} (ht : t ∈ i.I) : |t| ≤ p.U :=
  _root_.abs_le.mpr ⟨h.neg_U_le_lo.trans ht.1, ht.2.trans h.hi_le_U⟩

private theorem inner_x : ⟪p.fan.x, P⟫ = P 0 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

private theorem inner_y : ⟪p.fan.y, P⟫ = P 1 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

/-- For regular bins, the open sector is exactly the open interval of
slopes in the positive-horizontal half-plane. -/
theorem reg.sector_iff (h : i.reg) :
    P ∈ i.sector ↔ 0 < P 0 ∧ slope P ∈ Ioo i.lo i.hi := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [_root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y,
    slope, mem_Ioo, lo, hi]
  refine and_congr_right fun h => ?_
  rw [lt_div_iff₀ h, div_lt_iff₀ h]

theorem reg.sector (h : i.reg) (hP : P ∈ i.sector) :
    0 < P 0 ∧ slope P ∈ i.I :=
  (h.sector_iff.mp hP).imp_right fun h => ⟨h.1.le, h.2.le⟩

theorem reg.cover (h : i.reg) (hP : 0 < P 0) (hs : slope P ∈ i.I) :
    P ∈ p.fan.cover i := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [Fan.cover, mem_ofPred_eq, inner_x, inner_y]
  exact ⟨hP.le, (le_div_iff₀ hP).mp hs.1, (div_le_iff₀ hP).mp hs.2⟩

theorem reg_of_mem (h : P ∈ i.sector) (hs : 0 < P 0) (hb : |slope P| ≤ p.U) :
    i.reg := by
  cases i with
  | back =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x] at h
    exact (not_lt_of_ge hs.le h).elim
  | low =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_zero] at h
    exact (not_lt_of_ge ((le_div_iff₀ hs).mp (abs_le.mp hb).1) h.2).elim
  | mid => trivial
  | high =>
    simp only [sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y, cut_last] at h
    exact (not_lt_of_ge ((div_le_iff₀ hs).mp (abs_le.mp hb).2) h.2).elim

theorem acceptX (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : t ≤ -(2 * p.g)) : i.AcceptX := by
  refine ⟨h, ?_⟩
  linarith only [ht.1, ht', h.length, p.mesh_le, p.wf_lt_g]

theorem acceptY (h : i.reg) {t : ℝ} (ht : t ∈ i.I) (ht' : 2 * p.g ≤ t) : i.AcceptY := by
  refine ⟨h, ?_⟩
  linarith only [ht.2, ht', h.length, p.mesh_le, p.wf_lt_g]

end Bin

/-- Every bounded slope is covered by a regular bin (closed interval;
coverage is not claimed for open sectors). -/
theorem exists_reg_bin (p : Params q) {t : ℝ} (h : |t| ≤ p.U) :
    ∃ i : p.Bin, i.reg ∧ t ∈ i.I := by
  by_contra! hall
  have step (j : Fin p.count) (hj : p.fan.cut j.castSucc ≤ t) : p.fan.cut j.succ < t :=
    lt_of_not_ge fun h' => hall (.mid j) trivial ⟨hj, h'⟩
  have all (j : Fin (p.count + 1)) : p.fan.cut j ≤ t := by
    induction j using Fin.induction with
    | zero => rw [cut_zero]; exact (abs_le.mp h).1
    | succ i hi => exact (step i hi).le
  let j : Fin p.count := ⟨p.count - 1, Nat.sub_lt p.count_pos (by decide)⟩
  have heq : j.succ = Fin.last _ := Fin.ext (Nat.sub_add_cancel p.count_pos)
  have := step j (all _)
  rw [heq, cut_last] at this
  exact not_lt_of_ge (abs_le.mp h).2 this

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Fraction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the horizontal fraction test

For separated bins the ratio used in Definition t:retention is stable:
if some triple in the bins is good, every other triple satisfies the
same estimate with twice the tolerance. As a consequence, when two
input momenta in those sectors (also allowing very small inputs) sum to a
momentum in the retained output sector, each factor receives nearly the
desired horizontal momentum. We give an absolute error estimate when the
total horizontal momentum is bounded.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin

variable {q : ℕ} {p : Params q} {x y w : p.Bin} {n : ℕ} {a b c : ℝ}

theorem gap (hx : x.AcceptX) (hy : y.AcceptY) (ha : a ∈ x.I) (hb : b ∈ y.I) :
    p.g ≤ b - a := by
  linarith only [ha.2, hx.2, hy.2, hb.1, p.g_pos]

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {P X Y : Plane}

/-- Conversely, for a momentum sum in the prescribed bins, a horizontal
fraction within the tolerance suffices for retention. The momentum slopes
themselves are witnesses. -/
theorem retain (hx : x.AcceptX) (hy : y.AcceptY) (hw : w.reg)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I) (hs : slope P ∈ w.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    x.Retain y w n := by
  have hP : 0 < P 0 := e ▸ (show 0 < (X + Y) 0 from add_pos hX hY)
  have hg := lt_of_lt_of_le p.g_pos (gap hx hy hX' hY')
  have efrac : (slope Y - slope P) / (slope Y - slope X) = X 0 / P 0 := by
    rw [div_eq_div_iff hg.ne' hP.ne', ← e]
    simp only [slope, PiLp.add_apply]
    field_simp
    ring
  exact ⟨hx, hy, hw, _, hX', _, hY', _, hs, by rwa [efrac]⟩

theorem exists_retain (hx : x.AcceptX) (hy : y.AcceptY)
    (hX : 0 < X 0) (hY : 0 < Y 0) (e : X + Y = P)
    (hX' : slope X ∈ x.I) (hY' : slope Y ∈ y.I)
    (hfrac : |X 0 / P 0 - 1 / n| ≤ p.chi) :
    ∃ w : p.Bin, x.Retain y w n ∧ slope P ∈ w.I := by
  have hs : |slope P| ≤ p.U := by
    have hx := hx.1.abs_le hX'
    have hy := hy.1.abs_le hY'
    rw [slope, abs_div, abs_of_pos hX, div_le_iff₀ hX] at hx
    rw [slope, abs_div, abs_of_pos hY, div_le_iff₀ hY] at hy
    rw [← e, slope, abs_div, PiLp.add_apply, PiLp.add_apply, abs_of_pos (add_pos hX hY),
      div_le_iff₀ (add_pos hX hY), mul_add]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  obtain ⟨w, hw, hs⟩ := p.exists_reg_bin hs
  exact ⟨w, retain hx hy hw hX hY e hX' hY' hs hfrac, hs⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

theorem aff_add (i j : ℕ) (P Q : Plane) :
    l.aff (i + j) (P + Q) = l.aff i P + l.aff j Q := by
  unfold aff
  push_cast
  simp only [PiLp.add_apply]
  ring

variable {l} {i j : ℕ} {P Q : Plane}

theorem add_mem_zone (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone j) :
    P + Q ∈ l.zone (i + j) := by
  rcases hP with ⟨hP, h₁, h₂⟩
  rcases hQ with ⟨hQ, h₃, h₄⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dev_eq (by omega), div_lt_iff₀ (by positivity)]
    rw [dev_eq hi, div_lt_iff₀ (by positivity)] at hP
    rw [dev_eq hj, div_lt_iff₀ (by positivity)] at hQ
    rw [PiLp.add_apply, Nat.cast_add, add_mul, add_sub_add_comm, mul_add]
    exact (abs_add_le ..).trans_lt (add_lt_add hP hQ)
  · simp only [PiLp.add_apply] <;> linarith
  · simp only [PiLp.add_apply] <;> linarith

private theorem ec95076_2965_1_0 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec95076_2965_1_15 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_4 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_4 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_2965_1_4 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_4 q p) → @LE.le Real Real.instLE (ec95076_2965_1_4 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_2965_1_4 q p)

private theorem ec95076_2965_1_46 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_4 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) ec95076_2965_1_20)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) ec95076_2965_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_2965_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_2965_1_4 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_4 q p) → @LE.le Real Real.instLE (ec95076_2965_1_4 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_2965_1_4 q p) ec95076_2965_1_20) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_2965_1_15 q p ec95076_2965_1_20 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_2965_1_61 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_2965_1_56 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_56 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p))) (And (@LT.lt Real Real.instLT (ec95076_2965_1_56 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_2965_1_56 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p))) (@LE.le Real Real.instLE (ec95076_2965_1_56 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_2965_1_56 q p)

private theorem ec95076_2965_1_71 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_2965_1_54 ec95076_2965_1_19) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_2965_1_19) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_2965_1_19) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_2965_1_54 ec95076_2965_1_19 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec95076_2965_1_116 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105

private theorem ec95076_2965_1_118 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 ec95076_2965_1_17 ec95076_2965_1_105 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105

private theorem ec95076_2965_1_119 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105

private theorem ec95076_2965_1_126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_2965_1_63 q p) ec95076_2965_1_59) (ec95076_2965_1_63 q p) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec95076_2965_1_63 q p) ec95076_2965_1_59 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec95076_2965_1_52 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec95076_2965_1_142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_18 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)

private theorem ec95076_2965_1_143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_18 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)

private theorem ec95076_2965_1_144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) ec95076_2965_1_18 (ec95076_2965_1_132 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)

private theorem ec95076_2965_1_163 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 ec95076_2965_1_6 ec95076_2965_1_39 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 ec95076_2965_1_6 ec95076_2965_1_82 ec95076_2965_1_39 ec95076_2965_1_118

private theorem ec95076_2965_1_173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) ec95076_2965_1_2 (ec95076_2965_1_113 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) ec95076_2965_1_2 (ec95076_2965_1_63 q p) (ec95076_2965_1_113 q p) (ec95076_2965_1_144 q p)

private theorem ec95076_2965_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_70 (ec95076_2965_1_182 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)

private theorem ec95076_2965_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)

private theorem ec95076_2965_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_70 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)

private theorem ec95076_2965_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)

private theorem ec95076_2965_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_2965_1_187 q p)

private theorem ec95076_2965_1_200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_69 (ec95076_2965_1_179 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_69 ec95076_2965_1_12 (ec95076_2965_1_179 q p) (ec95076_2965_1_183 q p)

private theorem ec95076_2965_1_201 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_82 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec95076_2965_1_17 ec95076_2965_1_105 (Nat.add ec95076_2965_1_43 ec95076_2965_1_53) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_82 (nat_lit 0) (ec95076_2965_1_26 ec95076_2965_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_2965_1_121) (ec95076_2965_1_119 ec95076_2965_1_6 ec95076_2965_1_82 ec95076_2965_1_39 ec95076_2965_1_118) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_2965_1_121 ec95076_2965_1_43 ec95076_2965_1_53 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_2965_1_121 ec95076_2965_1_35 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_2965_1_121 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_23 (nat_lit 0) ec95076_2965_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_2965_1_121) (ec95076_2965_1_116 (nat_lit 1) ec95076_2965_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_2965_1_163) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_2965_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec95076_2965_1_23) ec95076_2965_1_82 ec95076_2965_1_36 ec95076_2965_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_2965_1_121 ec95076_2965_1_23 ec95076_2965_1_30 (nat_lit 10000) (ec95076_2965_1_119 (nat_lit 1) ec95076_2965_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_2965_1_163)) (ec95076_2965_1_116 ec95076_2965_1_6 ec95076_2965_1_82 ec95076_2965_1_39 ec95076_2965_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_2965_1_82 ec95076_2965_1_23 Bool.false (nat_lit 10000) (nat_lit 0) ec95076_2965_1_71)))

private theorem ec95076_2965_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_2965_1_56 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_2965_1_61 q p).2.1 ((ec95076_2965_1_46 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_82 (ec95076_2965_1_4 q p) ec95076_2965_1_201 (ec95076_2965_1_0 q p)))

private theorem ec95076_2965_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_67 (ec95076_2965_1_178 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_67 ec95076_2965_1_10 (ec95076_2965_1_178 q p) (ec95076_2965_1_200 q p)

private theorem ec95076_2965_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_64 (ec95076_2965_1_177 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_64 ec95076_2965_1_11 (ec95076_2965_1_177 q p) (ec95076_2965_1_203 q p)

private theorem ec95076_2965_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) ec95076_2965_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70 ec95076_2965_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_186 q p ec95076_2965_1_64 ec95076_2965_1_11 (ec95076_2965_1_177 q p) (ec95076_2965_1_203 q p)

private theorem ec95076_2965_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_57 (ec95076_2965_1_176 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_57 ec95076_2965_1_9 (ec95076_2965_1_176 q p) (ec95076_2965_1_204 q p)

private theorem ec95076_2965_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_51 (ec95076_2965_1_174 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_51 ec95076_2965_1_13 (ec95076_2965_1_174 q p) (ec95076_2965_1_206 q p)

private theorem ec95076_2965_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_49 (ec95076_2965_1_171 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_49 (ec95076_2965_1_109 q p) (ec95076_2965_1_171 q p) (ec95076_2965_1_207 q p)

private theorem ec95076_2965_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_48 (ec95076_2965_1_166 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_48 ec95076_2965_1_87 (ec95076_2965_1_166 q p) (ec95076_2965_1_208 q p)

private theorem ec95076_2965_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_45 (ec95076_2965_1_164 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_45 (ec95076_2965_1_21 q p) (ec95076_2965_1_164 q p) (ec95076_2965_1_209 q p)

private theorem ec95076_2965_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) (ec95076_2965_1_21 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70 ec95076_2965_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_186 q p ec95076_2965_1_45 (ec95076_2965_1_21 q p) (ec95076_2965_1_164 q p) (ec95076_2965_1_209 q p)

private theorem ec95076_2965_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_41 (ec95076_2965_1_157 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_41 (ec95076_2965_1_62 q p) (ec95076_2965_1_157 q p) (ec95076_2965_1_210 q p)

private theorem ec95076_2965_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_33 (ec95076_2965_1_150 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_33 (ec95076_2965_1_68 q p) (ec95076_2965_1_150 q p) (ec95076_2965_1_212 q p)

private theorem ec95076_2965_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_28 (ec95076_2965_1_124 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_28 (ec95076_2965_1_60 q p) (ec95076_2965_1_124 q p) (ec95076_2965_1_213 q p)

private theorem ec95076_2965_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_14 ec95076_2965_1_86 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_14 (ec95076_2965_1_66 q p) ec95076_2965_1_86 (ec95076_2965_1_214 q p)

private theorem ec95076_2965_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) ec95076_2965_1_1 ec95076_2965_1_40 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_184 q p ec95076_2965_1_1 ec95076_2965_1_58 ec95076_2965_1_40 (ec95076_2965_1_215 q p)

private theorem ec95076_2965_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) ec95076_2965_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70 ec95076_2965_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_186 q p ec95076_2965_1_1 ec95076_2965_1_58 ec95076_2965_1_40 (ec95076_2965_1_215 q p)

private theorem ec95076_2965_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_2965_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_70 ec95076_2965_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_185 q p ec95076_2965_1_1 ec95076_2965_1_58 ec95076_2965_1_40 (ec95076_2965_1_215 q p)

private theorem ec95076_2965_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_60 q p)) ec95076_2965_1_85 → @Eq Real (ec95076_2965_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_60 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_79 ec95076_2965_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_192 q p (ec95076_2965_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_60 q p)) ec95076_2965_1_79 ec95076_2965_1_85 (ec95076_2965_1_185 q p ec95076_2965_1_14 (ec95076_2965_1_66 q p) ec95076_2965_1_86 (ec95076_2965_1_214 q p))

private theorem ec95076_2965_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_2965_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_70 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_185 q p (nat_lit 1) ec95076_2965_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30064)) (ec95076_2965_1_216 q p)

private theorem ec95076_2965_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p)) ec95076_2965_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_70 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_186 q p (nat_lit 1) ec95076_2965_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30064)) (ec95076_2965_1_216 q p)

private theorem ec95076_2965_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_2965_1_58)) (Nat.mul (nat_lit 594) ec95076_2965_1_77) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_196 q p ec95076_2965_1_58 ec95076_2965_1_77 (nat_lit 594) (ec95076_2965_1_218 q p)

private theorem ec95076_2965_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) ec95076_2965_1_11 ec95076_2965_1_107 → @Eq Real ec95076_2965_1_11 ec95076_2965_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_77 ec95076_2965_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p ec95076_2965_1_58 ec95076_2965_1_11 ec95076_2965_1_77 ec95076_2965_1_107 (ec95076_2965_1_218 q p)

private theorem ec95076_2965_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) ec95076_2965_1_58 ec95076_2965_1_76 → @Eq Real ec95076_2965_1_58 ec95076_2965_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_75 ec95076_2965_1_76) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p ec95076_2965_1_23 ec95076_2965_1_58 ec95076_2965_1_75 ec95076_2965_1_76 (ec95076_2965_1_220 q p)

private theorem ec95076_2965_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_2965_1_12) ec95076_2965_1_117 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_2965_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_2965_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_80 ec95076_2965_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_190 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_2965_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_2965_1_12) ec95076_2965_1_80 ec95076_2965_1_117 (ec95076_2965_1_222 q p)

private theorem ec95076_2965_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add (nat_lit 0) ec95076_2965_1_74) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_189 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_2965_1_23 (nat_lit 0) ec95076_2965_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_2965_1_187 q p)) (ec95076_2965_1_221 q p)

private theorem ec95076_2965_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add (nat_lit 0) ec95076_2965_1_74) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_226 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec95076_2965_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_2965_1_87 ec95076_2965_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_101 ec95076_2965_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p ec95076_2965_1_13 ec95076_2965_1_87 ec95076_2965_1_101 ec95076_2965_1_95 (ec95076_2965_1_185 q p ec95076_2965_1_51 ec95076_2965_1_13 (ec95076_2965_1_174 q p) (ec95076_2965_1_206 q p)) (ec95076_2965_1_186 q p ec95076_2965_1_48 ec95076_2965_1_87 (ec95076_2965_1_166 q p) (ec95076_2965_1_208 q p))

private theorem ec95076_2965_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_101 ec95076_2965_1_95) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_228 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_2965_1_82 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_2965_1_71)

private theorem ec95076_2965_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 2533)) ec95076_2965_1_78) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_78 Bool.true (nat_lit 2533) (ec95076_2965_1_227 q p)

private theorem ec95076_2965_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_2965_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_2965_1_24 ec95076_2965_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_154 ec95076_2965_1_100) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_2965_1_24 ec95076_2965_1_10) ec95076_2965_1_13 ec95076_2965_1_154 ec95076_2965_1_100 (ec95076_2965_1_191 q p ec95076_2965_1_24 ec95076_2965_1_10 ec95076_2965_1_111 ec95076_2965_1_110 (ec95076_2965_1_196 q p ec95076_2965_1_11 ec95076_2965_1_108 (nat_lit 4) (ec95076_2965_1_185 q p ec95076_2965_1_64 ec95076_2965_1_11 (ec95076_2965_1_177 q p) (ec95076_2965_1_203 q p))) (ec95076_2965_1_185 q p ec95076_2965_1_67 ec95076_2965_1_10 (ec95076_2965_1_178 q p) (ec95076_2965_1_200 q p))) (ec95076_2965_1_186 q p ec95076_2965_1_51 ec95076_2965_1_13 (ec95076_2965_1_174 q p) (ec95076_2965_1_206 q p))

private theorem ec95076_2965_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_154 ec95076_2965_1_100) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_231 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec95076_2965_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_2965_1_147) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_147 Bool.false (nat_lit 191) (ec95076_2965_1_229 q p)

private theorem ec95076_2965_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_123 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_83 ec95076_2965_1_123) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_83 ec95076_2965_1_123 Bool.true Bool.false (ec95076_2965_1_230 q p)

private theorem ec95076_2965_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_2965_1_161) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_161 Bool.false (nat_lit 191) (ec95076_2965_1_232 q p)

private theorem ec95076_2965_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_2965_1_68 q p) ec95076_2965_1_9)) (Nat.add ec95076_2965_1_89 ec95076_2965_1_103) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_191 q p (ec95076_2965_1_68 q p) ec95076_2965_1_9 ec95076_2965_1_89 ec95076_2965_1_103 (ec95076_2965_1_185 q p ec95076_2965_1_33 (ec95076_2965_1_68 q p) (ec95076_2965_1_150 q p) (ec95076_2965_1_212 q p)) (ec95076_2965_1_185 q p ec95076_2965_1_57 ec95076_2965_1_9 (ec95076_2965_1_176 q p) (ec95076_2965_1_204 q p))

private theorem ec95076_2965_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_2965_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_2965_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_80 ec95076_2965_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_225 q p (ec95076_2965_1_188 q p ec95076_2965_1_12 ec95076_2965_1_115 (nat_lit 256) (ec95076_2965_1_186 q p ec95076_2965_1_69 ec95076_2965_1_12 (ec95076_2965_1_179 q p) (ec95076_2965_1_183 q p)))

private theorem ec95076_2965_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_80 ec95076_2965_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_237 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec95076_2965_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_148 ec95076_2965_1_162) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_148 ec95076_2965_1_162 Bool.false Bool.false (ec95076_2965_1_233 q p)

private theorem ec95076_2965_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_2965_1_187 q p) (ec95076_2965_1_109 q p) ec95076_2965_1_99 → @Eq Real (ec95076_2965_1_109 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_2965_1_68 q p) ec95076_2965_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_140 ec95076_2965_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_2965_1_68 q p) ec95076_2965_1_9) (ec95076_2965_1_109 q p) ec95076_2965_1_140 ec95076_2965_1_99 (ec95076_2965_1_236 q p)

private theorem ec95076_2965_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 2)) ec95076_2965_1_146) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_146 Bool.false (nat_lit 2) (ec95076_2965_1_238 q p)

private theorem ec95076_2965_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_2965_1_11 ec95076_2965_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_77 ec95076_2965_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_223 q p (ec95076_2965_1_205 q p)

private theorem ec95076_2965_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_77 ec95076_2965_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_242 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec95076_2965_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_2965_1_87 (ec95076_2965_1_21 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_94 ec95076_2965_1_93) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_190 q p ec95076_2965_1_87 (ec95076_2965_1_21 q p) ec95076_2965_1_94 ec95076_2965_1_93 (ec95076_2965_1_185 q p ec95076_2965_1_48 ec95076_2965_1_87 (ec95076_2965_1_166 q p) (ec95076_2965_1_208 q p)) (ec95076_2965_1_211 q p)

private theorem ec95076_2965_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 751)) ec95076_2965_1_135) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_135 Bool.false (nat_lit 751) (ec95076_2965_1_243 q p)

private theorem ec95076_2965_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_94 ec95076_2965_1_93) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_244 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_2965_1_82 (ec95076_2965_1_4 q p) (ec95076_2965_1_0 q p) ec95076_2965_1_201)

private theorem ec95076_2965_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_2965_1_109 q p) (ec95076_2965_1_66 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_98 ec95076_2965_1_81) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_189 q p (ec95076_2965_1_109 q p) (ec95076_2965_1_66 q p) ec95076_2965_1_98 ec95076_2965_1_81 (ec95076_2965_1_185 q p ec95076_2965_1_49 (ec95076_2965_1_109 q p) (ec95076_2965_1_171 q p) (ec95076_2965_1_207 q p)) (ec95076_2965_1_186 q p ec95076_2965_1_14 (ec95076_2965_1_66 q p) ec95076_2965_1_86 (ec95076_2965_1_214 q p))

private theorem ec95076_2965_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_2965_1_62 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_2965_1_21 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_90 ec95076_2965_1_96) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_192 q p (ec95076_2965_1_62 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_2965_1_21 q p)) ec95076_2965_1_90 ec95076_2965_1_96 (ec95076_2965_1_185 q p ec95076_2965_1_41 (ec95076_2965_1_62 q p) (ec95076_2965_1_157 q p) (ec95076_2965_1_210 q p)) (ec95076_2965_1_188 q p (ec95076_2965_1_21 q p) ec95076_2965_1_93 (nat_lit 3) (ec95076_2965_1_211 q p))

private theorem ec95076_2965_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_90 ec95076_2965_1_96) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_248 q p (ec95076_2965_1_46 q p).2.1

private theorem ec95076_2965_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_2965_1_137) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_137 Bool.false (nat_lit 191) (ec95076_2965_1_246 q p)

private theorem ec95076_2965_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_2965_1_136) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_136 Bool.false (nat_lit 15) (ec95076_2965_1_249 q p)

private theorem ec95076_2965_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_159 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_141 ec95076_2965_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_141 ec95076_2965_1_159 Bool.false Bool.false (ec95076_2965_1_250 q p)

private theorem ec95076_2965_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_2965_1_60 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_2965_1_21 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_97 ec95076_2965_1_84) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_2965_1_21 q p)) (ec95076_2965_1_60 q p) ec95076_2965_1_97 ec95076_2965_1_84 (ec95076_2965_1_196 q p (ec95076_2965_1_21 q p) ec95076_2965_1_92 (nat_lit 15) (ec95076_2965_1_185 q p ec95076_2965_1_45 (ec95076_2965_1_21 q p) (ec95076_2965_1_164 q p) (ec95076_2965_1_209 q p))) (ec95076_2965_1_186 q p ec95076_2965_1_28 (ec95076_2965_1_60 q p) (ec95076_2965_1_124 q p) (ec95076_2965_1_213 q p))

private theorem ec95076_2965_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_97 ec95076_2965_1_84) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_253 q p (ec95076_2965_1_15 q p ec95076_2965_1_16 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec95076_2965_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_2965_1_68 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_62 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_91 ec95076_2965_1_88) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_62 q p)) (ec95076_2965_1_68 q p) ec95076_2965_1_91 ec95076_2965_1_88 (ec95076_2965_1_195 q p (ec95076_2965_1_62 q p) ec95076_2965_1_91 (ec95076_2965_1_186 q p ec95076_2965_1_41 (ec95076_2965_1_62 q p) (ec95076_2965_1_157 q p) (ec95076_2965_1_210 q p))) (ec95076_2965_1_186 q p ec95076_2965_1_33 (ec95076_2965_1_68 q p) (ec95076_2965_1_150 q p) (ec95076_2965_1_212 q p))

private theorem ec95076_2965_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_91 ec95076_2965_1_88) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_255 q p (ec95076_2965_1_61 q p).1

private theorem ec95076_2965_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_2965_1_130) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_130 Bool.false (nat_lit 15) (ec95076_2965_1_254 q p)

private theorem ec95076_2965_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_2965_1_128) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_128 Bool.false (nat_lit 15) (ec95076_2965_1_256 q p)

private theorem ec95076_2965_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_139 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_133 ec95076_2965_1_139) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_133 ec95076_2965_1_139 Bool.false Bool.false (ec95076_2965_1_257 q p)

private theorem ec95076_2965_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_2965_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_2965_1_60 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_79 ec95076_2965_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_219 q p (ec95076_2965_1_185 q p ec95076_2965_1_28 (ec95076_2965_1_60 q p) (ec95076_2965_1_124 q p) (ec95076_2965_1_213 q p))

private theorem ec95076_2965_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_79 ec95076_2965_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_260 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_2965_1_55 q p)).1

private theorem ec95076_2965_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_2965_1_109 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_2965_1_68 q p) ec95076_2965_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_140 ec95076_2965_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_240 q p (ec95076_2965_1_186 q p ec95076_2965_1_49 (ec95076_2965_1_109 q p) (ec95076_2965_1_171 q p) (ec95076_2965_1_207 q p))

private theorem ec95076_2965_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_2965_1_125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_125 Bool.false (nat_lit 15) (ec95076_2965_1_261 q p)

private theorem ec95076_2965_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_156 ec95076_2965_1_149) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_156 ec95076_2965_1_149 Bool.false Bool.false (ec95076_2965_1_197 q p ec95076_2965_1_155 Bool.false (nat_lit 191) (ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_2965_1_12) ec95076_2965_1_10 ec95076_2965_1_120 ec95076_2965_1_112 (ec95076_2965_1_196 q p ec95076_2965_1_12 ec95076_2965_1_114 (nat_lit 4) (ec95076_2965_1_185 q p ec95076_2965_1_69 ec95076_2965_1_12 (ec95076_2965_1_179 q p) (ec95076_2965_1_183 q p))) (ec95076_2965_1_186 q p ec95076_2965_1_67 ec95076_2965_1_10 (ec95076_2965_1_178 q p) (ec95076_2965_1_200 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec95076_2965_1_241 q p)

private theorem ec95076_2965_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_131 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_127 ec95076_2965_1_131) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_127 ec95076_2965_1_131 Bool.false Bool.false (ec95076_2965_1_263 q p)

private theorem ec95076_2965_1_266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_170 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_169 ec95076_2965_1_170) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_169 ec95076_2965_1_170 Bool.false Bool.false (ec95076_2965_1_264 q p)

private theorem ec95076_2965_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_2965_1_58 ec95076_2965_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_75 ec95076_2965_1_76) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_224 q p (ec95076_2965_1_217 q p)

private theorem ec95076_2965_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_75 ec95076_2965_1_76) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_267 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_2965_1_58 ec95076_2965_1_23 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec95076_2965_1_269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_140 ec95076_2965_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_262 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_2965_1_106 q p) (ec95076_2965_1_63 q p) Bool.false (nat_lit 1) (nat_lit 2) (ec95076_2965_1_126 q p) (@Eq.refl Bool Bool.true)).1 (ec95076_2965_1_202 q p))

private theorem ec95076_2965_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 2533)) ec95076_2965_1_122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_122 Bool.false (nat_lit 2533) (ec95076_2965_1_268 q p)

private theorem ec95076_2965_1_271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_2965_1_158) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_197 q p ec95076_2965_1_158 Bool.false (nat_lit 15) (ec95076_2965_1_269 q p)

private theorem ec95076_2965_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_153 ec95076_2965_1_138) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_153 ec95076_2965_1_138 Bool.false Bool.false (ec95076_2965_1_197 q p ec95076_2965_1_151 Bool.false (nat_lit 15) (ec95076_2965_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_2965_1_11) ec95076_2965_1_9 ec95076_2965_1_107 ec95076_2965_1_104 (ec95076_2965_1_195 q p ec95076_2965_1_11 ec95076_2965_1_107 (ec95076_2965_1_205 q p)) (ec95076_2965_1_186 q p ec95076_2965_1_57 ec95076_2965_1_9 (ec95076_2965_1_176 q p) (ec95076_2965_1_204 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 2)))) (ec95076_2965_1_245 q p)

private theorem ec95076_2965_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_148 ec95076_2965_1_162) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_239 q p (ec95076_2965_1_235 q p)

private theorem ec95076_2965_1_274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_172 ec95076_2965_1_168) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_172 ec95076_2965_1_168 Bool.false Bool.false (ec95076_2965_1_273 q p)

private theorem ec95076_2965_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_83 ec95076_2965_1_123) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_234 q p (ec95076_2965_1_270 q p)

private theorem ec95076_2965_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_133 ec95076_2965_1_139) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_259 q p (ec95076_2965_1_251 q p)

private theorem ec95076_2965_1_277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_127 ec95076_2965_1_131) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_265 q p (ec95076_2965_1_258 q p)

private theorem ec95076_2965_1_278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_141 ec95076_2965_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_252 q p (ec95076_2965_1_271 q p)

private theorem ec95076_2965_1_279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_160 ec95076_2965_1_165) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_160 ec95076_2965_1_165 Bool.false Bool.false (ec95076_2965_1_277 q p)

private theorem ec95076_2965_1_280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_172 ec95076_2965_1_168) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_274 q p (ec95076_2965_1_272 q p)

private theorem ec95076_2965_1_281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) ec95076_2965_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_181 ec95076_2965_1_180) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p ec95076_2965_1_181 ec95076_2965_1_180 Bool.false Bool.false (ec95076_2965_1_280 q p)

private theorem ec95076_2965_1_282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_169 ec95076_2965_1_170) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_266 q p (ec95076_2965_1_278 q p)

private theorem ec95076_2965_1_283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_160 ec95076_2965_1_165) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_279 q p (ec95076_2965_1_276 q p)

private theorem ec95076_2965_1_284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add ec95076_2965_1_181 ec95076_2965_1_180) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_281 q p (ec95076_2965_1_282 q p)

private theorem ec95076_2965_1_285 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_2965_1_18 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_143 q p

private theorem ec95076_2965_1_286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) ec95076_2965_1_18 (ec95076_2965_1_132 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_144 q p

private theorem ec95076_2965_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_2965_1_18 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_142 q p

private theorem ec95076_2965_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2965_1_187 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_194 q p

private theorem ec95076_2965_1_293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) ec95076_2965_1_2 (ec95076_2965_1_113 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2965_1_173 q p

private theorem ec95076_2965_1_295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_2965_1_65 q p) (ec95076_2965_1_102 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_2965_1_65 q p) (ec95076_2965_1_102 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 30064) ec95076_2965_1_70 (ec95076_2965_1_182 q p) (Nat.add ec95076_2965_1_198 ec95076_2965_1_199) (ec95076_2965_1_292 q p ec95076_2965_1_198 ec95076_2965_1_199 Bool.true Bool.false (ec95076_2965_1_292 q p ec95076_2965_1_167 ec95076_2965_1_175 Bool.true Bool.false (ec95076_2965_1_292 q p ec95076_2965_1_134 ec95076_2965_1_152 Bool.true Bool.true (ec95076_2965_1_197 q p ec95076_2965_1_129 Bool.true (nat_lit 15) (ec95076_2965_1_247 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_2965_1_287 q p) (ec95076_2965_1_294 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_2965_1_294 q p) (ec95076_2965_1_102 q p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_2965_1_18 (ec95076_2965_1_132 q p) (Nat.add ec95076_2965_1_42 ec95076_2965_1_50) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_2965_1_287 q p) (nat_lit 0) (ec95076_2965_1_27 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_2965_1_288 q p)) (ec95076_2965_1_285 q p (nat_lit 1) (ec95076_2965_1_287 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_2965_1_293 q p)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_2965_1_288 q p) ec95076_2965_1_42 ec95076_2965_1_50 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_2965_1_288 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_2965_1_289 q p) (nat_lit 0) ec95076_2965_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_2965_1_288 q p)) (ec95076_2965_1_290 q p ec95076_2965_1_2 (ec95076_2965_1_289 q p) (ec95076_2965_1_291 q p) (ec95076_2965_1_286 q p)) (ec95076_2965_1_202 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_2965_1_288 q p) (ec95076_2965_1_289 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_2965_1_287 q p)) ec95076_2965_1_38 ec95076_2965_1_34 (ec95076_2965_1_285 q p ec95076_2965_1_2 (ec95076_2965_1_289 q p) (ec95076_2965_1_291 q p) (ec95076_2965_1_286 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_2965_1_288 q p) (ec95076_2965_1_287 q p) ec95076_2965_1_31 (nat_lit 2) (ec95076_2965_1_290 q p (nat_lit 1) (ec95076_2965_1_287 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_2965_1_293 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec95076_2965_1_287 q p) (ec95076_2965_1_289 q p) Bool.false (nat_lit 1) (nat_lit 1) (ec95076_2965_1_126 q p)))))))) (ec95076_2965_1_275 q p)) (ec95076_2965_1_283 q p)) (ec95076_2965_1_284 q p)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem zone_strip : l.zone i ⊆ l.strip i := by
  rintro P ⟨h, -⟩
  exact le_trans h.le (by 
                            exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_2965_1_65 q p) (ec95076_2965_1_102 q p)) (ec95076_2965_1_295 q p)))

theorem zone_one (hi : 1 ≤ i) (h : P ∈ l.zone i) : 1 ≤ P 0 :=
  hz_one hi (zone_band_q846 h).1

/-! ### The degree-zero controller -/

private theorem ec95076_12065_1_24 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec95076_12065_1_31 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (@LT.lt Real Real.instLT (ec95076_12065_1_8 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec95076_12065_1_8 q p)

private theorem ec95076_12065_1_53 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

private theorem ec95076_12065_1_54 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LE.le Real Real.instLE (ec95076_12065_1_8 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_12065_1_8 q p)

private theorem ec95076_12065_1_64 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec95076_12065_1_53 (nat_lit 1)

private theorem ec95076_12065_1_120 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec95076_12065_1_132 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1956) ec95076_12065_1_86 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s ec95076_12065_1_86 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_143 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_146 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_149 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec95076_12065_1_94 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_164 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_170 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s ec95076_12065_1_94 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_174 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_31 q p ec95076_12065_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1

private theorem ec95076_12065_1_255 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec95076_12065_1_256 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec95076_12065_1_300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_12065_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LE.le Real Real.instLE (ec95076_12065_1_8 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_54 q p ec95076_12065_1_45 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_12065_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_38)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_12065_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_54 q p ec95076_12065_1_38 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec95076_12065_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_12065_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_300 q p).2.1

private theorem ec95076_12065_1_404 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec95076_12065_1_61 (ec95076_12065_1_352 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_12065_1_61 (ec95076_12065_1_352 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec95076_12065_1_61 (ec95076_12065_1_352 q p)

private theorem ec95076_12065_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_12065_1_350 ec95076_12065_1_45) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_12065_1_45) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_12065_1_45) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_12065_1_350 ec95076_12065_1_45 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec95076_12065_1_447 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec95076_12065_1_358) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec95076_12065_1_61)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_12065_1_358 ec95076_12065_1_61 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec95076_12065_1_480 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_481 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_482 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_483 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 ec95076_12065_1_95 ec95076_12065_1_443 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_486 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_485

private theorem ec95076_12065_1_488 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_485

private theorem ec95076_12065_1_490 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_485 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_485 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_485

private theorem ec95076_12065_1_494 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2768900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2768900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2768900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_46 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)

private theorem ec95076_12065_1_498 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2768900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2768900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2768900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_46 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)

private theorem ec95076_12065_1_500 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) ec95076_12065_1_46 (ec95076_12065_1_464 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)

private theorem ec95076_12065_1_501 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_495 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_495 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_495 q p)

private theorem ec95076_12065_1_532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_534 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_535 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_165 ec95076_12065_1_502 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_536 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_537 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_533

private theorem ec95076_12065_1_539 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_533

private theorem ec95076_12065_1_540 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_533

private theorem ec95076_12065_1_541 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_533

private theorem ec95076_12065_1_542 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_533

private theorem ec95076_12065_1_543 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 ec95076_12065_1_77 ec95076_12065_1_512 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_544 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_546 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_548 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)

private theorem ec95076_12065_1_549 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_551 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_547

private theorem ec95076_12065_1_552 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_547

private theorem ec95076_12065_1_553 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_547 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_547

private theorem ec95076_12065_1_554 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_558 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) ec95076_12065_1_87 (ec95076_12065_1_524 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) ec95076_12065_1_74 (ec95076_12065_1_523 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_560 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_563 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528

private theorem ec95076_12065_1_564 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) ec95076_12065_1_98 (ec95076_12065_1_521 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_566 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_98 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_567 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_568 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_98 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_569 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528

private theorem ec95076_12065_1_570 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 ec95076_12065_1_40 ec95076_12065_1_528 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528

private theorem ec95076_12065_1_573 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_571 q p)

private theorem ec95076_12065_1_574 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_556 q p)

private theorem ec95076_12065_1_575 :
    @LE.le Real Real.instLE ec95076_12065_1_61 ec95076_12065_1_358 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_447

private theorem ec95076_12065_1_577 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_556 q p)

private theorem ec95076_12065_1_578 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_571 q p)

private theorem ec95076_12065_1_579 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_561 q p)

private theorem ec95076_12065_1_580 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_556 q p)

private theorem ec95076_12065_1_581 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_561 q p)

private theorem ec95076_12065_1_582 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_571 q p)

private theorem ec95076_12065_1_583 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_561 q p)

private theorem ec95076_12065_1_584 :
    @LE.le Real Real.instLE ec95076_12065_1_358 ec95076_12065_1_61 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_447

private theorem ec95076_12065_1_596 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec95076_12065_1_465) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_12065_1_465 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_12065_1_418

private theorem ec95076_12065_1_600 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_96 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_603 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_86 d) :=
  ec95076_12065_1_143 ec95076_12065_1_588

private theorem ec95076_12065_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 d t :=
  ec95076_12065_1_174 ec95076_12065_1_588

private theorem ec95076_12065_1_605 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) ec95076_12065_1_96 (ec95076_12065_1_589 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_606 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_86 d) :=
  ec95076_12065_1_173 ec95076_12065_1_588

private theorem ec95076_12065_1_607 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_96 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 ec95076_12065_1_86 ec95076_12065_1_588 :=
  ec95076_12065_1_134 ec95076_12065_1_588

private theorem ec95076_12065_1_609 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_610 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_601 q p)

private theorem ec95076_12065_1_611 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_86 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_173 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_612 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_174 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_601 q p)

private theorem ec95076_12065_1_615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_86 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_143 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) ec95076_12065_1_86 (ec95076_12065_1_591 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_134 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_617 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_602

private theorem ec95076_12065_1_618 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_602

private theorem ec95076_12065_1_619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_601 q p)

private theorem ec95076_12065_1_620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_613 q p)

private theorem ec95076_12065_1_621 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_613 q p)

private theorem ec95076_12065_1_625 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_613 q p)

private theorem ec95076_12065_1_631 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_91 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_632 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) ec95076_12065_1_91 (ec95076_12065_1_597 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_634 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_91 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_635 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_629 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_629 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_629 q p)

private theorem ec95076_12065_1_644 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) ec95076_12065_1_80 (ec95076_12065_1_622 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_80 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) ec95076_12065_1_94 (ec95076_12065_1_623 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_170 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_647 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_146 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_648 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_164 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_649 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_136 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_651 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_653 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_80 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_655 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_650 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_650 q p)

private theorem ec95076_12065_1_656 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_650 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_650 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_650 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_650 q p)

private theorem ec95076_12065_1_658 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_659 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_88 (ec95076_12065_1_636 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_661 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_662 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_664 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_665 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_667 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_668 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) ec95076_12065_1_61 ec95076_12065_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec95076_12065_1_61) (Nat.mul n ec95076_12065_1_152) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_619 q p ec95076_12065_1_61 ec95076_12065_1_152

private theorem ec95076_12065_1_672 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_139 (ec95076_12065_1_654 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_676 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_677 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_679 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_680 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_681 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_689 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 ec95076_12065_1_57 ec95076_12065_1_355 :=
  ec95076_12065_1_481 ec95076_12065_1_57 ec95076_12065_1_34 ec95076_12065_1_355 ec95076_12065_1_483

private theorem ec95076_12065_1_692 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_693 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_97 (ec95076_12065_1_690 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_694 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_697 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_698 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_695 q p)

private theorem ec95076_12065_1_699 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) ec95076_12065_1_12 ec95076_12065_1_215 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) ec95076_12065_1_12 (ec95076_12065_1_352 q p) ec95076_12065_1_215 (ec95076_12065_1_500 q p)

private theorem ec95076_12065_1_700 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_695 q p)

private theorem ec95076_12065_1_705 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_178 (ec95076_12065_1_701 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_706 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_707 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_711 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_712 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_715 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_94 (ec95076_12065_1_704 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_170 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_136 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_718 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_146 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_719 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_164 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_721 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_73 ec95076_12065_1_438 :=
  ec95076_12065_1_532 ec95076_12065_1_73 ec95076_12065_1_30 ec95076_12065_1_438 ec95076_12065_1_535

private theorem ec95076_12065_1_723 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 ec95076_12065_1_55 ec95076_12065_1_468 :=
  ec95076_12065_1_544 ec95076_12065_1_55 ec95076_12065_1_34 ec95076_12065_1_468 ec95076_12065_1_543

private theorem ec95076_12065_1_724 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_725 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_727 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_728 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_147 (ec95076_12065_1_720 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_729 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_730 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_731 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_732 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_733 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) ec95076_12065_1_59 (ec95076_12065_1_470 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_570 q p ec95076_12065_1_59 (ec95076_12065_1_44 q p) (ec95076_12065_1_470 q p) (ec95076_12065_1_558 q p)

private theorem ec95076_12065_1_735 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) ec95076_12065_1_39 (ec95076_12065_1_471 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_567 q p ec95076_12065_1_39 (ec95076_12065_1_44 q p) (ec95076_12065_1_471 q p) (ec95076_12065_1_564 q p)

private theorem ec95076_12065_1_736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) ec95076_12065_1_37 (ec95076_12065_1_474 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_562 q p ec95076_12065_1_37 (ec95076_12065_1_44 q p) (ec95076_12065_1_474 q p) (ec95076_12065_1_559 q p)

private theorem ec95076_12065_1_737 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 ec95076_12065_1_5 ec95076_12065_1_219 :=
  ec95076_12065_1_481 ec95076_12065_1_5 ec95076_12065_1_30 ec95076_12065_1_219 ec95076_12065_1_689

private theorem ec95076_12065_1_738 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 ec95076_12065_1_23 ec95076_12065_1_228 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 ec95076_12065_1_23 ec95076_12065_1_465 ec95076_12065_1_228 ec95076_12065_1_572

private theorem ec95076_12065_1_739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_46 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_498 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2768900)) (ec95076_12065_1_699 q p)

private theorem ec95076_12065_1_744 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) ec95076_12065_1_56 (ec95076_12065_1_472 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_609 q p ec95076_12065_1_56 (ec95076_12065_1_352 q p) (ec95076_12065_1_472 q p) (ec95076_12065_1_605 q p)

private theorem ec95076_12065_1_745 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 ec95076_12065_1_51 ec95076_12065_1_531 :=
  ec95076_12065_1_604 ec95076_12065_1_51 ec95076_12065_1_33 ec95076_12065_1_531 ec95076_12065_1_608

private theorem ec95076_12065_1_746 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) ec95076_12065_1_51 ec95076_12065_1_531 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_612 q p ec95076_12065_1_51 (ec95076_12065_1_44 q p) ec95076_12065_1_531 (ec95076_12065_1_616 q p)

private theorem ec95076_12065_1_747 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) ec95076_12065_1_35 (ec95076_12065_1_491 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_635 q p ec95076_12065_1_35 (ec95076_12065_1_360 q p) (ec95076_12065_1_491 q p) (ec95076_12065_1_632 q p)

private theorem ec95076_12065_1_748 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_36 ec95076_12065_1_351 :=
  ec95076_12065_1_532 ec95076_12065_1_36 ec95076_12065_1_32 ec95076_12065_1_351 ec95076_12065_1_721

private theorem ec95076_12065_1_750 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) ec95076_12065_1_52 (ec95076_12065_1_516 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_651 q p ec95076_12065_1_52 (ec95076_12065_1_352 q p) (ec95076_12065_1_516 q p) (ec95076_12065_1_644 q p)

private theorem ec95076_12065_1_751 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p)) (ec95076_12065_1_352 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 ec95076_12065_1_58) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_647 q p ec95076_12065_1_58 (ec95076_12065_1_352 q p) (ec95076_12065_1_518 q p) (ec95076_12065_1_646 q p)

private theorem ec95076_12065_1_752 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) ec95076_12065_1_58 (ec95076_12065_1_518 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_649 q p ec95076_12065_1_58 (ec95076_12065_1_352 q p) (ec95076_12065_1_518 q p) (ec95076_12065_1_646 q p)

private theorem ec95076_12065_1_753 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 ec95076_12065_1_1 ec95076_12065_1_226 :=
  ec95076_12065_1_544 ec95076_12065_1_1 ec95076_12065_1_358 ec95076_12065_1_226 ec95076_12065_1_723

private theorem ec95076_12065_1_755 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_43 (ec95076_12065_1_514 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_658 q p ec95076_12065_1_43 (ec95076_12065_1_365 q p) (ec95076_12065_1_514 q p) (ec95076_12065_1_659 q p)

private theorem ec95076_12065_1_757 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) ec95076_12065_1_21 ec95076_12065_1_243 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_562 q p ec95076_12065_1_21 (ec95076_12065_1_362 q p) ec95076_12065_1_243 (ec95076_12065_1_736 q p)

private theorem ec95076_12065_1_758 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) ec95076_12065_1_2 ec95076_12065_1_189 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_570 q p ec95076_12065_1_2 (ec95076_12065_1_360 q p) ec95076_12065_1_189 (ec95076_12065_1_733 q p)

private theorem ec95076_12065_1_759 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) ec95076_12065_1_28 ec95076_12065_1_242 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_567 q p ec95076_12065_1_28 (ec95076_12065_1_361 q p) ec95076_12065_1_242 (ec95076_12065_1_735 q p)

private theorem ec95076_12065_1_760 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_84 (ec95076_12065_1_538 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_676 q p ec95076_12065_1_84 ec95076_12065_1_358 (ec95076_12065_1_538 q p) (ec95076_12065_1_672 q p)

private theorem ec95076_12065_1_762 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_17 ec95076_12065_1_223 :=
  ec95076_12065_1_532 ec95076_12065_1_17 ec95076_12065_1_33 ec95076_12065_1_223 ec95076_12065_1_748

private theorem ec95076_12065_1_765 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) ec95076_12065_1_11 ec95076_12065_1_234 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_609 q p ec95076_12065_1_11 (ec95076_12065_1_361 q p) ec95076_12065_1_234 (ec95076_12065_1_744 q p)

private theorem ec95076_12065_1_766 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 ec95076_12065_1_3 ec95076_12065_1_230 :=
  ec95076_12065_1_604 ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 ec95076_12065_1_745

private theorem ec95076_12065_1_767 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) ec95076_12065_1_3 ec95076_12065_1_230 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_612 q p ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 (ec95076_12065_1_746 q p)

private theorem ec95076_12065_1_768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) ec95076_12065_1_4 (ec95076_12065_1_433 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_635 q p ec95076_12065_1_4 ec95076_12065_1_61 (ec95076_12065_1_433 q p) (ec95076_12065_1_747 q p)

private theorem ec95076_12065_1_770 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_50 (ec95076_12065_1_640 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_692 q p ec95076_12065_1_50 (ec95076_12065_1_362 q p) (ec95076_12065_1_640 q p) (ec95076_12065_1_693 q p)

private theorem ec95076_12065_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_12065_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_165 (nat_lit 1)) :=
  ec95076_12065_1_536 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec95076_12065_1_762

private theorem ec95076_12065_1_774 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) ec95076_12065_1_13 ec95076_12065_1_213 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_649 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) ec95076_12065_1_213 (ec95076_12065_1_752 q p)

private theorem ec95076_12065_1_775 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) ec95076_12065_1_20 ec95076_12065_1_229 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_651 q p ec95076_12065_1_20 (ec95076_12065_1_453 q p) ec95076_12065_1_229 (ec95076_12065_1_750 q p)

private theorem ec95076_12065_1_776 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_16 ec95076_12065_1_206 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_658 q p ec95076_12065_1_16 (ec95076_12065_1_453 q p) ec95076_12065_1_206 (ec95076_12065_1_755 q p)

private theorem ec95076_12065_1_777 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_79 ec95076_12065_1_530 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_707 q p ec95076_12065_1_79 (ec95076_12065_1_590 q p) ec95076_12065_1_530 (ec95076_12065_1_705 q p)

private theorem ec95076_12065_1_779 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_96 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_600 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115605568)) (ec95076_12065_1_765 q p)

private theorem ec95076_12065_1_780 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_58 (ec95076_12065_1_687 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_716 q p ec95076_12065_1_58 (ec95076_12065_1_365 q p) (ec95076_12065_1_687 q p) (ec95076_12065_1_715 q p)

private theorem ec95076_12065_1_781 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_390 (ec95076_12065_1_778 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_782 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_783 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_390 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_785 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_390 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_786 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_788 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_789 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_790 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_791 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_792 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_793 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_794 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_41 (ec95076_12065_1_489 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_676 q p ec95076_12065_1_41 ec95076_12065_1_129 (ec95076_12065_1_489 q p) (ec95076_12065_1_760 q p)

private theorem ec95076_12065_1_796 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_83 (ec95076_12065_1_696 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_725 q p ec95076_12065_1_83 (ec95076_12065_1_365 q p) (ec95076_12065_1_696 q p) (ec95076_12065_1_728 q p)

private theorem ec95076_12065_1_797 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_88 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_661 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12259964326927113589125711584710181102159796136776302592)) (ec95076_12065_1_776 q p)

private theorem ec95076_12065_1_798 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_7 ec95076_12065_1_197 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_692 q p ec95076_12065_1_7 (ec95076_12065_1_590 q p) ec95076_12065_1_197 (ec95076_12065_1_770 q p)

private theorem ec95076_12065_1_799 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_27 (ec95076_12065_1_425 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_676 q p ec95076_12065_1_27 ec95076_12065_1_61 (ec95076_12065_1_425 q p) (ec95076_12065_1_794 q p)

private theorem ec95076_12065_1_800 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_139 ec95076_12065_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_675 q p ec95076_12065_1_27 ec95076_12065_1_61 (ec95076_12065_1_425 q p) (ec95076_12065_1_794 q p)

private theorem ec95076_12065_1_801 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_47 ec95076_12065_1_375 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_707 q p ec95076_12065_1_47 ec95076_12065_1_358 ec95076_12065_1_375 (ec95076_12065_1_777 q p)

private theorem ec95076_12065_1_802 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 ec95076_12065_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_718 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) (ec95076_12065_1_594 q p) (ec95076_12065_1_780 q p)

private theorem ec95076_12065_1_803 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_13 (ec95076_12065_1_594 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_716 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) (ec95076_12065_1_594 q p) (ec95076_12065_1_780 q p)

private theorem ec95076_12065_1_805 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_18 ec95076_12065_1_199 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_707 q p ec95076_12065_1_18 ec95076_12065_1_129 ec95076_12065_1_199 (ec95076_12065_1_801 q p)

private theorem ec95076_12065_1_806 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_42 (ec95076_12065_1_630 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_725 q p ec95076_12065_1_42 (ec95076_12065_1_453 q p) (ec95076_12065_1_630 q p) (ec95076_12065_1_796 q p)

private theorem ec95076_12065_1_807 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_706 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3460)) (ec95076_12065_1_805 q p)

private theorem ec95076_12065_1_808 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_15 ec95076_12065_1_205 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_725 q p ec95076_12065_1_15 (ec95076_12065_1_585 q p) ec95076_12065_1_205 (ec95076_12065_1_806 q p)

private theorem ec95076_12065_1_809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_147 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_724 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 664613997892458157812832414654791680)) (ec95076_12065_1_808 q p)

private theorem ec95076_12065_1_810 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_372 (ec95076_12065_1_772 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_372 ec95076_12065_1_34 (ec95076_12065_1_772 q p) (ec95076_12065_1_781 q p)

private theorem ec95076_12065_1_811 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_465 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 (Nat.add ec95076_12065_1_252 ec95076_12065_1_343) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_465 (nat_lit 0) (ec95076_12065_1_60 ec95076_12065_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_12065_1_555) (ec95076_12065_1_569 ec95076_12065_1_23 ec95076_12065_1_465 ec95076_12065_1_228 ec95076_12065_1_572) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_555 ec95076_12065_1_252 ec95076_12065_1_343 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_555 ec95076_12065_1_156 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_12065_1_555 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_12065_1_555) (ec95076_12065_1_563 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_12065_1_738) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec95076_12065_1_61) ec95076_12065_1_465 ec95076_12065_1_138 ec95076_12065_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_555 ec95076_12065_1_61 ec95076_12065_1_81 (nat_lit 10000) (ec95076_12065_1_569 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_12065_1_738)) (ec95076_12065_1_563 ec95076_12065_1_23 ec95076_12065_1_465 ec95076_12065_1_228 ec95076_12065_1_572) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_12065_1_465 ec95076_12065_1_61 Bool.false (nat_lit 10000) (nat_lit 0) ec95076_12065_1_418)))

private theorem ec95076_12065_1_812 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec95076_12065_1_465) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_12065_1_465 (ec95076_12065_1_8 q p) (ec95076_12065_1_24 q p) ec95076_12065_1_811

private theorem ec95076_12065_1_813 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_357 (ec95076_12065_1_769 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_357 ec95076_12065_1_30 (ec95076_12065_1_769 q p) (ec95076_12065_1_810 q p)

private theorem ec95076_12065_1_814 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_344 (ec95076_12065_1_764 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_344 (ec95076_12065_1_44 q p) (ec95076_12065_1_764 q p) (ec95076_12065_1_813 q p)

private theorem ec95076_12065_1_815 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) (ec95076_12065_1_44 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_390 ec95076_12065_1_344) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_785 q p ec95076_12065_1_344 (ec95076_12065_1_44 q p) (ec95076_12065_1_764 q p) (ec95076_12065_1_813 q p)

private theorem ec95076_12065_1_816 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_331 (ec95076_12065_1_761 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_331 ec95076_12065_1_32 (ec95076_12065_1_761 q p) (ec95076_12065_1_814 q p)

private theorem ec95076_12065_1_817 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_325 (ec95076_12065_1_756 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_325 (ec95076_12065_1_362 q p) (ec95076_12065_1_756 q p) (ec95076_12065_1_816 q p)

private theorem ec95076_12065_1_818 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_295 (ec95076_12065_1_749 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_295 ec95076_12065_1_33 (ec95076_12065_1_749 q p) (ec95076_12065_1_817 q p)

private theorem ec95076_12065_1_819 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_208 (ec95076_12065_1_741 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_208 (ec95076_12065_1_462 q p) (ec95076_12065_1_741 q p) (ec95076_12065_1_818 q p)

private theorem ec95076_12065_1_820 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_135 (ec95076_12065_1_691 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_135 (ec95076_12065_1_590 q p) (ec95076_12065_1_691 q p) (ec95076_12065_1_819 q p)

private theorem ec95076_12065_1_821 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_75 (ec95076_12065_1_592 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_75 ec95076_12065_1_475 (ec95076_12065_1_592 q p) (ec95076_12065_1_820 q p)

private theorem ec95076_12065_1_822 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_49 ec95076_12065_1_466 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_49 (ec95076_12065_1_361 q p) ec95076_12065_1_466 (ec95076_12065_1_821 q p)

private theorem ec95076_12065_1_823 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) ec95076_12065_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_390 ec95076_12065_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_785 q p ec95076_12065_1_0 ec95076_12065_1_358 ec95076_12065_1_195 (ec95076_12065_1_822 q p)

private theorem ec95076_12065_1_824 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_0 ec95076_12065_1_195 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_0 ec95076_12065_1_358 ec95076_12065_1_195 (ec95076_12065_1_822 q p)

private theorem ec95076_12065_1_825 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_12065_1_358) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_390 ec95076_12065_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_783 q p ec95076_12065_1_0 ec95076_12065_1_358 ec95076_12065_1_195 (ec95076_12065_1_822 q p)

private theorem ec95076_12065_1_826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec95076_12065_1_358) (Nat.mul (nat_lit 1) ec95076_12065_1_420) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_786 q p ec95076_12065_1_358 ec95076_12065_1_420 (nat_lit 1) (ec95076_12065_1_823 q p)

private theorem ec95076_12065_1_827 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_576 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_448 ec95076_12065_1_576) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_448 ec95076_12065_1_576 Bool.true Bool.false (ec95076_12065_1_791 q p ec95076_12065_1_421 Bool.true (nat_lit 785) (ec95076_12065_1_793 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_784 q p)) (ec95076_12065_1_785 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10384)) (ec95076_12065_1_824 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec95076_12065_1_828 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_475 (ec95076_12065_1_44 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_452 ec95076_12065_1_505) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p ec95076_12065_1_475 (ec95076_12065_1_44 q p) ec95076_12065_1_452 ec95076_12065_1_505 (ec95076_12065_1_783 q p ec95076_12065_1_75 ec95076_12065_1_475 (ec95076_12065_1_592 q p) (ec95076_12065_1_820 q p)) (ec95076_12065_1_815 q p)

private theorem ec95076_12065_1_829 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_602 (Nat.add ec95076_12065_1_402 ec95076_12065_1_417) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_602 ec95076_12065_1_402 ec95076_12065_1_417 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_602 ec95076_12065_1_126 ec95076_12065_1_62 ec95076_12065_1_200 ec95076_12065_1_308 (ec95076_12065_1_617 ec95076_12065_1_61 ec95076_12065_1_163 (nat_lit 425) (ec95076_12065_1_606 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec95076_12065_1_766)) (ec95076_12065_1_618 ec95076_12065_1_33 ec95076_12065_1_291 (nat_lit 32) (ec95076_12065_1_603 ec95076_12065_1_51 ec95076_12065_1_33 ec95076_12065_1_531 ec95076_12065_1_608)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (Nat.add ec95076_12065_1_428 ec95076_12065_1_657) ec95076_12065_1_126 ec95076_12065_1_62 (Nat.mul (nat_lit 425) ec95076_12065_1_240) (Nat.mul (nat_lit 32) ec95076_12065_1_292) (ec95076_12065_1_541 ec95076_12065_1_61 ec95076_12065_1_240 (nat_lit 425) (ec95076_12065_1_534 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec95076_12065_1_762)) (ec95076_12065_1_537 ec95076_12065_1_33 ec95076_12065_1_292 (nat_lit 32) (ec95076_12065_1_536 ec95076_12065_1_17 ec95076_12065_1_33 ec95076_12065_1_223 ec95076_12065_1_748)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_542 ec95076_12065_1_428 ec95076_12065_1_657 Bool.false Bool.false (ec95076_12065_1_540 ec95076_12065_1_408 Bool.false (nat_lit 127) (ec95076_12065_1_539 ec95076_12065_1_61 ec95076_12065_1_32 ec95076_12065_1_212 ec95076_12065_1_306 ec95076_12065_1_773 (ec95076_12065_1_534 ec95076_12065_1_36 ec95076_12065_1_32 ec95076_12065_1_351 ec95076_12065_1_721) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec95076_12065_1_61 ec95076_12065_1_358 ec95076_12065_1_32 ec95076_12065_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_12065_1_32 ec95076_12065_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec95076_12065_1_542 ec95076_12065_1_449 ec95076_12065_1_529 Bool.false Bool.false (ec95076_12065_1_539 ec95076_12065_1_110 ec95076_12065_1_70 ec95076_12065_1_294 ec95076_12065_1_346 (ec95076_12065_1_537 ec95076_12065_1_61 ec95076_12065_1_212 (nat_lit 297) ec95076_12065_1_773) (ec95076_12065_1_541 ec95076_12065_1_30 ec95076_12065_1_337 (nat_lit 32) (ec95076_12065_1_534 ec95076_12065_1_73 ec95076_12065_1_30 ec95076_12065_1_438 ec95076_12065_1_535)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (Nat.add ec95076_12065_1_430 ec95076_12065_1_427) ec95076_12065_1_110 ec95076_12065_1_70 (Nat.mul (nat_lit 297) ec95076_12065_1_151) (Nat.mul (nat_lit 32) ec95076_12065_1_202) (ec95076_12065_1_488 ec95076_12065_1_61 ec95076_12065_1_151 (nat_lit 297) (ec95076_12065_1_480 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec95076_12065_1_737)) (ec95076_12065_1_486 ec95076_12065_1_30 ec95076_12065_1_202 (nat_lit 32) (ec95076_12065_1_482 ec95076_12065_1_5 ec95076_12065_1_30 ec95076_12065_1_219 ec95076_12065_1_689)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_485 ec95076_12065_1_430 ec95076_12065_1_427 Bool.false Bool.false (ec95076_12065_1_490 ec95076_12065_1_406 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_485 ec95076_12065_1_110 ec95076_12065_1_65 ec95076_12065_1_245 ec95076_12065_1_314 (ec95076_12065_1_486 ec95076_12065_1_61 ec95076_12065_1_142 (nat_lit 297) (ec95076_12065_1_482 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec95076_12065_1_737)) (ec95076_12065_1_488 ec95076_12065_1_34 ec95076_12065_1_275 (nat_lit 128) (ec95076_12065_1_480 ec95076_12065_1_57 ec95076_12065_1_34 ec95076_12065_1_355 ec95076_12065_1_483)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (Nat.add ec95076_12065_1_376 ec95076_12065_1_424) ec95076_12065_1_110 ec95076_12065_1_65 (Nat.mul (nat_lit 297) ec95076_12065_1_166) (Nat.mul (nat_lit 128) ec95076_12065_1_285) (ec95076_12065_1_551 ec95076_12065_1_61 ec95076_12065_1_166 (nat_lit 297) (ec95076_12065_1_549 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec95076_12065_1_753)) (ec95076_12065_1_552 ec95076_12065_1_34 ec95076_12065_1_285 (nat_lit 128) (ec95076_12065_1_546 ec95076_12065_1_55 ec95076_12065_1_34 ec95076_12065_1_468 ec95076_12065_1_543)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_547 ec95076_12065_1_376 ec95076_12065_1_424 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_547 ec95076_12065_1_359 Bool.false (nat_lit 593) (ec95076_12065_1_553 ec95076_12065_1_61 ec95076_12065_1_358 ec95076_12065_1_169 ec95076_12065_1_193 (ec95076_12065_1_546 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec95076_12065_1_753) (ec95076_12065_1_549 ec95076_12065_1_1 ec95076_12065_1_358 ec95076_12065_1_226 ec95076_12065_1_723) ec95076_12065_1_575)) (ec95076_12065_1_553 ec95076_12065_1_367 ec95076_12065_1_71 ec95076_12065_1_296 ec95076_12065_1_323 (ec95076_12065_1_552 ec95076_12065_1_358 ec95076_12065_1_246 (nat_lit 594) (ec95076_12065_1_546 ec95076_12065_1_1 ec95076_12065_1_358 ec95076_12065_1_226 ec95076_12065_1_723)) (ec95076_12065_1_551 ec95076_12065_1_34 ec95076_12065_1_268 (nat_lit 256) (ec95076_12065_1_549 ec95076_12065_1_55 ec95076_12065_1_34 ec95076_12065_1_468 ec95076_12065_1_543)) ec95076_12065_1_256))))) (ec95076_12065_1_490 ec95076_12065_1_409 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_485 ec95076_12065_1_66 ec95076_12065_1_30 ec95076_12065_1_326 ec95076_12065_1_237 (ec95076_12065_1_486 ec95076_12065_1_34 ec95076_12065_1_259 (nat_lit 4) (ec95076_12065_1_482 ec95076_12065_1_57 ec95076_12065_1_34 ec95076_12065_1_355 ec95076_12065_1_483)) (ec95076_12065_1_480 ec95076_12065_1_5 ec95076_12065_1_30 ec95076_12065_1_219 ec95076_12065_1_689) ec95076_12065_1_120))))) (ec95076_12065_1_540 ec95076_12065_1_517 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_533 ec95076_12065_1_239 ec95076_12065_1_33 ec95076_12065_1_463 ec95076_12065_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec95076_12065_1_533 ec95076_12065_1_63 ec95076_12065_1_30 ec95076_12065_1_334 ec95076_12065_1_340 (ec95076_12065_1_537 ec95076_12065_1_32 ec95076_12065_1_322 (nat_lit 4) (ec95076_12065_1_536 ec95076_12065_1_36 ec95076_12065_1_32 ec95076_12065_1_351 ec95076_12065_1_721)) (ec95076_12065_1_536 ec95076_12065_1_73 ec95076_12065_1_30 ec95076_12065_1_438 ec95076_12065_1_535)) (ec95076_12065_1_534 ec95076_12065_1_17 ec95076_12065_1_33 ec95076_12065_1_223 ec95076_12065_1_748) ec95076_12065_1_255)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_602 ec95076_12065_1_388 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_602 ec95076_12065_1_33 ec95076_12065_1_475 ec95076_12065_1_280 ec95076_12065_1_233 (ec95076_12065_1_606 ec95076_12065_1_51 ec95076_12065_1_33 ec95076_12065_1_531 ec95076_12065_1_608) (ec95076_12065_1_603 ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 ec95076_12065_1_745) ec95076_12065_1_596))

private theorem ec95076_12065_1_830 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_367 ec95076_12065_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_442 ec95076_12065_1_525) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p ec95076_12065_1_367 ec95076_12065_1_71 ec95076_12065_1_442 ec95076_12065_1_525 (ec95076_12065_1_792 q p ec95076_12065_1_358 ec95076_12065_1_422 (nat_lit 594) (ec95076_12065_1_825 q p)) (ec95076_12065_1_786 q p ec95076_12065_1_34 ec95076_12065_1_515 (nat_lit 256) (ec95076_12065_1_785 q p ec95076_12065_1_372 ec95076_12065_1_34 (ec95076_12065_1_772 q p) (ec95076_12065_1_781 q p)))

private theorem ec95076_12065_1_831 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_442 ec95076_12065_1_525) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_830 q p ec95076_12065_1_256

private theorem ec95076_12065_1_832 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_643 ec95076_12065_1_642) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_643 ec95076_12065_1_642 Bool.false Bool.false (ec95076_12065_1_831 q p)

private theorem ec95076_12065_1_833 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_12065_1_361 q p) (ec95076_12065_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_444 ec95076_12065_1_510) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_784 q p) (ec95076_12065_1_361 q p) (ec95076_12065_1_72 q p) ec95076_12065_1_444 ec95076_12065_1_510 (ec95076_12065_1_783 q p ec95076_12065_1_49 (ec95076_12065_1_361 q p) ec95076_12065_1_466 (ec95076_12065_1_821 q p)) (ec95076_12065_1_786 q p (ec95076_12065_1_44 q p) ec95076_12065_1_505 (nat_lit 2) (ec95076_12065_1_815 q p))

private theorem ec95076_12065_1_834 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_12065_1_362 q p) (ec95076_12065_1_590 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_492 ec95076_12065_1_458) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_793 q p (ec95076_12065_1_362 q p) (ec95076_12065_1_590 q p) ec95076_12065_1_492 ec95076_12065_1_458 (ec95076_12065_1_783 q p ec95076_12065_1_325 (ec95076_12065_1_362 q p) (ec95076_12065_1_756 q p) (ec95076_12065_1_816 q p)) (ec95076_12065_1_785 q p ec95076_12065_1_135 (ec95076_12065_1_590 q p) (ec95076_12065_1_691 q p) (ec95076_12065_1_819 q p))

private theorem ec95076_12065_1_835 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_444 ec95076_12065_1_510) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_833 q p (ec95076_12065_1_302 q p)

private theorem ec95076_12065_1_836 :
    @LE.le Real Real.instLE ec95076_12065_1_126 ec95076_12065_1_484 :=
  ec95076_12065_1_132 ec95076_12065_1_588 (Nat.add ec95076_12065_1_402 ec95076_12065_1_417) ec95076_12065_1_126 ec95076_12065_1_484 ec95076_12065_1_203 (Nat.mul (nat_lit 32) ec95076_12065_1_196) (ec95076_12065_1_618 ec95076_12065_1_61 ec95076_12065_1_171 (nat_lit 425) (ec95076_12065_1_603 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec95076_12065_1_766)) (ec95076_12065_1_617 ec95076_12065_1_475 ec95076_12065_1_196 (nat_lit 32) (ec95076_12065_1_606 ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 ec95076_12065_1_745)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec95076_12065_1_829

private theorem ec95076_12065_1_837 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 31)) ec95076_12065_1_628) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_628 Bool.false (nat_lit 31) (ec95076_12065_1_835 q p)

private theorem ec95076_12065_1_838 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_452 ec95076_12065_1_505) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_828 q p (ec95076_12065_1_812 q p)

private theorem ec95076_12065_1_839 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_32 ec95076_12065_1_358 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_422 ec95076_12065_1_497) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_358 ec95076_12065_1_32 ec95076_12065_1_422 ec95076_12065_1_497 (ec95076_12065_1_825 q p) (ec95076_12065_1_785 q p ec95076_12065_1_331 ec95076_12065_1_32 (ec95076_12065_1_761 q p) (ec95076_12065_1_814 q p))

private theorem ec95076_12065_1_840 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_422 ec95076_12065_1_497) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_839 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec95076_12065_1_841 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_33 ec95076_12065_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_671 ec95076_12065_1_478) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_239 ec95076_12065_1_33 ec95076_12065_1_671 ec95076_12065_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_12065_1_784 q p) ec95076_12065_1_63 ec95076_12065_1_30 ec95076_12065_1_504 ec95076_12065_1_508 (ec95076_12065_1_792 q p ec95076_12065_1_32 ec95076_12065_1_499 (nat_lit 4) (ec95076_12065_1_783 q p ec95076_12065_1_331 ec95076_12065_1_32 (ec95076_12065_1_761 q p) (ec95076_12065_1_814 q p))) (ec95076_12065_1_783 q p ec95076_12065_1_357 ec95076_12065_1_30 (ec95076_12065_1_769 q p) (ec95076_12065_1_810 q p))) (ec95076_12065_1_785 q p ec95076_12065_1_295 ec95076_12065_1_33 (ec95076_12065_1_749 q p) (ec95076_12065_1_817 q p))

private theorem ec95076_12065_1_842 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_671 ec95076_12065_1_478) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_841 q p ec95076_12065_1_255

private theorem ec95076_12065_1_843 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_641 ec95076_12065_1_626) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_641 ec95076_12065_1_626 Bool.false Bool.false (ec95076_12065_1_837 q p)

private theorem ec95076_12065_1_844 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_12065_1_633) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_633 Bool.false (nat_lit 63) (ec95076_12065_1_838 q p)

private theorem ec95076_12065_1_845 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_475 ec95076_12065_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_477 ec95076_12065_1_450) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_33 ec95076_12065_1_475 ec95076_12065_1_477 ec95076_12065_1_450 (ec95076_12065_1_783 q p ec95076_12065_1_295 ec95076_12065_1_33 (ec95076_12065_1_749 q p) (ec95076_12065_1_817 q p)) (ec95076_12065_1_785 q p ec95076_12065_1_75 ec95076_12065_1_475 (ec95076_12065_1_592 q p) (ec95076_12065_1_820 q p))

private theorem ec95076_12065_1_846 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec95076_12065_1_599) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_599 Bool.false (nat_lit 255) (ec95076_12065_1_840 q p)

private theorem ec95076_12065_1_847 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_477 ec95076_12065_1_450) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_845 q p ec95076_12065_1_596

private theorem ec95076_12065_1_848 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add ec95076_12065_1_200 ec95076_12065_1_260) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_620 q p ec95076_12065_1_126 ec95076_12065_1_484 ec95076_12065_1_200 ec95076_12065_1_260 (ec95076_12065_1_621 q p ec95076_12065_1_61 ec95076_12065_1_163 (nat_lit 425) (ec95076_12065_1_611 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec95076_12065_1_767 q p))) (ec95076_12065_1_625 q p ec95076_12065_1_475 ec95076_12065_1_233 (nat_lit 32) (ec95076_12065_1_615 q p ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 (ec95076_12065_1_746 q p))) ec95076_12065_1_836

private theorem ec95076_12065_1_849 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_12065_1_702) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_702 Bool.false (nat_lit 63) (ec95076_12065_1_842 q p)

private theorem ec95076_12065_1_850 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) ec95076_12065_1_416 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add ec95076_12065_1_381 ec95076_12065_1_416) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_613 q p) ec95076_12065_1_381 ec95076_12065_1_416 Bool.false Bool.false (ec95076_12065_1_848 q p)

private theorem ec95076_12065_1_851 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_12065_1_598) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_598 Bool.false (nat_lit 63) (ec95076_12065_1_847 q p)

private theorem ec95076_12065_1_852 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_684 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_624 ec95076_12065_1_684) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_624 ec95076_12065_1_684 Bool.false Bool.false (ec95076_12065_1_846 q p)

private theorem ec95076_12065_1_853 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_703 ec95076_12065_1_740) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_703 ec95076_12065_1_740 Bool.false Bool.false (ec95076_12065_1_849 q p)

private theorem ec95076_12065_1_854 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_462 q p) ec95076_12065_1_363) (Nat.add ec95076_12065_1_469 ec95076_12065_1_441) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_790 q p (ec95076_12065_1_462 q p) ec95076_12065_1_363 ec95076_12065_1_469 ec95076_12065_1_441 (ec95076_12065_1_785 q p ec95076_12065_1_208 (ec95076_12065_1_462 q p) (ec95076_12065_1_741 q p) (ec95076_12065_1_818 q p)) (ec95076_12065_1_826 q p)

private theorem ec95076_12065_1_855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add ec95076_12065_1_381 ec95076_12065_1_416) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_850 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_613 q p) ec95076_12065_1_389 Bool.false (nat_lit 31) (ec95076_12065_1_620 q p ec95076_12065_1_475 (ec95076_12065_1_44 q p) ec95076_12065_1_196 ec95076_12065_1_291 (ec95076_12065_1_611 q p ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 (ec95076_12065_1_746 q p)) (ec95076_12065_1_615 q p ec95076_12065_1_51 (ec95076_12065_1_44 q p) ec95076_12065_1_531 (ec95076_12065_1_616 q p)) (ec95076_12065_1_812 q p)))

private theorem ec95076_12065_1_856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_361 q p) ec95076_12065_1_363) (Nat.add ec95076_12065_1_439 ec95076_12065_1_441) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_790 q p (ec95076_12065_1_361 q p) ec95076_12065_1_363 ec95076_12065_1_439 ec95076_12065_1_441 (ec95076_12065_1_785 q p ec95076_12065_1_49 (ec95076_12065_1_361 q p) ec95076_12065_1_466 (ec95076_12065_1_821 q p)) (ec95076_12065_1_826 q p)

private theorem ec95076_12065_1_857 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_126 (ec95076_12065_1_82 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_132 (ec95076_12065_1_591 q p) (Nat.add ec95076_12065_1_381 ec95076_12065_1_416) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_203 (Nat.mul (nat_lit 32) ec95076_12065_1_280) (ec95076_12065_1_625 q p ec95076_12065_1_61 ec95076_12065_1_171 (nat_lit 425) (ec95076_12065_1_615 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec95076_12065_1_767 q p))) (ec95076_12065_1_621 q p (ec95076_12065_1_44 q p) ec95076_12065_1_280 (nat_lit 32) (ec95076_12065_1_611 q p ec95076_12065_1_51 (ec95076_12065_1_44 q p) ec95076_12065_1_531 (ec95076_12065_1_616 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_855 q p)

private theorem ec95076_12065_1_858 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_358 ec95076_12065_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_410 ec95076_12065_1_420) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_61 ec95076_12065_1_358 ec95076_12065_1_410 ec95076_12065_1_420 (ec95076_12065_1_783 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10384)) (ec95076_12065_1_824 q p)) (ec95076_12065_1_823 q p)

private theorem ec95076_12065_1_859 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_410 ec95076_12065_1_420) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_858 q p ec95076_12065_1_447

private theorem ec95076_12065_1_860 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 785)) ec95076_12065_1_550) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_550 Bool.false (nat_lit 785) (ec95076_12065_1_859 q p)

private theorem ec95076_12065_1_861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.add ec95076_12065_1_217 ec95076_12065_1_328) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_561 q p) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_217 ec95076_12065_1_328 (ec95076_12065_1_583 q p ec95076_12065_1_61 ec95076_12065_1_145 (nat_lit 425) (ec95076_12065_1_565 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248)) (ec95076_12065_1_758 q p))) (ec95076_12065_1_581 q p (ec95076_12065_1_44 q p) ec95076_12065_1_299 (nat_lit 32) (ec95076_12065_1_554 q p ec95076_12065_1_59 (ec95076_12065_1_44 q p) (ec95076_12065_1_470 q p) (ec95076_12065_1_558 q p))) (ec95076_12065_1_857 q p)

private theorem ec95076_12065_1_862 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.add ec95076_12065_1_218 ec95076_12065_1_305) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_556 q p) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_218 ec95076_12065_1_305 (ec95076_12065_1_574 q p ec95076_12065_1_61 ec95076_12065_1_154 (nat_lit 425) (ec95076_12065_1_568 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784)) (ec95076_12065_1_759 q p))) (ec95076_12065_1_577 q p (ec95076_12065_1_44 q p) ec95076_12065_1_263 (nat_lit 32) (ec95076_12065_1_566 q p ec95076_12065_1_39 (ec95076_12065_1_44 q p) (ec95076_12065_1_471 q p) (ec95076_12065_1_564 q p))) (ec95076_12065_1_857 q p)

private theorem ec95076_12065_1_863 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.add ec95076_12065_1_241 ec95076_12065_1_324) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_571 q p) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_241 ec95076_12065_1_324 (ec95076_12065_1_573 q p ec95076_12065_1_61 ec95076_12065_1_140 (nat_lit 425) (ec95076_12065_1_557 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440)) (ec95076_12065_1_757 q p))) (ec95076_12065_1_578 q p (ec95076_12065_1_44 q p) ec95076_12065_1_282 (nat_lit 32) (ec95076_12065_1_560 q p ec95076_12065_1_37 (ec95076_12065_1_44 q p) (ec95076_12065_1_474 q p) (ec95076_12065_1_559 q p))) (ec95076_12065_1_857 q p)

private theorem ec95076_12065_1_864 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.mul (Nat.succ (nat_lit 1)) ec95076_12065_1_405) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_580 q p ec95076_12065_1_405 Bool.false (nat_lit 1) (ec95076_12065_1_862 q p)

private theorem ec95076_12065_1_865 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.mul (Nat.succ (nat_lit 3)) ec95076_12065_1_401) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_582 q p ec95076_12065_1_401 Bool.false (nat_lit 3) (ec95076_12065_1_863 q p)

private theorem ec95076_12065_1_866 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.mul (Nat.succ (nat_lit 39)) ec95076_12065_1_411) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_579 q p ec95076_12065_1_411 Bool.false (nat_lit 39) (ec95076_12065_1_861 q p)

private theorem ec95076_12065_1_867 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) ec95076_12065_1_437 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.add ec95076_12065_1_429 ec95076_12065_1_437) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_561 q p) ec95076_12065_1_429 ec95076_12065_1_437 Bool.false Bool.false (ec95076_12065_1_866 q p)

private theorem ec95076_12065_1_868 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) ec95076_12065_1_431 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.add ec95076_12065_1_432 ec95076_12065_1_431) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_571 q p) ec95076_12065_1_432 ec95076_12065_1_431 Bool.false Bool.false (ec95076_12065_1_865 q p)

private theorem ec95076_12065_1_869 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) ec95076_12065_1_435 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.add ec95076_12065_1_434 ec95076_12065_1_435) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_556 q p) ec95076_12065_1_434 ec95076_12065_1_435 Bool.false Bool.false (ec95076_12065_1_864 q p)

private theorem ec95076_12065_1_870 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_624 ec95076_12065_1_684) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_852 q p (ec95076_12065_1_791 q p ec95076_12065_1_682 Bool.false (nat_lit 63) (ec95076_12065_1_789 q p ec95076_12065_1_66 ec95076_12065_1_30 ec95076_12065_1_526 ec95076_12065_1_506 (ec95076_12065_1_792 q p ec95076_12065_1_34 ec95076_12065_1_513 (nat_lit 4) (ec95076_12065_1_783 q p ec95076_12065_1_372 ec95076_12065_1_34 (ec95076_12065_1_772 q p) (ec95076_12065_1_781 q p))) (ec95076_12065_1_785 q p ec95076_12065_1_357 ec95076_12065_1_30 (ec95076_12065_1_769 q p) (ec95076_12065_1_810 q p)) ec95076_12065_1_120))

private theorem ec95076_12065_1_871 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.add ec95076_12065_1_432 ec95076_12065_1_431) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_868 q p (ec95076_12065_1_582 q p ec95076_12065_1_395 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_571 q p) (ec95076_12065_1_89 q p) (ec95076_12065_1_362 q p) ec95076_12065_1_304 ec95076_12065_1_216 (ec95076_12065_1_573 q p (ec95076_12065_1_44 q p) ec95076_12065_1_257 (nat_lit 4) (ec95076_12065_1_557 q p ec95076_12065_1_37 (ec95076_12065_1_44 q p) (ec95076_12065_1_474 q p) (ec95076_12065_1_559 q p))) (ec95076_12065_1_560 q p ec95076_12065_1_21 (ec95076_12065_1_362 q p) ec95076_12065_1_243 (ec95076_12065_1_736 q p)) (ec95076_12065_1_303 q p)))

private theorem ec95076_12065_1_872 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.add ec95076_12065_1_429 ec95076_12065_1_437) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_867 q p (ec95076_12065_1_579 q p ec95076_12065_1_396 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec95076_12065_1_44 q p)) (ec95076_12065_1_360 q p) ec95076_12065_1_318 ec95076_12065_1_210 (ec95076_12065_1_583 q p (ec95076_12065_1_44 q p) ec95076_12065_1_266 (nat_lit 40) (ec95076_12065_1_565 q p ec95076_12065_1_59 (ec95076_12065_1_44 q p) (ec95076_12065_1_470 q p) (ec95076_12065_1_558 q p))) (ec95076_12065_1_554 q p ec95076_12065_1_2 (ec95076_12065_1_360 q p) ec95076_12065_1_189 (ec95076_12065_1_733 q p)) (ec95076_12065_1_54 q p ec95076_12065_1_48 (@Eq.refl Bool Bool.true)).2.2.1))

private theorem ec95076_12065_1_873 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.add ec95076_12065_1_434 ec95076_12065_1_435) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_869 q p (ec95076_12065_1_580 q p ec95076_12065_1_400 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_556 q p) (ec95076_12065_1_72 q p) (ec95076_12065_1_361 q p) ec95076_12065_1_309 ec95076_12065_1_201 (ec95076_12065_1_574 q p (ec95076_12065_1_44 q p) ec95076_12065_1_289 (nat_lit 2) (ec95076_12065_1_568 q p ec95076_12065_1_39 (ec95076_12065_1_44 q p) (ec95076_12065_1_471 q p) (ec95076_12065_1_564 q p))) (ec95076_12065_1_566 q p ec95076_12065_1_28 (ec95076_12065_1_361 q p) ec95076_12065_1_242 (ec95076_12065_1_735 q p)) (ec95076_12065_1_302 q p)))

private theorem ec95076_12065_1_874 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_102 (ec95076_12065_1_374 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (Nat.add ec95076_12065_1_429 ec95076_12065_1_437) ec95076_12065_1_102 (ec95076_12065_1_374 q p) (Nat.mul (nat_lit 2125) ec95076_12065_1_168) (Nat.mul (nat_lit 4) ec95076_12065_1_191) (ec95076_12065_1_581 q p ec95076_12065_1_61 ec95076_12065_1_168 (nat_lit 2125) (ec95076_12065_1_554 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248)) (ec95076_12065_1_758 q p))) (ec95076_12065_1_583 q p (ec95076_12065_1_360 q p) ec95076_12065_1_191 (nat_lit 4) (ec95076_12065_1_565 q p ec95076_12065_1_2 (ec95076_12065_1_360 q p) ec95076_12065_1_189 (ec95076_12065_1_733 q p))) (nat_lit 7) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_872 q p)

private theorem ec95076_12065_1_875 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_126 (ec95076_12065_1_373 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (Nat.add ec95076_12065_1_432 ec95076_12065_1_431) ec95076_12065_1_126 (ec95076_12065_1_373 q p) (Nat.mul (nat_lit 425) ec95076_12065_1_179) (Nat.mul (nat_lit 8) ec95076_12065_1_244) (ec95076_12065_1_578 q p ec95076_12065_1_61 ec95076_12065_1_179 (nat_lit 425) (ec95076_12065_1_560 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440)) (ec95076_12065_1_757 q p))) (ec95076_12065_1_573 q p (ec95076_12065_1_362 q p) ec95076_12065_1_244 (nat_lit 8) (ec95076_12065_1_557 q p ec95076_12065_1_21 (ec95076_12065_1_362 q p) ec95076_12065_1_243 (ec95076_12065_1_736 q p))) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_871 q p)

private theorem ec95076_12065_1_876 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_126 (ec95076_12065_1_377 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (Nat.add ec95076_12065_1_434 ec95076_12065_1_435) ec95076_12065_1_126 (ec95076_12065_1_377 q p) (Nat.mul (nat_lit 425) ec95076_12065_1_177) (Nat.mul (nat_lit 16) ec95076_12065_1_192) (ec95076_12065_1_577 q p ec95076_12065_1_61 ec95076_12065_1_177 (nat_lit 425) (ec95076_12065_1_566 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784)) (ec95076_12065_1_759 q p))) (ec95076_12065_1_574 q p (ec95076_12065_1_361 q p) ec95076_12065_1_192 (nat_lit 16) (ec95076_12065_1_568 q p ec95076_12065_1_28 (ec95076_12065_1_361 q p) ec95076_12065_1_242 (ec95076_12065_1_735 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_873 q p)

private theorem ec95076_12065_1_877 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) (Nat.add ec95076_12065_1_258 ec95076_12065_1_316) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_629 q p) ec95076_12065_1_102 (ec95076_12065_1_374 q p) ec95076_12065_1_258 ec95076_12065_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_629 q p) ec95076_12065_1_61 ec95076_12065_1_235 (nat_lit 2125) (ec95076_12065_1_631 q p ec95076_12065_1_4 ec95076_12065_1_61 (ec95076_12065_1_433 q p) (ec95076_12065_1_747 q p))) (ec95076_12065_1_638 q p (ec95076_12065_1_360 q p) ec95076_12065_1_286 (nat_lit 4) (ec95076_12065_1_634 q p ec95076_12065_1_35 (ec95076_12065_1_360 q p) (ec95076_12065_1_491 q p) (ec95076_12065_1_632 q p))) (ec95076_12065_1_874 q p)

private theorem ec95076_12065_1_878 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.add ec95076_12065_1_214 ec95076_12065_1_274) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_601 q p) ec95076_12065_1_126 (ec95076_12065_1_377 q p) ec95076_12065_1_214 ec95076_12065_1_274 (ec95076_12065_1_614 q p ec95076_12065_1_61 ec95076_12065_1_160 (nat_lit 425) (ec95076_12065_1_607 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115605568)) (ec95076_12065_1_765 q p))) (ec95076_12065_1_619 q p (ec95076_12065_1_361 q p) ec95076_12065_1_249 (nat_lit 16) (ec95076_12065_1_600 q p ec95076_12065_1_11 (ec95076_12065_1_361 q p) ec95076_12065_1_234 (ec95076_12065_1_744 q p))) (ec95076_12065_1_876 q p)

private theorem ec95076_12065_1_879 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) ec95076_12065_1_393 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) (Nat.add ec95076_12065_1_423 ec95076_12065_1_393) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_629 q p) ec95076_12065_1_423 ec95076_12065_1_393 Bool.false Bool.false (ec95076_12065_1_877 q p)

private theorem ec95076_12065_1_880 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.mul (Nat.succ (nat_lit 65535)) ec95076_12065_1_384) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_610 q p ec95076_12065_1_384 Bool.false (nat_lit 65535) (ec95076_12065_1_878 q p)

private theorem ec95076_12065_1_881 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) ec95076_12065_1_493 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.add ec95076_12065_1_415 ec95076_12065_1_493) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_601 q p) ec95076_12065_1_415 ec95076_12065_1_493 Bool.false Bool.true (ec95076_12065_1_880 q p)

private theorem ec95076_12065_1_882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_695 q p) (Nat.add ec95076_12065_1_198 ec95076_12065_1_329) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_695 q p) ec95076_12065_1_126 (ec95076_12065_1_373 q p) ec95076_12065_1_198 ec95076_12065_1_329 (ec95076_12065_1_700 q p ec95076_12065_1_61 ec95076_12065_1_162 (nat_lit 425) (ec95076_12065_1_697 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec95076_12065_1_798 q p))) (ec95076_12065_1_698 q p (ec95076_12065_1_362 q p) ec95076_12065_1_269 (nat_lit 8) (ec95076_12065_1_694 q p ec95076_12065_1_50 (ec95076_12065_1_362 q p) (ec95076_12065_1_640 q p) (ec95076_12065_1_693 q p))) (ec95076_12065_1_875 q p)

private theorem ec95076_12065_1_883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_695 q p) ec95076_12065_1_413 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_695 q p) (Nat.add ec95076_12065_1_407 ec95076_12065_1_413) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_695 q p) ec95076_12065_1_407 ec95076_12065_1_413 Bool.false Bool.true (ec95076_12065_1_882 q p)

private theorem ec95076_12065_1_884 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) (Nat.add ec95076_12065_1_423 ec95076_12065_1_393) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_879 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_629 q p) ec95076_12065_1_364 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_629 q p) (ec95076_12065_1_378 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_12065_1_360 q p)) ec95076_12065_1_150 ec95076_12065_1_270 (ec95076_12065_1_631 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532)) (ec95076_12065_1_768 q p)) (ec95076_12065_1_631 q p ec95076_12065_1_35 (ec95076_12065_1_360 q p) (ec95076_12065_1_491 q p) (ec95076_12065_1_632 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_12065_1_353 q p)).1))

private theorem ec95076_12065_1_885 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_590 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_462 q p) ec95076_12065_1_363) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_457 ec95076_12065_1_595) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p (ec95076_12065_1_590 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_462 q p) ec95076_12065_1_363) ec95076_12065_1_457 ec95076_12065_1_595 (ec95076_12065_1_783 q p ec95076_12065_1_135 (ec95076_12065_1_590 q p) (ec95076_12065_1_691 q p) (ec95076_12065_1_819 q p)) (ec95076_12065_1_854 q p)

private theorem ec95076_12065_1_886 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.add ec95076_12065_1_415 ec95076_12065_1_493) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_881 q p (ec95076_12065_1_610 q p ec95076_12065_1_476 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec95076_12065_1_361 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_352 q p) ec95076_12065_1_106) ec95076_12065_1_284 ec95076_12065_1_382 (ec95076_12065_1_614 q p (ec95076_12065_1_361 q p) ec95076_12065_1_238 (nat_lit 65536) (ec95076_12065_1_607 q p ec95076_12065_1_11 (ec95076_12065_1_361 q p) ec95076_12065_1_234 (ec95076_12065_1_744 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_601 q p) (ec95076_12065_1_352 q p) ec95076_12065_1_106 ec95076_12065_1_265 ec95076_12065_1_247 (ec95076_12065_1_600 q p ec95076_12065_1_56 (ec95076_12065_1_352 q p) (ec95076_12065_1_472 q p) (ec95076_12065_1_605 q p)) (ec95076_12065_1_668 q p (nat_lit 1048576) (ec95076_12065_1_779 q p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec95076_12065_1_352 q p)).2.1 (ec95076_12065_1_250 q p))))

private theorem ec95076_12065_1_887 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_394 q p) ec95076_12065_1_153 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (Nat.add ec95076_12065_1_423 ec95076_12065_1_393) (ec95076_12065_1_394 q p) ec95076_12065_1_153 (Nat.mul (nat_lit 4) ec95076_12065_1_175) ec95076_12065_1_272 (ec95076_12065_1_638 q p (ec95076_12065_1_378 q p) ec95076_12065_1_175 (nat_lit 4) (ec95076_12065_1_634 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532)) (ec95076_12065_1_768 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_12065_1_629 q p) ec95076_12065_1_102 ec95076_12065_1_272 (ec95076_12065_1_638 q p ec95076_12065_1_61 ec95076_12065_1_232 (nat_lit 2125) (ec95076_12065_1_634 q p ec95076_12065_1_4 ec95076_12065_1_61 (ec95076_12065_1_433 q p) (ec95076_12065_1_747 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_884 q p)

private theorem ec95076_12065_1_888 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_462 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_361 q p) ec95076_12065_1_363) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_467 ec95076_12065_1_586) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p (ec95076_12065_1_462 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_361 q p) ec95076_12065_1_363) ec95076_12065_1_467 ec95076_12065_1_586 (ec95076_12065_1_783 q p ec95076_12065_1_208 (ec95076_12065_1_462 q p) (ec95076_12065_1_741 q p) (ec95076_12065_1_818 q p)) (ec95076_12065_1_856 q p)

private theorem ec95076_12065_1_889 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec95076_12065_1_100 (ec95076_12065_1_352 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (Nat.add ec95076_12065_1_415 ec95076_12065_1_493) ec95076_12065_1_100 (ec95076_12065_1_352 q p) (Nat.mul (nat_lit 692224) ec95076_12065_1_152) (ec95076_12065_1_123 ec95076_12065_1_56) (ec95076_12065_1_668 q p (nat_lit 692224) (ec95076_12065_1_779 q p)) (ec95076_12065_1_607 q p ec95076_12065_1_56 (ec95076_12065_1_352 q p) (ec95076_12065_1_472 q p) (ec95076_12065_1_605 q p)) (nat_lit 15) (@Eq.refl Bool Bool.true) (ec95076_12065_1_886 q p)

private theorem ec95076_12065_1_890 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add ec95076_12065_1_176 ec95076_12065_1_172) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_501 q p ec95076_12065_1_100 (ec95076_12065_1_352 q p) ec95076_12065_1_176 ec95076_12065_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_495 q p) ec95076_12065_1_61 ec95076_12065_1_78 (nat_lit 692224) (ec95076_12065_1_494 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2768900)) (ec95076_12065_1_699 q p))) (ec95076_12065_1_498 q p ec95076_12065_1_12 (ec95076_12065_1_352 q p) ec95076_12065_1_215 (ec95076_12065_1_500 q p)) (ec95076_12065_1_889 q p)

private theorem ec95076_12065_1_891 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) ec95076_12065_1_253 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add ec95076_12065_1_348 ec95076_12065_1_253) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_495 q p) ec95076_12065_1_348 ec95076_12065_1_253 Bool.true Bool.true (ec95076_12065_1_890 q p)

private theorem ec95076_12065_1_892 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_643 ec95076_12065_1_642) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_832 q p (ec95076_12065_1_844 q p)

private theorem ec95076_12065_1_893 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add ec95076_12065_1_348 ec95076_12065_1_253) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_891 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_495 q p) ec95076_12065_1_133 Bool.true (nat_lit 692222) (ec95076_12065_1_501 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_495 q p)) (ec95076_12065_1_739 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec95076_12065_1_894 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_262 ec95076_12065_1_319) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_680 q p (ec95076_12065_1_394 q p) ec95076_12065_1_153 ec95076_12065_1_262 ec95076_12065_1_319 (ec95076_12065_1_677 q p (ec95076_12065_1_378 q p) ec95076_12065_1_204 (nat_lit 4) (ec95076_12065_1_674 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556)) (ec95076_12065_1_799 q p))) (ec95076_12065_1_677 q p ec95076_12065_1_61 ec95076_12065_1_264 (nat_lit 2125) (ec95076_12065_1_674 q p ec95076_12065_1_27 ec95076_12065_1_61 (ec95076_12065_1_425 q p) (ec95076_12065_1_794 q p))) (ec95076_12065_1_887 q p)

private theorem ec95076_12065_1_895 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_61 (ec95076_12065_1_352 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) (Nat.add ec95076_12065_1_348 ec95076_12065_1_253) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_93 (ec95076_12065_1_67 ec95076_12065_1_12) (ec95076_12065_1_739 q p) (ec95076_12065_1_494 q p ec95076_12065_1_12 (ec95076_12065_1_352 q p) ec95076_12065_1_215 (ec95076_12065_1_500 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec95076_12065_1_893 q p)

private theorem ec95076_12065_1_896 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) ec95076_12065_1_455 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_419 ec95076_12065_1_455) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_678 q p ec95076_12065_1_419 ec95076_12065_1_455 Bool.false Bool.false (ec95076_12065_1_894 q p)

private theorem ec95076_12065_1_897 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_734 ec95076_12065_1_742) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_734 ec95076_12065_1_742 Bool.false Bool.true (ec95076_12065_1_892 q p)

private theorem ec95076_12065_1_898 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_652 q p) (Nat.add ec95076_12065_1_155 ec95076_12065_1_277) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_652 q p) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_155 ec95076_12065_1_277 (ec95076_12065_1_648 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_774 q p)) (ec95076_12065_1_751 q p) (ec95076_12065_1_895 q p)

private theorem ec95076_12065_1_899 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_641 ec95076_12065_1_626) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_843 q p (ec95076_12065_1_851 q p)

private theorem ec95076_12065_1_900 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_419 ec95076_12065_1_455) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_896 q p (ec95076_12065_1_679 q p ec95076_12065_1_445 Bool.false (nat_lit 255) (ec95076_12065_1_680 q p ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_330 ec95076_12065_1_297 (ec95076_12065_1_674 q p ec95076_12065_1_84 ec95076_12065_1_358 (ec95076_12065_1_538 q p) (ec95076_12065_1_672 q p)) (ec95076_12065_1_800 q p) ec95076_12065_1_584))

private theorem ec95076_12065_1_901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) ec95076_12065_1_479 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_587 ec95076_12065_1_479) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_678 q p ec95076_12065_1_587 ec95076_12065_1_479 Bool.false Bool.true (ec95076_12065_1_900 q p)

private theorem ec95076_12065_1_902 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_652 q p) (Nat.add ec95076_12065_1_456 ec95076_12065_1_366) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_652 q p) ec95076_12065_1_456 ec95076_12065_1_366 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_652 q p) (ec95076_12065_1_453 q p) (ec95076_12065_1_398 q p) ec95076_12065_1_222 ec95076_12065_1_371 (ec95076_12065_1_648 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) ec95076_12065_1_213 (ec95076_12065_1_752 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_652 q p) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_167 ec95076_12065_1_277 (ec95076_12065_1_647 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_774 q p)) (ec95076_12065_1_751 q p)) (ec95076_12065_1_404 q p)) (ec95076_12065_1_898 q p)

private theorem ec95076_12065_1_903 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_448 ec95076_12065_1_576) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_827 q p (ec95076_12065_1_860 q p)

private theorem ec95076_12065_1_904 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_587 ec95076_12065_1_479) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_901 q p (ec95076_12065_1_678 q p ec95076_12065_1_354 ec95076_12065_1_342 Bool.false Bool.true (ec95076_12065_1_679 q p ec95076_12065_1_339 Bool.false (nat_lit 3) (ec95076_12065_1_680 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_129 (nat_lit 0) ec95076_12065_1_311 (ec95076_12065_1_681 q p) (ec95076_12065_1_675 q p ec95076_12065_1_41 ec95076_12065_1_129 (ec95076_12065_1_489 q p) (ec95076_12065_1_760 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_12065_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec95076_12065_1_679 q p ec95076_12065_1_327 Bool.true (nat_lit 1868) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_673 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_297 (ec95076_12065_1_681 q p) (ec95076_12065_1_800 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

private theorem ec95076_12065_1_905 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_12065_1_352 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_149 (ec95076_12065_1_623 q p) (Nat.add ec95076_12065_1_456 ec95076_12065_1_366) (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_12065_1_352 q p)) ec95076_12065_1_220 (Nat.mul (nat_lit 2) ec95076_12065_1_278) (ec95076_12065_1_647 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) ec95076_12065_1_213 (ec95076_12065_1_752 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_652 q p) (ec95076_12065_1_352 q p) ec95076_12065_1_278 (nat_lit 2) (ec95076_12065_1_648 q p ec95076_12065_1_58 (ec95076_12065_1_352 q p) (ec95076_12065_1_518 q p) (ec95076_12065_1_646 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_902 q p)

private theorem ec95076_12065_1_906 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_12065_1_519 q p) ec95076_12065_1_129 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (Nat.add ec95076_12065_1_587 ec95076_12065_1_479) (ec95076_12065_1_519 q p) ec95076_12065_1_129 (Nat.add ec95076_12065_1_236 ec95076_12065_1_345) (ec95076_12065_1_188 ec95076_12065_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_673 q p) (ec95076_12065_1_378 q p) ec95076_12065_1_369 ec95076_12065_1_236 ec95076_12065_1_345 (ec95076_12065_1_675 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556)) (ec95076_12065_1_799 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_673 q p) ec95076_12065_1_358 ec95076_12065_1_338 (nat_lit 64) (ec95076_12065_1_675 q p ec95076_12065_1_84 ec95076_12065_1_358 (ec95076_12065_1_538 q p) (ec95076_12065_1_672 q p)))) (ec95076_12065_1_674 q p ec95076_12065_1_41 ec95076_12065_1_129 (ec95076_12065_1_489 q p) (ec95076_12065_1_760 q p)) (nat_lit 3) (@Eq.refl Bool Bool.true) (ec95076_12065_1_904 q p)

private theorem ec95076_12065_1_907 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec95076_12065_1_61 (ec95076_12065_1_380 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec95076_12065_1_61 (ec95076_12065_1_380 q p)) ec95076_12065_1_129 (ec95076_12065_1_519 q p) (ec95076_12065_1_53 (nat_lit 64) ec95076_12065_1_61 (ec95076_12065_1_365 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec95076_12065_1_906 q p)

private theorem ec95076_12065_1_908 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_12065_1_380 q p) ec95076_12065_1_61 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec95076_12065_1_61 (ec95076_12065_1_380 q p) (ec95076_12065_1_907 q p)

private theorem ec95076_12065_1_909 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add ec95076_12065_1_320 ec95076_12065_1_141) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_664 q p (ec95076_12065_1_380 q p) ec95076_12065_1_61 ec95076_12065_1_320 ec95076_12065_1_141 (ec95076_12065_1_666 q p (ec95076_12065_1_365 q p) ec95076_12065_1_287 (nat_lit 18446744073709551616) (ec95076_12065_1_662 q p ec95076_12065_1_43 (ec95076_12065_1_365 q p) (ec95076_12065_1_514 q p) (ec95076_12065_1_659 q p))) (ec95076_12065_1_797 q p) (ec95076_12065_1_908 q p)

private theorem ec95076_12065_1_910 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec95076_12065_1_379) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_665 q p ec95076_12065_1_379 Bool.true (nat_lit 18446744073709551615) (ec95076_12065_1_909 q p)

private theorem ec95076_12065_1_911 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) ec95076_12065_1_496 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add ec95076_12065_1_414 ec95076_12065_1_496) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_667 q p ec95076_12065_1_414 ec95076_12065_1_496 Bool.true Bool.true (ec95076_12065_1_910 q p)

private theorem ec95076_12065_1_912 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec95076_12065_1_453 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec95076_12065_1_352 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_64 (ec95076_12065_1_453 q p) (ec95076_12065_1_352 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (Nat.add ec95076_12065_1_211 ec95076_12065_1_527) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_453 q p) (nat_lit 0) (ec95076_12065_1_105 ec95076_12065_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_12065_1_650 q p)) (ec95076_12065_1_645 q p ec95076_12065_1_20 (ec95076_12065_1_453 q p) ec95076_12065_1_229 (ec95076_12065_1_750 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_12065_1_656 q p ec95076_12065_1_211 ec95076_12065_1_527 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_650 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_137 (ec95076_12065_1_655 q p) (ec95076_12065_1_653 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_12065_1_775 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec95076_12065_1_656 q p ec95076_12065_1_315 ec95076_12065_1_460 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_650 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_352 q p) (nat_lit 0) ec95076_12065_1_279 (ec95076_12065_1_655 q p) (ec95076_12065_1_653 q p ec95076_12065_1_52 (ec95076_12065_1_352 q p) (ec95076_12065_1_516 q p) (ec95076_12065_1_644 q p)) (ec95076_12065_1_250 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_650 q p) (ec95076_12065_1_398 q p) (ec95076_12065_1_453 q p) ec95076_12065_1_368 ec95076_12065_1_231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_12065_1_650 q p) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_148 ec95076_12065_1_290 (ec95076_12065_1_645 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_12065_1_775 q p)) (ec95076_12065_1_645 q p ec95076_12065_1_52 (ec95076_12065_1_352 q p) (ec95076_12065_1_516 q p) (ec95076_12065_1_644 q p))) (ec95076_12065_1_653 q p ec95076_12065_1_20 (ec95076_12065_1_453 q p) ec95076_12065_1_229 (ec95076_12065_1_750 q p)) (ec95076_12065_1_404 q p))))) (ec95076_12065_1_905 q p)

private theorem ec95076_12065_1_913 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_703 ec95076_12065_1_740) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_853 q p (ec95076_12065_1_870 q p)

private theorem ec95076_12065_1_914 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add ec95076_12065_1_349 ec95076_12065_1_209) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_730 q p (ec95076_12065_1_380 q p) ec95076_12065_1_61 ec95076_12065_1_349 ec95076_12065_1_209 (ec95076_12065_1_729 q p (ec95076_12065_1_365 q p) ec95076_12065_1_336 (nat_lit 18446744073709551616) (ec95076_12065_1_727 q p ec95076_12065_1_83 (ec95076_12065_1_365 q p) (ec95076_12065_1_696 q p) (ec95076_12065_1_728 q p))) (ec95076_12065_1_809 q p) (ec95076_12065_1_908 q p)

private theorem ec95076_12065_1_915 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) ec95076_12065_1_639 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add ec95076_12065_1_440 ec95076_12065_1_639) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_731 q p ec95076_12065_1_440 ec95076_12065_1_639 Bool.true Bool.true (ec95076_12065_1_914 q p)

private theorem ec95076_12065_1_916 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_771 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_763 ec95076_12065_1_771) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_763 ec95076_12065_1_771 Bool.false Bool.true (ec95076_12065_1_913 q p)

private theorem ec95076_12065_1_917 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_669 ec95076_12065_1_722) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_669 ec95076_12065_1_722 Bool.false Bool.false (ec95076_12065_1_791 q p ec95076_12065_1_663 Bool.false (nat_lit 31) (ec95076_12065_1_789 q p (ec95076_12065_1_89 q p) (ec95076_12065_1_362 q p) ec95076_12065_1_511 ec95076_12065_1_487 (ec95076_12065_1_792 q p (ec95076_12065_1_44 q p) ec95076_12065_1_503 (nat_lit 4) (ec95076_12065_1_783 q p ec95076_12065_1_344 (ec95076_12065_1_44 q p) (ec95076_12065_1_764 q p) (ec95076_12065_1_813 q p))) (ec95076_12065_1_785 q p ec95076_12065_1_325 (ec95076_12065_1_362 q p) (ec95076_12065_1_756 q p) (ec95076_12065_1_816 q p)) (ec95076_12065_1_303 q p))) (ec95076_12065_1_899 q p)

private theorem ec95076_12065_1_918 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_467 ec95076_12065_1_586) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_888 q p (ec95076_12065_1_912 q p)

private theorem ec95076_12065_1_919 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 31)) ec95076_12065_1_683) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_683 Bool.false (nat_lit 31) (ec95076_12065_1_918 q p)

private theorem ec95076_12065_1_920 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_670 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_685 ec95076_12065_1_670) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_685 ec95076_12065_1_670 Bool.false Bool.true (ec95076_12065_1_919 q p)

private theorem ec95076_12065_1_921 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_685 ec95076_12065_1_670) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_920 q p (ec95076_12065_1_903 q p)

private theorem ec95076_12065_1_922 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_754 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_743 ec95076_12065_1_754) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_743 ec95076_12065_1_754 Bool.true Bool.false (ec95076_12065_1_921 q p)

private theorem ec95076_12065_1_923 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_743 ec95076_12065_1_754) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_922 q p (ec95076_12065_1_917 q p)

private theorem ec95076_12065_1_924 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_804 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_795 ec95076_12065_1_804) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_795 ec95076_12065_1_804 Bool.true Bool.true (ec95076_12065_1_923 q p)

private theorem ec95076_12065_1_925 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_729 q p

private theorem ec95076_12065_1_926 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_719 q p

private theorem ec95076_12065_1_927 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_710 q p

private theorem ec95076_12065_1_928 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_708 q p

private theorem ec95076_12065_1_931 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_661 q p

private theorem ec95076_12065_1_932 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_712 q p

private theorem ec95076_12065_1_934 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_807 q p

private theorem ec95076_12065_1_935 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_47 ec95076_12065_1_375 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_801 q p

private theorem ec95076_12065_1_937 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_79 ec95076_12065_1_530 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_777 q p

private theorem ec95076_12065_1_938 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_662 q p

private theorem ec95076_12065_1_939 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_43 (ec95076_12065_1_514 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_755 q p

private theorem ec95076_12065_1_941 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_13 (ec95076_12065_1_594 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_803 q p

private theorem ec95076_12065_1_944 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_697 q p

private theorem ec95076_12065_1_948 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_694 q p

private theorem ec95076_12065_1_949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_548 q p

private theorem ec95076_12065_1_950 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_714 q p

private theorem ec95076_12065_1_951 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_713 q p

private theorem ec95076_12065_1_952 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_727 q p

private theorem ec95076_12065_1_953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_42 (ec95076_12065_1_630 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_806 q p

private theorem ec95076_12065_1_954 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_706 q p

private theorem ec95076_12065_1_955 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_718 q p

private theorem ec95076_12065_1_956 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p

private theorem ec95076_12065_1_957 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_94 (ec95076_12065_1_704 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_715 q p

private theorem ec95076_12065_1_958 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_665 q p

private theorem ec95076_12065_1_959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_724 q p

private theorem ec95076_12065_1_960 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_178 (ec95076_12065_1_701 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_705 q p

private theorem ec95076_12065_1_961 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_83 (ec95076_12065_1_696 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_796 q p

private theorem ec95076_12065_1_963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_50 (ec95076_12065_1_640 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_770 q p

private theorem ec95076_12065_1_967 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_732 q p

private theorem ec95076_12065_1_968 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 ec95076_12065_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_802 q p

private theorem ec95076_12065_1_969 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_664 q p

private theorem ec95076_12065_1_970 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_711 q p

private theorem ec95076_12065_1_973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → @LT.lt Real Real.instLT (ec95076_12065_1_930 q p) (ec95076_12065_1_929 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_12065_1_929 q p) (ec95076_12065_1_930 q p) h

private theorem ec95076_12065_1_974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_929 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_930 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_31 q p ec95076_12065_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1 (ec95076_12065_1_973 q p h)

private theorem ec95076_12065_1_975 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_930 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_929 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_12065_1_930 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_973 q p h) ((ec95076_12065_1_300 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_465 (ec95076_12065_1_8 q p) ec95076_12065_1_811 (ec95076_12065_1_24 q p)))

private theorem ec95076_12065_1_976 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (Nat.add ec95076_12065_1_795 ec95076_12065_1_804) (ec95076_12065_1_924 q p (ec95076_12065_1_916 q p (ec95076_12065_1_897 q p (ec95076_12065_1_788 q p ec95076_12065_1_637 ec95076_12065_1_688 Bool.true Bool.false (ec95076_12065_1_956 q p ec95076_12065_1_627 Bool.true (nat_lit 31) (ec95076_12065_1_834 q p (ec95076_12065_1_975 q p h))) (ec95076_12065_1_956 q p ec95076_12065_1_686 Bool.false (nat_lit 31) (ec95076_12065_1_885 q p (ec95076_12065_1_64 (ec95076_12065_1_929 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_974 q p h) (ec95076_12065_1_149 (ec95076_12065_1_704 q p) (Nat.add ec95076_12065_1_461 ec95076_12065_1_386) (ec95076_12065_1_929 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_12065_1_971 q p)) ec95076_12065_1_167 (Nat.mul (nat_lit 2) ec95076_12065_1_222) (ec95076_12065_1_955 q p (nat_lit 1) (ec95076_12065_1_929 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_941 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_942 q p) (ec95076_12065_1_971 q p) ec95076_12065_1_222 (nat_lit 2) (ec95076_12065_1_926 q p ec95076_12065_1_13 (ec95076_12065_1_971 q p) (ec95076_12065_1_594 q p) (ec95076_12065_1_780 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_942 q p) ec95076_12065_1_461 ec95076_12065_1_386 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_942 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_943 q p) ec95076_12065_1_155 ec95076_12065_1_387 (ec95076_12065_1_926 q p (nat_lit 1) (ec95076_12065_1_929 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_941 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_942 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_962 q p) ec95076_12065_1_220 ec95076_12065_1_277 (ec95076_12065_1_968 q p) (ec95076_12065_1_955 q p ec95076_12065_1_58 (ec95076_12065_1_962 q p) (ec95076_12065_1_936 q p) (ec95076_12065_1_957 q p))) (ec95076_12065_1_949 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_942 q p) (ec95076_12065_1_962 q p) (ec95076_12065_1_971 q p) ec95076_12065_1_278 ec95076_12065_1_220 (ec95076_12065_1_926 q p ec95076_12065_1_58 (ec95076_12065_1_962 q p) (ec95076_12065_1_936 q p) (ec95076_12065_1_957 q p)) (ec95076_12065_1_968 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (Nat.add ec95076_12065_1_414 ec95076_12065_1_496) (ec95076_12065_1_962 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_119 ec95076_12065_1_43) (ec95076_12065_1_108 ec95076_12065_1_16) (ec95076_12065_1_931 q p ec95076_12065_1_43 (ec95076_12065_1_962 q p) (ec95076_12065_1_514 q p) (ec95076_12065_1_659 q p)) (ec95076_12065_1_938 q p ec95076_12065_1_16 (ec95076_12065_1_971 q p) ec95076_12065_1_206 (ec95076_12065_1_939 q p)) (nat_lit 340282366920938463463374607431768211455) (@Eq.refl Bool Bool.true) Bool.true (ec95076_12065_1_911 q p (ec95076_12065_1_667 q p ec95076_12065_1_412 ec95076_12065_1_301 Bool.true Bool.true (ec95076_12065_1_958 q p ec95076_12065_1_383 Bool.true (nat_lit 18446744073709551615) (ec95076_12065_1_969 q p ec95076_12065_1_128 (ec95076_12065_1_966 q p) ec95076_12065_1_224 ec95076_12065_1_273 (ec95076_12065_1_666 q p ec95076_12065_1_61 ec95076_12065_1_144 (nat_lit 166153499473114484112975882535043071) (ec95076_12065_1_938 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12259964326927113589125711584710181102159796136776302592)) (ec95076_12065_1_776 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_945 q p) (ec95076_12065_1_971 q p) ec95076_12065_1_190 (nat_lit 18446744073709551616) (ec95076_12065_1_931 q p ec95076_12065_1_16 (ec95076_12065_1_971 q p) ec95076_12065_1_206 (ec95076_12065_1_939 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (Nat.add ec95076_12065_1_440 ec95076_12065_1_639) ec95076_12065_1_128 (ec95076_12065_1_966 q p) (Nat.mul (nat_lit 166153499473114484112975882535043071) ec95076_12065_1_209) (Nat.mul (nat_lit 18446744073709551616) ec95076_12065_1_310) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_933 q p) ec95076_12065_1_61 ec95076_12065_1_209 (nat_lit 166153499473114484112975882535043071) (ec95076_12065_1_809 q p)) (ec95076_12065_1_925 q p (ec95076_12065_1_971 q p) ec95076_12065_1_310 (nat_lit 18446744073709551616) (ec95076_12065_1_952 q p ec95076_12065_1_42 (ec95076_12065_1_971 q p) (ec95076_12065_1_947 q p) (ec95076_12065_1_961 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_12065_1_915 q p (ec95076_12065_1_731 q p ec95076_12065_1_426 ec95076_12065_1_522 Bool.true Bool.false (ec95076_12065_1_967 q p ec95076_12065_1_397 Bool.true (nat_lit 18446744073709551615) (ec95076_12065_1_730 q p ec95076_12065_1_107 (ec95076_12065_1_929 q p) ec95076_12065_1_281 ec95076_12065_1_267 (ec95076_12065_1_925 q p ec95076_12065_1_61 ec95076_12065_1_221 (nat_lit 9007199254740992) (ec95076_12065_1_952 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 664613997892458157812832414654791680)) (ec95076_12065_1_808 q p))) (ec95076_12065_1_959 q p ec95076_12065_1_15 (ec95076_12065_1_929 q p) ec95076_12065_1_205 (ec95076_12065_1_953 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec95076_12065_1_929 q p) ec95076_12065_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec95076_12065_1_929 q p) ec95076_12065_1_107) (ec95076_12065_1_965 q p) ec95076_12065_1_446 (ec95076_12065_1_53 (nat_lit 53) (ec95076_12065_1_929 q p) ec95076_12065_1_61 (ec95076_12065_1_974 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (Nat.add ec95076_12065_1_520 ec95076_12065_1_507) ec95076_12065_1_446 (ec95076_12065_1_965 q p) (Nat.add ec95076_12065_1_276 ec95076_12065_1_332) (ec95076_12065_1_180 ec95076_12065_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_964 q p) ec95076_12065_1_129 ec95076_12065_1_370 ec95076_12065_1_276 ec95076_12065_1_332 (ec95076_12065_1_954 q p ec95076_12065_1_18 ec95076_12065_1_129 ec95076_12065_1_199 (ec95076_12065_1_935 q p)) (ec95076_12065_1_970 q p ec95076_12065_1_358 ec95076_12065_1_313 (nat_lit 53) (ec95076_12065_1_954 q p ec95076_12065_1_47 ec95076_12065_1_358 ec95076_12065_1_375 (ec95076_12065_1_937 q p)))) (ec95076_12065_1_928 q p ec95076_12065_1_79 (ec95076_12065_1_965 q p) ec95076_12065_1_530 (ec95076_12065_1_960 q p)) (nat_lit 7) (@Eq.refl Bool Bool.true) (ec95076_12065_1_950 q p ec95076_12065_1_520 ec95076_12065_1_507 Bool.false Bool.true (ec95076_12065_1_950 q p ec95076_12065_1_341 ec95076_12065_1_436 Bool.false Bool.false (ec95076_12065_1_932 q p ec95076_12065_1_317 Bool.false (nat_lit 7) (ec95076_12065_1_951 q p ec95076_12065_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_283 (nat_lit 0) (ec95076_12065_1_928 q p ec95076_12065_1_18 ec95076_12065_1_129 ec95076_12065_1_199 (ec95076_12065_1_935 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_12065_1_964 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec95076_12065_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec95076_12065_1_932 q p ec95076_12065_1_399 Bool.false (nat_lit 423) (ec95076_12065_1_951 q p ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_312 ec95076_12065_1_207 (ec95076_12065_1_928 q p ec95076_12065_1_47 ec95076_12065_1_358 ec95076_12065_1_375 (ec95076_12065_1_937 q p)) (ec95076_12065_1_934 q p) ec95076_12065_1_584))) (ec95076_12065_1_950 q p ec95076_12065_1_454 ec95076_12065_1_261 Bool.true Bool.true (ec95076_12065_1_927 q p ec95076_12065_1_126 (ec95076_12065_1_940 q p) ec95076_12065_1_271 ec95076_12065_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_964 q p) ec95076_12065_1_61 ec95076_12065_1_194 (nat_lit 425) (ec95076_12065_1_928 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3460)) (ec95076_12065_1_805 q p))) (ec95076_12065_1_970 q p (ec95076_12065_1_965 q p) ec95076_12065_1_335 (nat_lit 8) (ec95076_12065_1_954 q p ec95076_12065_1_79 (ec95076_12065_1_965 q p) ec95076_12065_1_530 (ec95076_12065_1_960 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (Nat.add ec95076_12065_1_407 ec95076_12065_1_413) ec95076_12065_1_126 (ec95076_12065_1_940 q p) (Nat.mul (nat_lit 425) ec95076_12065_1_157) (Nat.mul (nat_lit 8) ec95076_12065_1_248) (ec95076_12065_1_698 q p ec95076_12065_1_61 ec95076_12065_1_157 (nat_lit 425) (ec95076_12065_1_948 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec95076_12065_1_798 q p))) (ec95076_12065_1_700 q p (ec95076_12065_1_965 q p) ec95076_12065_1_248 (nat_lit 8) (ec95076_12065_1_944 q p ec95076_12065_1_7 (ec95076_12065_1_965 q p) ec95076_12065_1_197 (ec95076_12065_1_963 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_12065_1_883 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_946 q p) ec95076_12065_1_385 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_946 q p) (ec95076_12065_1_972 q p) (ec95076_12065_1_965 q p) ec95076_12065_1_293 ec95076_12065_1_227 (ec95076_12065_1_944 q p ec95076_12065_1_50 (ec95076_12065_1_972 q p) (ec95076_12065_1_640 q p) (ec95076_12065_1_693 q p)) (ec95076_12065_1_948 q p ec95076_12065_1_7 (ec95076_12065_1_965 q p) ec95076_12065_1_197 (ec95076_12065_1_963 q p)) (ec95076_12065_1_975 q p h)))))) (ec95076_12065_1_927 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_964 q p)) (ec95076_12065_1_934 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))) (ec95076_12065_1_967 q p ec95076_12065_1_509 Bool.false (nat_lit 18446744073709551615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_933 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_943 q p) ec95076_12065_1_298 ec95076_12065_1_451 (ec95076_12065_1_952 q p ec95076_12065_1_15 (ec95076_12065_1_929 q p) ec95076_12065_1_205 (ec95076_12065_1_953 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_933 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_962 q p) ec95076_12065_1_307 ec95076_12065_1_333 (ec95076_12065_1_959 q p ec95076_12065_1_42 (ec95076_12065_1_971 q p) (ec95076_12065_1_947 q p) (ec95076_12065_1_961 q p)) (ec95076_12065_1_959 q p ec95076_12065_1_83 (ec95076_12065_1_962 q p) (ec95076_12065_1_696 q p) (ec95076_12065_1_728 q p))) (ec95076_12065_1_949 q p)))))))) (ec95076_12065_1_958 q p ec95076_12065_1_225 Bool.true (nat_lit 3064991081731777716716694054300618330343990096948101119) (ec95076_12065_1_969 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_141 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_945 q p)) (ec95076_12065_1_797 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem buffer_paid (h : P ∈ l.buffer i) : l.aff i P + p.zeta ≤ p.B ^ 4 :=
  le_trans (add_le_add h.2 le_rfl) (by 
                                         exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) (ec95076_12065_1_976 q p)))

theorem zone_paid (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P + p.zeta ≤ p.B ^ 4 :=
  buffer_paid (zone_buffer_q846 hi hik h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Grades
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Graded congruence

`Deep p x f` says all lanes of the formal vector `x` have depth `f` (units c).

Two useful families of such predicates:
* `High p x S`: depth at least B⁴ on S.
* `l.Tight i x S`: depth at least the affine function for tangent `l`
  in degree `i`, plus precision ζ off S. In particular `S = Set.univ`
  gives the graded component and `S = ∅` its negligible subspace.

We never form quotient rings or actual spectra. Instead use congruence
`l.Cong i x y` in the graded component modulo negligible vectors. Track
possible shallowness via `S`: multiplication adds these sets; `High` allows
cutting them down, sometimes to `∅`, by the maximum rule.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

variable {x y z : Vec D n} {f g : Plane → ℝ}

namespace Deep

theorem add (hx : Deep p x f) (hy : Deep p y f) : Deep p (x + y) f :=
  fun a => (hx a).add_same (hy a)

theorem sub (hx : Deep p x f) (hy : Deep p y f) : Deep p (x - y) f :=
  fun a => (hx a).sub_same (hy a)

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ i ∈ s, Deep p (x i) f) : Deep p (∑ i ∈ s, x i) f := by
  intro a
  rw [Finset.sum_apply]
  exact Depth.sum fun i hi => h i hi a

theorem conv {e : Plane → ℝ} (hx : Deep p x f) (hy : Deep p y g)
    (h : ∀ P Q, e (P + Q) ≤ f P + g Q) : Deep p (x * y) e := by
  intro a
  refine (hx a).mul (hy a) fun P Q => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h P Q) p.c_pos.le

end Deep

variable {S T U : Set Plane} {P : Plane}

namespace High

theorem restrict (hx : High p x S) (h : T ⊆ S) : High p x T :=
  hx.high fun _ ht => (cap_on (h ht)).ge

end High

variable {i j : ℕ}

theorem ask_off (h : P ∉ S) : l.ask i S P = l.aff i P + p.zeta := ite_eq_right h

theorem aff_le_ask : l.aff i P ≤ l.ask i S P := by
  unfold ask
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right p.zeta_pos.le

namespace Tight

theorem enlarge (hx : l.Tight i x S) (h : S ⊆ T) : l.Tight i x T := by
  refine hx.mono fun P => ?_
  by_cases ht : P ∈ T
  · rw [ask_on ht]
    exact aff_le_ask
  · rw [ask_off (mt (@h P) ht)]
    exact ask_le

theorem univ (hx : l.Tight i x S) : l.Tight i x Set.univ :=
  hx.enlarge (Set.subset_univ _)

theorem inter (hx : l.Tight i x S) (hx' : l.Tight i x T) : l.Tight i x (S ∩ T) := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · apply le_max_of_le_right
    by_cases ht : P ∈ T
    · rw [ask_on (Set.mem_inter hs ht)]
      exact aff_le_ask
    · rw [ask_off ht]
      exact ask_le
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le

theorem sub (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x - y) S :=
  Deep.sub hx hy

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ a ∈ s, l.Tight i (x a) S) : l.Tight i (∑ a ∈ s, x a) S :=
  Deep.sum h

theorem mul (hx : l.Tight i x S) (hy : l.Tight j y T)
    (h : ∀ P ∈ S, ∀ Q ∈ T, P + Q ∈ U) : l.Tight (i + j) (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hs : P ∈ S
  · by_cases ht : Q ∈ T
    · rw [ask_on (h _ hs _ ht), aff_add]
      exact add_le_add aff_le_ask aff_le_ask
    · refine ask_le.trans ?_
      rw [ask_off ht, aff_add, add_assoc]
      exact add_le_add aff_le_ask le_rfl
  · refine ask_le.trans ?_
    rw [ask_off hs, aff_add, add_right_comm]
    exact add_le_add le_rfl aff_le_ask

/-- Cut the possible shallowness set down when an alternative expression
gives high depth on the points to remove. -/
theorem cut (hx : l.Tight i x S) (hx' : High p x T)
    (h : ∀ P ∈ S, P ∉ U → P ∈ T ∧ l.aff i P + p.zeta ≤ p.B ^ 4) :
    l.Tight i x U := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · by_cases hu : P ∈ U
    · rw [ask_on hu]
      exact le_max_of_le_left aff_le_ask
    obtain ⟨ht, hle⟩ := h P hs hu
    rw [cap_on ht]
    exact le_max_of_le_right (ask_le.trans hle)
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le

end Tight

/-- Patch two localized expressions when they agree to high depth on the
entire region of possible shallowness. -/
theorem Tight.patch (hx : l.Tight i x S) (hy : l.Tight i y S)
    (h : ∀ P ∈ S, l.aff i P + p.zeta ≤ p.B ^ 4) (hdiff : High p (x - y) S) :
    l.Cong i x y :=
  ⟨hx.univ, (hx.sub hy).cut hdiff fun P hs _ => ⟨hs, h P hs⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Split
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local representatives

We use a fixed symbolic split per genuine vector and degree. The local part
`l.rep` obeys the graded bound when the vector is ready (has depth both
at the common wall and at the curved profile on the band). More precisely
it is tight on the zone, by `locate`. The `l.rem` remainder has high depth
on the wider strip.

Additionally, we arrange that both pieces preserve any bin wall bound
(of a particular form; there are only finitely many bins). This is used
in the multiplication argument.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

variable (l) {i : ℕ} {x : Sig n E (ZMod q)}

variable (D)

variable {D}

namespace Ready

theorem rem_high (hx : Ready p D i x) : High p (l.rem D i x) (l.strip i) :=
  ((exists_rep l D i x).choose_spec hx).2.1

/-! ## Linear relations -/

end Ready

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

private theorem ec64359_1344_1_7 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec64359_1344_1_19 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1344_1_3 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1344_1_3 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1344_1_3 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1344_1_3 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1344_1_3 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1344_1_3 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1344_1_3 q p) → @LE.le Real Real.instLE (ec64359_1344_1_3 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1344_1_3 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_1344_1_3 q p)

private theorem ec64359_1344_1_38 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1344_1_3 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1344_1_3 q p) ec64359_1344_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1344_1_3 q p) ec64359_1344_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_1344_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1344_1_3 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1344_1_3 q p) → @LE.le Real Real.instLE (ec64359_1344_1_3 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1344_1_3 q p) ec64359_1344_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_1344_1_19 q p ec64359_1344_1_16 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_1344_1_39 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1344_1_3 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1344_1_3 q p) ec64359_1344_1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1344_1_3 q p) ec64359_1344_1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_1344_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_1344_1_3 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_1344_1_3 q p) → @LE.le Real Real.instLE (ec64359_1344_1_3 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_1344_1_3 q p) ec64359_1344_1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_1344_1_19 q p ec64359_1344_1_17 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_1344_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec64359_1344_1_44 ec64359_1344_1_15) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec64359_1344_1_15) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec64359_1344_1_15) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_1344_1_44 ec64359_1344_1_15 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec64359_1344_1_95 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91 ec64359_1344_1_18 ec64359_1344_1_91 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91

private theorem ec64359_1344_1_96 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_1344_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91

private theorem ec64359_1344_1_97 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_1344_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91

private theorem ec64359_1344_1_128 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91 ec64359_1344_1_6 ec64359_1344_1_34 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91 ec64359_1344_1_6 ec64359_1344_1_73 ec64359_1344_1_34 ec64359_1344_1_95

private theorem ec64359_1344_1_139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_1344_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)

private theorem ec64359_1344_1_140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_1344_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)

private theorem ec64359_1344_1_141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_52 (ec64359_1344_1_137 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)

private theorem ec64359_1344_1_142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)

private theorem ec64359_1344_1_143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_1344_1_138 q p)

private theorem ec64359_1344_1_144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_1344_1_138 q p)

private theorem ec64359_1344_1_145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_1344_1_138 q p)

private theorem ec64359_1344_1_146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_1344_1_138 q p)

private theorem ec64359_1344_1_147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_1344_1_138 q p)

private theorem ec64359_1344_1_148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_1344_1_138 q p)

private theorem ec64359_1344_1_149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_1344_1_138 q p)

private theorem ec64359_1344_1_152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_49 (ec64359_1344_1_135 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_142 q p ec64359_1344_1_49 ec64359_1344_1_78 (ec64359_1344_1_135 q p) (ec64359_1344_1_141 q p)

private theorem ec64359_1344_1_153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_45 (ec64359_1344_1_132 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_142 q p ec64359_1344_1_45 (ec64359_1344_1_51 q p) (ec64359_1344_1_132 q p) (ec64359_1344_1_152 q p)

private theorem ec64359_1344_1_154 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1344_1_73 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec64359_1344_1_18 ec64359_1344_1_91 (Nat.add ec64359_1344_1_36 ec64359_1344_1_43) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1344_1_73 (nat_lit 0) (ec64359_1344_1_21 ec64359_1344_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_1344_1_94) (ec64359_1344_1_97 ec64359_1344_1_6 ec64359_1344_1_73 ec64359_1344_1_34 ec64359_1344_1_95) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_1344_1_94 ec64359_1344_1_36 ec64359_1344_1_43 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_1344_1_94 ec64359_1344_1_29 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_1344_1_94 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1344_1_22 (nat_lit 0) ec64359_1344_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_1344_1_94) (ec64359_1344_1_96 (nat_lit 1) ec64359_1344_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_1344_1_128) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_1344_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec64359_1344_1_22) ec64359_1344_1_73 ec64359_1344_1_28 ec64359_1344_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_1344_1_94 ec64359_1344_1_22 ec64359_1344_1_25 (nat_lit 10000) (ec64359_1344_1_97 (nat_lit 1) ec64359_1344_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_1344_1_128)) (ec64359_1344_1_96 ec64359_1344_1_6 ec64359_1344_1_73 ec64359_1344_1_34 ec64359_1344_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_1344_1_73 ec64359_1344_1_22 Bool.false (nat_lit 10000) (nat_lit 0) ec64359_1344_1_63)))

private theorem ec64359_1344_1_155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_1344_1_3 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1344_1_73 (ec64359_1344_1_3 q p) ec64359_1344_1_154 (ec64359_1344_1_7 q p)

private theorem ec64359_1344_1_156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_42 (ec64359_1344_1_130 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_142 q p ec64359_1344_1_42 (ec64359_1344_1_14 q p) (ec64359_1344_1_130 q p) (ec64359_1344_1_153 q p)

private theorem ec64359_1344_1_157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)) (ec64359_1344_1_14 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_1344_1_52 ec64359_1344_1_42) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_139 q p ec64359_1344_1_42 (ec64359_1344_1_14 q p) (ec64359_1344_1_130 q p) (ec64359_1344_1_153 q p)

private theorem ec64359_1344_1_158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_40 (ec64359_1344_1_126 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_142 q p ec64359_1344_1_40 (ec64359_1344_1_50 q p) (ec64359_1344_1_126 q p) (ec64359_1344_1_156 q p)

private theorem ec64359_1344_1_159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_37 (ec64359_1344_1_124 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_142 q p ec64359_1344_1_37 ec64359_1344_1_10 (ec64359_1344_1_124 q p) (ec64359_1344_1_158 q p)

private theorem ec64359_1344_1_160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_33 (ec64359_1344_1_122 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_142 q p ec64359_1344_1_33 ec64359_1344_1_8 (ec64359_1344_1_122 q p) (ec64359_1344_1_159 q p)

private theorem ec64359_1344_1_161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)) ec64359_1344_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_1344_1_52 ec64359_1344_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_139 q p ec64359_1344_1_31 ec64359_1344_1_11 (ec64359_1344_1_118 q p) (ec64359_1344_1_160 q p)

private theorem ec64359_1344_1_162 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_31 (ec64359_1344_1_118 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_142 q p ec64359_1344_1_31 ec64359_1344_1_11 (ec64359_1344_1_118 q p) (ec64359_1344_1_160 q p)

private theorem ec64359_1344_1_163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_26 (ec64359_1344_1_110 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_142 q p ec64359_1344_1_26 ec64359_1344_1_9 (ec64359_1344_1_110 q p) (ec64359_1344_1_162 q p)

private theorem ec64359_1344_1_164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_13 ec64359_1344_1_76 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_142 q p ec64359_1344_1_13 (ec64359_1344_1_75 q p) ec64359_1344_1_76 (ec64359_1344_1_163 q p)

private theorem ec64359_1344_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) ec64359_1344_1_0 ec64359_1344_1_32 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_142 q p ec64359_1344_1_0 ec64359_1344_1_48 ec64359_1344_1_32 (ec64359_1344_1_164 q p)

private theorem ec64359_1344_1_166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_1344_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_1344_1_52 ec64359_1344_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_140 q p ec64359_1344_1_0 ec64359_1344_1_48 ec64359_1344_1_32 (ec64359_1344_1_164 q p)

private theorem ec64359_1344_1_167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.mul (Nat.succ (nat_lit 1247)) ec64359_1344_1_98) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_144 q p ec64359_1344_1_98 Bool.false (nat_lit 1247) (ec64359_1344_1_146 q p ec64359_1344_1_48 ec64359_1344_1_11 ec64359_1344_1_57 ec64359_1344_1_67 (ec64359_1344_1_166 q p) (ec64359_1344_1_161 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))

private theorem ec64359_1344_1_168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) ec64359_1344_1_127 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_103 ec64359_1344_1_127) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_143 q p ec64359_1344_1_103 ec64359_1344_1_127 Bool.false Bool.false (ec64359_1344_1_144 q p ec64359_1344_1_101 Bool.false (nat_lit 4) (ec64359_1344_1_149 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_1344_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec64359_1344_1_10) ec64359_1344_1_62 ec64359_1344_1_81 (ec64359_1344_1_148 q p ec64359_1344_1_48 ec64359_1344_1_57 (nat_lit 594) (ec64359_1344_1_166 q p)) (ec64359_1344_1_147 q p ec64359_1344_1_10 ec64359_1344_1_74 (nat_lit 256) (ec64359_1344_1_139 q p ec64359_1344_1_37 ec64359_1344_1_10 (ec64359_1344_1_124 q p) (ec64359_1344_1_158 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1))

private theorem ec64359_1344_1_169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) ec64359_1344_1_108 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_99 ec64359_1344_1_108) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_143 q p ec64359_1344_1_99 ec64359_1344_1_108 Bool.false Bool.false (ec64359_1344_1_167 q p)

private theorem ec64359_1344_1_170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_1344_1_48 ec64359_1344_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_56 ec64359_1344_1_59) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_146 q p ec64359_1344_1_22 ec64359_1344_1_48 ec64359_1344_1_56 ec64359_1344_1_59 (ec64359_1344_1_140 q p (nat_lit 1) ec64359_1344_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64848)) (ec64359_1344_1_165 q p)) (ec64359_1344_1_139 q p ec64359_1344_1_0 ec64359_1344_1_48 ec64359_1344_1_32 (ec64359_1344_1_164 q p))

private theorem ec64359_1344_1_171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_56 ec64359_1344_1_59) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_170 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_1344_1_48 ec64359_1344_1_22 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec64359_1344_1_172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_1344_1_75 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_1344_1_51 q p) ec64359_1344_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_61 ec64359_1344_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_145 q p (ec64359_1344_1_75 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_1344_1_51 q p) ec64359_1344_1_11) ec64359_1344_1_61 ec64359_1344_1_107 (ec64359_1344_1_140 q p ec64359_1344_1_13 (ec64359_1344_1_75 q p) ec64359_1344_1_76 (ec64359_1344_1_163 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_1344_1_138 q p) (ec64359_1344_1_51 q p) ec64359_1344_1_11 ec64359_1344_1_88 ec64359_1344_1_67 (ec64359_1344_1_139 q p ec64359_1344_1_45 (ec64359_1344_1_51 q p) (ec64359_1344_1_132 q p) (ec64359_1344_1_152 q p)) (ec64359_1344_1_161 q p))

private theorem ec64359_1344_1_173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.mul (Nat.succ (nat_lit 4217)) ec64359_1344_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_144 q p ec64359_1344_1_92 Bool.false (nat_lit 4217) (ec64359_1344_1_171 q p)

private theorem ec64359_1344_1_174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_117 ec64359_1344_1_109) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_143 q p ec64359_1344_1_117 ec64359_1344_1_109 Bool.false Bool.false (ec64359_1344_1_144 q p ec64359_1344_1_113 Bool.false (nat_lit 31) (ec64359_1344_1_145 q p (ec64359_1344_1_51 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (ec64359_1344_1_14 q p)) ec64359_1344_1_87 ec64359_1344_1_86 (ec64359_1344_1_140 q p ec64359_1344_1_45 (ec64359_1344_1_51 q p) (ec64359_1344_1_132 q p) (ec64359_1344_1_152 q p)) (ec64359_1344_1_147 q p (ec64359_1344_1_14 q p) ec64359_1344_1_83 (nat_lit 120) (ec64359_1344_1_157 q p)) (ec64359_1344_1_38 q p).2.1)) (ec64359_1344_1_144 q p ec64359_1344_1_106 Bool.false (nat_lit 319) (ec64359_1344_1_146 q p ec64359_1344_1_9 ec64359_1344_1_78 ec64359_1344_1_66 ec64359_1344_1_90 (ec64359_1344_1_140 q p ec64359_1344_1_26 ec64359_1344_1_9 (ec64359_1344_1_110 q p) (ec64359_1344_1_162 q p)) (ec64359_1344_1_139 q p ec64359_1344_1_49 ec64359_1344_1_78 (ec64359_1344_1_135 q p) (ec64359_1344_1_141 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec64359_1344_1_73 Bool.false (nat_lit 10000) (nat_lit 1) ec64359_1344_1_63)))

private theorem ec64359_1344_1_175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_61 ec64359_1344_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_172 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec64359_1344_1_71 q p) (ec64359_1344_1_47 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec64359_1344_1_27 (ec64359_1344_1_47 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl Bool Bool.true)).1 ((ec64359_1344_1_38 q p).1 (ec64359_1344_1_155 q p)))

private theorem ec64359_1344_1_176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_1344_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_1344_1_20 ec64359_1344_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_102 ec64359_1344_1_65) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_146 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_1344_1_20 ec64359_1344_1_8) ec64359_1344_1_9 ec64359_1344_1_102 ec64359_1344_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_1344_1_138 q p) ec64359_1344_1_20 ec64359_1344_1_8 ec64359_1344_1_70 ec64359_1344_1_72 (ec64359_1344_1_148 q p ec64359_1344_1_11 ec64359_1344_1_68 (nat_lit 4) (ec64359_1344_1_140 q p ec64359_1344_1_31 ec64359_1344_1_11 (ec64359_1344_1_118 q p) (ec64359_1344_1_160 q p))) (ec64359_1344_1_140 q p ec64359_1344_1_33 ec64359_1344_1_8 (ec64359_1344_1_122 q p) (ec64359_1344_1_159 q p))) (ec64359_1344_1_139 q p ec64359_1344_1_26 ec64359_1344_1_9 (ec64359_1344_1_110 q p) (ec64359_1344_1_162 q p))

private theorem ec64359_1344_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_102 ec64359_1344_1_65) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_176 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec64359_1344_1_178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.mul (Nat.succ (nat_lit 31)) ec64359_1344_1_121) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_144 q p ec64359_1344_1_121 Bool.false (nat_lit 31) (ec64359_1344_1_175 q p)

private theorem ec64359_1344_1_179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.mul (Nat.succ (nat_lit 319)) ec64359_1344_1_119) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_144 q p ec64359_1344_1_119 Bool.false (nat_lit 319) (ec64359_1344_1_177 q p)

private theorem ec64359_1344_1_180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) ec64359_1344_1_114 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_123 ec64359_1344_1_114) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_143 q p ec64359_1344_1_123 ec64359_1344_1_114 Bool.false Bool.true (ec64359_1344_1_178 q p)

private theorem ec64359_1344_1_181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) ec64359_1344_1_125 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_120 ec64359_1344_1_125) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_143 q p ec64359_1344_1_120 ec64359_1344_1_125 Bool.false Bool.false (ec64359_1344_1_179 q p)

private theorem ec64359_1344_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_112 ec64359_1344_1_129) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_143 q p ec64359_1344_1_112 ec64359_1344_1_129 Bool.false Bool.false (ec64359_1344_1_144 q p ec64359_1344_1_111 Bool.false (nat_lit 31) (ec64359_1344_1_146 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) (ec64359_1344_1_14 q p)) (ec64359_1344_1_50 q p) ec64359_1344_1_85 ec64359_1344_1_82 (ec64359_1344_1_148 q p (ec64359_1344_1_14 q p) ec64359_1344_1_84 (nat_lit 130) (ec64359_1344_1_140 q p ec64359_1344_1_42 (ec64359_1344_1_14 q p) (ec64359_1344_1_130 q p) (ec64359_1344_1_153 q p))) (ec64359_1344_1_139 q p ec64359_1344_1_40 (ec64359_1344_1_50 q p) (ec64359_1344_1_126 q p) (ec64359_1344_1_156 q p)) (ec64359_1344_1_39 q p).2.1)) (ec64359_1344_1_174 q p)

private theorem ec64359_1344_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_99 ec64359_1344_1_108) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_169 q p (ec64359_1344_1_144 q p ec64359_1344_1_105 Bool.false (nat_lit 319) (ec64359_1344_1_146 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_1344_1_10) ec64359_1344_1_8 ec64359_1344_1_79 ec64359_1344_1_69 (ec64359_1344_1_148 q p ec64359_1344_1_10 ec64359_1344_1_77 (nat_lit 4) (ec64359_1344_1_140 q p ec64359_1344_1_37 ec64359_1344_1_10 (ec64359_1344_1_124 q p) (ec64359_1344_1_158 q p))) (ec64359_1344_1_139 q p ec64359_1344_1_33 ec64359_1344_1_8 (ec64359_1344_1_122 q p) (ec64359_1344_1_159 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))))

private theorem ec64359_1344_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_64 ec64359_1344_1_93) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_143 q p ec64359_1344_1_64 ec64359_1344_1_93 Bool.true Bool.false (ec64359_1344_1_144 q p ec64359_1344_1_58 Bool.true (nat_lit 4217) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_1344_1_138 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_1344_1_22 (nat_lit 0) ec64359_1344_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_1344_1_138 q p)) (ec64359_1344_1_139 q p (nat_lit 1) ec64359_1344_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64848)) (ec64359_1344_1_165 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec64359_1344_1_173 q p)

private theorem ec64359_1344_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_120 ec64359_1344_1_125) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_181 q p (ec64359_1344_1_183 q p)

private theorem ec64359_1344_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_123 ec64359_1344_1_114) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_180 q p (ec64359_1344_1_184 q p)

private theorem ec64359_1344_1_187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) ec64359_1344_1_133 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_134 ec64359_1344_1_133) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_143 q p ec64359_1344_1_134 ec64359_1344_1_133 Bool.false Bool.false (ec64359_1344_1_185 q p)

private theorem ec64359_1344_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) ec64359_1344_1_136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_131 ec64359_1344_1_136) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_143 q p ec64359_1344_1_131 ec64359_1344_1_136 Bool.true Bool.false (ec64359_1344_1_186 q p)

private theorem ec64359_1344_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_131 ec64359_1344_1_136) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_188 q p (ec64359_1344_1_182 q p)

private theorem ec64359_1344_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) ec64359_1344_1_151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add ec64359_1344_1_150 ec64359_1344_1_151) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_143 q p ec64359_1344_1_150 ec64359_1344_1_151 Bool.true Bool.false (ec64359_1344_1_189 q p)

private theorem ec64359_1344_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_144 q p

private theorem ec64359_1344_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_1344_1_138 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_1344_1_138 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_149 q p

private theorem ec64359_1344_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_1344_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_1344_1_140 q p

private theorem ec64359_1344_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (ec64359_1344_1_71 q p) (ec64359_1344_1_46 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (ec64359_1344_1_71 q p) (ec64359_1344_1_46 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 64848) ec64359_1344_1_52 (ec64359_1344_1_137 q p) (Nat.add ec64359_1344_1_150 ec64359_1344_1_151) (ec64359_1344_1_190 q p (ec64359_1344_1_187 q p (ec64359_1344_1_168 q p (ec64359_1344_1_143 q p ec64359_1344_1_116 ec64359_1344_1_104 Bool.false Bool.false (ec64359_1344_1_192 q p ec64359_1344_1_115 Bool.false (nat_lit 319) (ec64359_1344_1_194 q p ec64359_1344_1_78 (ec64359_1344_1_14 q p) ec64359_1344_1_89 ec64359_1344_1_83 (ec64359_1344_1_195 q p ec64359_1344_1_49 ec64359_1344_1_78 (ec64359_1344_1_135 q p) (ec64359_1344_1_141 q p)) (ec64359_1344_1_157 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec64359_1344_1_73 (ec64359_1344_1_3 q p) (ec64359_1344_1_7 q p) ec64359_1344_1_154))) (ec64359_1344_1_192 q p ec64359_1344_1_100 Bool.false (nat_lit 31) (ec64359_1344_1_194 q p (ec64359_1344_1_191 q p) (ec64359_1344_1_196 q p) ec64359_1344_1_80 ec64359_1344_1_60 (ec64359_1344_1_195 q p ec64359_1344_1_40 (ec64359_1344_1_191 q p) (ec64359_1344_1_126 q p) (ec64359_1344_1_156 q p)) (ec64359_1344_1_139 q p ec64359_1344_1_13 (ec64359_1344_1_196 q p) ec64359_1344_1_76 (ec64359_1344_1_163 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_1344_1_197 q p) (ec64359_1344_1_193 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec64359_1344_1_193 q p) (ec64359_1344_1_197 q p) h) ((ec64359_1344_1_39 q p).1 (ec64359_1344_1_155 q p))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem zone_slope (hi : 1 ≤ i) (h : P ∈ l.zone i) : |slope P| < p.U := by
  have hp := zone_pos_q846 hi h
  rw [abs_lt, slope, lt_div_iff₀ hp, div_lt_iff₀ hp]
  exact ⟨lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (neg_lt_neg (by 
                                               exact (@Classical.byContradiction (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (ec64359_1344_1_71 q p) (ec64359_1344_1_46 q p)) (ec64359_1344_1_198 q p)))) hp)
    h.2.1, h.2.2⟩

private theorem ec64359_2062_1_6 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec64359_2062_1_15 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_0 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2062_1_0 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_0 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2062_1_0 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2062_1_0 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_0 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_0 q p) → @LE.le Real Real.instLE (ec64359_2062_1_0 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2062_1_0 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_2062_1_0 q p)

private theorem ec64359_2062_1_36 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_0 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2062_1_0 q p) ec64359_2062_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2062_1_0 q p) ec64359_2062_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_2062_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_0 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_0 q p) → @LE.le Real Real.instLE (ec64359_2062_1_0 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2062_1_0 q p) ec64359_2062_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_2062_1_15 q p ec64359_2062_1_16 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_2062_1_37 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_0 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2062_1_0 q p) ec64359_2062_1_14)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2062_1_0 q p) ec64359_2062_1_14)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_2062_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_0 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_0 q p) → @LE.le Real Real.instLE (ec64359_2062_1_0 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_2062_1_0 q p) ec64359_2062_1_14) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_2062_1_15 q p ec64359_2062_1_14 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_2062_1_49 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_2062_1_46 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_46 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_46 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_2062_1_46 q p))) (And (@LT.lt Real Real.instLT (ec64359_2062_1_46 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_2062_1_46 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_46 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_2062_1_46 q p))) (@LE.le Real Real.instLE (ec64359_2062_1_46 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_2062_1_46 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_2062_1_46 q p)

private theorem ec64359_2062_1_50 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_2062_1_45 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_2062_1_45 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_2062_1_45 q p))) (And (@LT.lt Real Real.instLT (ec64359_2062_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_2062_1_45 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_2062_1_45 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_2062_1_45 q p))) (@LE.le Real Real.instLE (ec64359_2062_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_2062_1_45 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_2062_1_45 q p)

private theorem ec64359_2062_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec64359_2062_1_44 ec64359_2062_1_17) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec64359_2062_1_17) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec64359_2062_1_17) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_2062_1_44 ec64359_2062_1_17 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec64359_2062_1_103 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98 ec64359_2062_1_18 ec64359_2062_1_98 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98

private theorem ec64359_2062_1_104 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_2062_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98

private theorem ec64359_2062_1_105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2062_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98

private theorem ec64359_2062_1_141 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98 ec64359_2062_1_5 ec64359_2062_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98 ec64359_2062_1_5 ec64359_2062_1_74 ec64359_2062_1_31 ec64359_2062_1_103

private theorem ec64359_2062_1_157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_2062_1_59 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p)

private theorem ec64359_2062_1_158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p)

private theorem ec64359_2062_1_159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2062_1_59 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p)

private theorem ec64359_2062_1_160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_59 (ec64359_2062_1_156 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p)

private theorem ec64359_2062_1_162 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_2062_1_161 q p)

private theorem ec64359_2062_1_163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_2062_1_161 q p)

private theorem ec64359_2062_1_164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_2062_1_161 q p)

private theorem ec64359_2062_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_2062_1_161 q p)

private theorem ec64359_2062_1_166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_2062_1_161 q p)

private theorem ec64359_2062_1_167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_2062_1_161 q p)

private theorem ec64359_2062_1_168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_2062_1_161 q p)

private theorem ec64359_2062_1_169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_2062_1_161 q p)

private theorem ec64359_2062_1_172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_58 (ec64359_2062_1_154 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_58 ec64359_2062_1_9 (ec64359_2062_1_154 q p) (ec64359_2062_1_160 q p)

private theorem ec64359_2062_1_173 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2062_1_74 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec64359_2062_1_18 ec64359_2062_1_98 (Nat.add ec64359_2062_1_34 ec64359_2062_1_42) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2062_1_74 (nat_lit 0) (ec64359_2062_1_19 ec64359_2062_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_2062_1_106) (ec64359_2062_1_104 ec64359_2062_1_5 ec64359_2062_1_74 ec64359_2062_1_31 ec64359_2062_1_103) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_2062_1_106 ec64359_2062_1_34 ec64359_2062_1_42 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_2062_1_106 ec64359_2062_1_26 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_2062_1_106 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2062_1_20 (nat_lit 0) ec64359_2062_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_2062_1_106) (ec64359_2062_1_105 (nat_lit 1) ec64359_2062_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_2062_1_141) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_2062_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec64359_2062_1_20) ec64359_2062_1_74 ec64359_2062_1_27 ec64359_2062_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_2062_1_106 ec64359_2062_1_20 ec64359_2062_1_24 (nat_lit 10000) (ec64359_2062_1_104 (nat_lit 1) ec64359_2062_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_2062_1_141)) (ec64359_2062_1_105 ec64359_2062_1_5 ec64359_2062_1_74 ec64359_2062_1_31 ec64359_2062_1_103) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_2062_1_74 ec64359_2062_1_20 Bool.false (nat_lit 10000) (nat_lit 0) ec64359_2062_1_63)))

private theorem ec64359_2062_1_174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_2062_1_0 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2062_1_74 (ec64359_2062_1_0 q p) ec64359_2062_1_173 (ec64359_2062_1_6 q p)

private theorem ec64359_2062_1_175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_54 (ec64359_2062_1_153 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_54 ec64359_2062_1_8 (ec64359_2062_1_153 q p) (ec64359_2062_1_172 q p)

private theorem ec64359_2062_1_176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_47 (ec64359_2062_1_152 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_47 ec64359_2062_1_10 (ec64359_2062_1_152 q p) (ec64359_2062_1_175 q p)

private theorem ec64359_2062_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p)) ec64359_2062_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2062_1_59 ec64359_2062_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_159 q p ec64359_2062_1_47 ec64359_2062_1_10 (ec64359_2062_1_152 q p) (ec64359_2062_1_175 q p)

private theorem ec64359_2062_1_178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_41 (ec64359_2062_1_149 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_41 ec64359_2062_1_11 (ec64359_2062_1_149 q p) (ec64359_2062_1_176 q p)

private theorem ec64359_2062_1_179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_40 (ec64359_2062_1_148 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_40 (ec64359_2062_1_96 q p) (ec64359_2062_1_148 q p) (ec64359_2062_1_178 q p)

private theorem ec64359_2062_1_180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_39 (ec64359_2062_1_144 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_39 ec64359_2062_1_78 (ec64359_2062_1_144 q p) (ec64359_2062_1_179 q p)

private theorem ec64359_2062_1_181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_35 (ec64359_2062_1_140 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_35 (ec64359_2062_1_51 q p) (ec64359_2062_1_140 q p) (ec64359_2062_1_180 q p)

private theorem ec64359_2062_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_30 (ec64359_2062_1_134 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_30 (ec64359_2062_1_57 q p) (ec64359_2062_1_134 q p) (ec64359_2062_1_181 q p)

private theorem ec64359_2062_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p)) (ec64359_2062_1_12 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_2062_1_59 ec64359_2062_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_159 q p ec64359_2062_1_28 (ec64359_2062_1_12 q p) (ec64359_2062_1_130 q p) (ec64359_2062_1_182 q p)

private theorem ec64359_2062_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_28 (ec64359_2062_1_130 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_28 (ec64359_2062_1_12 q p) (ec64359_2062_1_130 q p) (ec64359_2062_1_182 q p)

private theorem ec64359_2062_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_25 (ec64359_2062_1_109 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_25 (ec64359_2062_1_52 q p) (ec64359_2062_1_109 q p) (ec64359_2062_1_184 q p)

private theorem ec64359_2062_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_13 ec64359_2062_1_75 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_13 (ec64359_2062_1_56 q p) ec64359_2062_1_75 (ec64359_2062_1_185 q p)

private theorem ec64359_2062_1_187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) ec64359_2062_1_1 ec64359_2062_1_32 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_158 q p ec64359_2062_1_1 ec64359_2062_1_48 ec64359_2062_1_32 (ec64359_2062_1_186 q p)

private theorem ec64359_2062_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_2062_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_2062_1_59 ec64359_2062_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_157 q p ec64359_2062_1_1 ec64359_2062_1_48 ec64359_2062_1_32 (ec64359_2062_1_186 q p)

private theorem ec64359_2062_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2062_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add (nat_lit 0) ec64359_2062_1_62) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_162 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_2062_1_20 (nat_lit 0) ec64359_2062_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_2062_1_161 q p)) (ec64359_2062_1_159 q p (nat_lit 1) ec64359_2062_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33456)) (ec64359_2062_1_187 q p))

private theorem ec64359_2062_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add (nat_lit 0) ec64359_2062_1_62) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_189 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec64359_2062_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_2062_1_161 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_2062_1_57 q p) ec64359_2062_1_10) (Nat.add ec64359_2062_1_80 ec64359_2062_1_92) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_2062_1_161 q p) (ec64359_2062_1_57 q p) ec64359_2062_1_10 ec64359_2062_1_80 ec64359_2062_1_92 (ec64359_2062_1_159 q p ec64359_2062_1_30 (ec64359_2062_1_57 q p) (ec64359_2062_1_134 q p) (ec64359_2062_1_181 q p)) (ec64359_2062_1_177 q p)

private theorem ec64359_2062_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_2062_1_126) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_126 Bool.false (nat_lit 191) (ec64359_2062_1_169 q p ec64359_2062_1_11 ec64359_2062_1_78 ec64359_2062_1_90 ec64359_2062_1_85 (ec64359_2062_1_157 q p ec64359_2062_1_41 ec64359_2062_1_11 (ec64359_2062_1_149 q p) (ec64359_2062_1_176 q p)) (ec64359_2062_1_159 q p ec64359_2062_1_39 ec64359_2062_1_78 (ec64359_2062_1_144 q p) (ec64359_2062_1_179 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec64359_2062_1_74 Bool.false (nat_lit 10000) (nat_lit 1) ec64359_2062_1_63))

private theorem ec64359_2062_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 2485)) ec64359_2062_1_67) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_67 Bool.true (nat_lit 2485) (ec64359_2062_1_190 q p)

private theorem ec64359_2062_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_2062_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_2062_1_22 ec64359_2062_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_131 ec64359_2062_1_89) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_169 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_2062_1_22 ec64359_2062_1_8) ec64359_2062_1_11 ec64359_2062_1_131 ec64359_2062_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_2062_1_161 q p) ec64359_2062_1_22 ec64359_2062_1_8 ec64359_2062_1_94 ec64359_2062_1_95 (ec64359_2062_1_163 q p ec64359_2062_1_10 ec64359_2062_1_91 (nat_lit 4) (ec64359_2062_1_157 q p ec64359_2062_1_47 ec64359_2062_1_10 (ec64359_2062_1_152 q p) (ec64359_2062_1_175 q p))) (ec64359_2062_1_157 q p ec64359_2062_1_54 ec64359_2062_1_8 (ec64359_2062_1_153 q p) (ec64359_2062_1_172 q p))) (ec64359_2062_1_159 q p ec64359_2062_1_41 ec64359_2062_1_11 (ec64359_2062_1_149 q p) (ec64359_2062_1_176 q p))

private theorem ec64359_2062_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_131 ec64359_2062_1_89) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_194 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec64359_2062_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) ec64359_2062_1_147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_128 ec64359_2062_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p ec64359_2062_1_128 ec64359_2062_1_147 Bool.false Bool.false (ec64359_2062_1_192 q p)

private theorem ec64359_2062_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) ec64359_2062_1_108 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_71 ec64359_2062_1_108) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p ec64359_2062_1_71 ec64359_2062_1_108 Bool.true Bool.false (ec64359_2062_1_193 q p)

private theorem ec64359_2062_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_2062_1_138) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_138 Bool.false (nat_lit 191) (ec64359_2062_1_195 q p)

private theorem ec64359_2062_1_199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_2062_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec64359_2062_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_70 ec64359_2062_1_102) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_166 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_2062_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec64359_2062_1_9) ec64359_2062_1_70 ec64359_2062_1_102 (ec64359_2062_1_163 q p ec64359_2062_1_48 ec64359_2062_1_65 (nat_lit 594) (ec64359_2062_1_188 q p)) (ec64359_2062_1_164 q p ec64359_2062_1_9 ec64359_2062_1_100 (nat_lit 256) (ec64359_2062_1_159 q p ec64359_2062_1_58 ec64359_2062_1_9 (ec64359_2062_1_154 q p) (ec64359_2062_1_160 q p)))

private theorem ec64359_2062_1_200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_70 ec64359_2062_1_102) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_199 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec64359_2062_1_201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) ec64359_2062_1_122 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_139 ec64359_2062_1_122) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p ec64359_2062_1_139 ec64359_2062_1_122 Bool.false Bool.false (ec64359_2062_1_198 q p)

private theorem ec64359_2062_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 2)) ec64359_2062_1_124) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_124 Bool.false (nat_lit 2) (ec64359_2062_1_200 q p)

private theorem ec64359_2062_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_2062_1_10 ec64359_2062_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_65 ec64359_2062_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_169 q p ec64359_2062_1_48 ec64359_2062_1_10 ec64359_2062_1_65 ec64359_2062_1_92 (ec64359_2062_1_188 q p) (ec64359_2062_1_177 q p)

private theorem ec64359_2062_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_65 ec64359_2062_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_203 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec64359_2062_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 703)) ec64359_2062_1_118) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_118 Bool.false (nat_lit 703) (ec64359_2062_1_204 q p)

private theorem ec64359_2062_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec64359_2062_1_78 (ec64359_2062_1_12 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_86 ec64359_2062_1_77) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_166 q p ec64359_2062_1_78 (ec64359_2062_1_12 q p) ec64359_2062_1_86 ec64359_2062_1_77 (ec64359_2062_1_157 q p ec64359_2062_1_39 ec64359_2062_1_78 (ec64359_2062_1_144 q p) (ec64359_2062_1_179 q p)) (ec64359_2062_1_183 q p)

private theorem ec64359_2062_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_2062_1_57 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_2062_1_51 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_79 ec64359_2062_1_84) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_167 q p (ec64359_2062_1_57 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_2062_1_51 q p)) ec64359_2062_1_79 ec64359_2062_1_84 (ec64359_2062_1_157 q p ec64359_2062_1_30 (ec64359_2062_1_57 q p) (ec64359_2062_1_134 q p) (ec64359_2062_1_181 q p)) (ec64359_2062_1_157 q p ec64359_2062_1_35 (ec64359_2062_1_51 q p) (ec64359_2062_1_140 q p) (ec64359_2062_1_180 q p))

private theorem ec64359_2062_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_79 ec64359_2062_1_84) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_207 q p (ec64359_2062_1_49 q p).1

private theorem ec64359_2062_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec64359_2062_1_56 q p) (ec64359_2062_1_96 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_68 ec64359_2062_1_87) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_162 q p (ec64359_2062_1_56 q p) (ec64359_2062_1_96 q p) ec64359_2062_1_68 ec64359_2062_1_87 (ec64359_2062_1_157 q p ec64359_2062_1_13 (ec64359_2062_1_56 q p) ec64359_2062_1_75 (ec64359_2062_1_185 q p)) (ec64359_2062_1_159 q p ec64359_2062_1_40 (ec64359_2062_1_96 q p) (ec64359_2062_1_148 q p) (ec64359_2062_1_178 q p))

private theorem ec64359_2062_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_2062_1_115) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_115 Bool.false (nat_lit 63) (ec64359_2062_1_208 q p)

private theorem ec64359_2062_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_2062_1_51 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec64359_2062_1_12 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_82 ec64359_2062_1_83) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_169 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec64359_2062_1_12 q p)) (ec64359_2062_1_51 q p) ec64359_2062_1_82 ec64359_2062_1_83 (ec64359_2062_1_163 q p (ec64359_2062_1_12 q p) ec64359_2062_1_76 (nat_lit 15) (ec64359_2062_1_157 q p ec64359_2062_1_28 (ec64359_2062_1_12 q p) (ec64359_2062_1_130 q p) (ec64359_2062_1_182 q p))) (ec64359_2062_1_159 q p ec64359_2062_1_35 (ec64359_2062_1_51 q p) (ec64359_2062_1_140 q p) (ec64359_2062_1_180 q p))

private theorem ec64359_2062_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_82 ec64359_2062_1_83) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_211 q p (ec64359_2062_1_36 q p).2.1

private theorem ec64359_2062_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) ec64359_2062_1_120 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_121 ec64359_2062_1_120) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p ec64359_2062_1_121 ec64359_2062_1_120 Bool.false Bool.false (ec64359_2062_1_210 q p)

private theorem ec64359_2062_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_86 ec64359_2062_1_77) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_206 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec64359_2062_1_74 (ec64359_2062_1_0 q p) (ec64359_2062_1_6 q p) ec64359_2062_1_173)

private theorem ec64359_2062_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_2062_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_117 Bool.false (nat_lit 63) (ec64359_2062_1_212 q p)

private theorem ec64359_2062_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_2062_1_116) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_116 Bool.false (nat_lit 191) (ec64359_2062_1_214 q p)

private theorem ec64359_2062_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_2062_1_96 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_2062_1_57 q p) ec64359_2062_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_88 ec64359_2062_1_125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_167 q p (ec64359_2062_1_96 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_2062_1_57 q p) ec64359_2062_1_10) ec64359_2062_1_88 ec64359_2062_1_125 (ec64359_2062_1_157 q p ec64359_2062_1_40 (ec64359_2062_1_96 q p) (ec64359_2062_1_148 q p) (ec64359_2062_1_178 q p)) (ec64359_2062_1_191 q p)

private theorem ec64359_2062_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) ec64359_2062_1_136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_123 ec64359_2062_1_136) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p ec64359_2062_1_123 ec64359_2062_1_136 Bool.false Bool.false (ec64359_2062_1_216 q p)

private theorem ec64359_2062_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_2062_1_52 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec64359_2062_1_12 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_73 ec64359_2062_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_167 q p (ec64359_2062_1_52 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec64359_2062_1_12 q p)) ec64359_2062_1_73 ec64359_2062_1_81 (ec64359_2062_1_157 q p ec64359_2062_1_25 (ec64359_2062_1_52 q p) (ec64359_2062_1_109 q p) (ec64359_2062_1_184 q p)) (ec64359_2062_1_164 q p (ec64359_2062_1_12 q p) ec64359_2062_1_77 (nat_lit 12) (ec64359_2062_1_183 q p))

private theorem ec64359_2062_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_73 ec64359_2062_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_219 q p (ec64359_2062_1_37 q p).2.1

private theorem ec64359_2062_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_2062_1_112) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_112 Bool.false (nat_lit 63) (ec64359_2062_1_220 q p)

private theorem ec64359_2062_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec64359_2062_1_56 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_2062_1_52 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_72 ec64359_2062_1_69) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_169 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_2062_1_52 q p)) (ec64359_2062_1_56 q p) ec64359_2062_1_72 ec64359_2062_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec64359_2062_1_161 q p) (ec64359_2062_1_52 q p) ec64359_2062_1_72 (ec64359_2062_1_159 q p ec64359_2062_1_25 (ec64359_2062_1_52 q p) (ec64359_2062_1_109 q p) (ec64359_2062_1_184 q p))) (ec64359_2062_1_159 q p ec64359_2062_1_13 (ec64359_2062_1_56 q p) ec64359_2062_1_75 (ec64359_2062_1_185 q p))

private theorem ec64359_2062_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_72 ec64359_2062_1_69) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_222 q p (ec64359_2062_1_50 q p).1

private theorem ec64359_2062_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_88 ec64359_2062_1_125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_217 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec64359_2062_1_93 q p) (ec64359_2062_1_53 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec64359_2062_1_43 (ec64359_2062_1_53 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl Bool Bool.true)).1 ((ec64359_2062_1_49 q p).2.1 ((ec64359_2062_1_36 q p).1 (ec64359_2062_1_174 q p))))

private theorem ec64359_2062_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_2062_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_110 Bool.false (nat_lit 63) (ec64359_2062_1_223 q p)

private theorem ec64359_2062_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_2062_1_135) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_135 Bool.false (nat_lit 63) (ec64359_2062_1_224 q p)

private theorem ec64359_2062_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_133 ec64359_2062_1_127) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p ec64359_2062_1_133 ec64359_2062_1_127 Bool.false Bool.false (ec64359_2062_1_168 q p ec64359_2062_1_132 Bool.false (nat_lit 191) (ec64359_2062_1_169 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_2062_1_9) ec64359_2062_1_8 ec64359_2062_1_101 ec64359_2062_1_97 (ec64359_2062_1_163 q p ec64359_2062_1_9 ec64359_2062_1_99 (nat_lit 4) (ec64359_2062_1_157 q p ec64359_2062_1_58 ec64359_2062_1_9 (ec64359_2062_1_154 q p) (ec64359_2062_1_160 q p))) (ec64359_2062_1_159 q p ec64359_2062_1_54 ec64359_2062_1_8 (ec64359_2062_1_153 q p) (ec64359_2062_1_172 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec64359_2062_1_202 q p)

private theorem ec64359_2062_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) ec64359_2062_1_113 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_111 ec64359_2062_1_113) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p ec64359_2062_1_111 ec64359_2062_1_113 Bool.false Bool.false (ec64359_2062_1_225 q p)

private theorem ec64359_2062_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_2062_1_48 ec64359_2062_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_64 ec64359_2062_1_66) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_169 q p ec64359_2062_1_20 ec64359_2062_1_48 ec64359_2062_1_64 ec64359_2062_1_66 (ec64359_2062_1_157 q p (nat_lit 1) ec64359_2062_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33456)) (ec64359_2062_1_187 q p)) (ec64359_2062_1_159 q p ec64359_2062_1_1 ec64359_2062_1_48 ec64359_2062_1_32 (ec64359_2062_1_186 q p))

private theorem ec64359_2062_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_64 ec64359_2062_1_66) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_229 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_2062_1_48 ec64359_2062_1_20 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec64359_2062_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.mul (Nat.succ (nat_lit 2485)) ec64359_2062_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_168 q p ec64359_2062_1_107 Bool.false (nat_lit 2485) (ec64359_2062_1_230 q p)

private theorem ec64359_2062_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) ec64359_2062_1_146 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_145 ec64359_2062_1_146) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p ec64359_2062_1_145 ec64359_2062_1_146 Bool.false Bool.false (ec64359_2062_1_227 q p)

private theorem ec64359_2062_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_139 ec64359_2062_1_122) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_201 q p (ec64359_2062_1_205 q p)

private theorem ec64359_2062_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_121 ec64359_2062_1_120) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_213 q p (ec64359_2062_1_215 q p)

private theorem ec64359_2062_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_71 ec64359_2062_1_108) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_197 q p (ec64359_2062_1_231 q p)

private theorem ec64359_2062_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_123 ec64359_2062_1_136) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_218 q p (ec64359_2062_1_226 q p)

private theorem ec64359_2062_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_111 ec64359_2062_1_113) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_228 q p (ec64359_2062_1_221 q p)

private theorem ec64359_2062_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) ec64359_2062_1_142 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_137 ec64359_2062_1_142) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p ec64359_2062_1_137 ec64359_2062_1_142 Bool.false Bool.false (ec64359_2062_1_237 q p)

private theorem ec64359_2062_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_128 ec64359_2062_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_196 q p (ec64359_2062_1_233 q p)

private theorem ec64359_2062_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) ec64359_2062_1_155 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_151 ec64359_2062_1_155) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p ec64359_2062_1_151 ec64359_2062_1_155 Bool.false Bool.false (ec64359_2062_1_239 q p)

private theorem ec64359_2062_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_145 ec64359_2062_1_146) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_232 q p (ec64359_2062_1_236 q p)

private theorem ec64359_2062_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_137 ec64359_2062_1_142) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_238 q p (ec64359_2062_1_234 q p)

private theorem ec64359_2062_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add ec64359_2062_1_151 ec64359_2062_1_155) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_240 q p (ec64359_2062_1_241 q p)

private theorem ec64359_2062_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_2062_1_161 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_2062_1_165 q p

private theorem ec64359_2062_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec64359_2062_1_93 q p) (ec64359_2062_1_55 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec64359_2062_1_93 q p) (ec64359_2062_1_55 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 33456) ec64359_2062_1_59 (ec64359_2062_1_156 q p) (Nat.add ec64359_2062_1_170 ec64359_2062_1_171) (ec64359_2062_1_244 q p ec64359_2062_1_170 ec64359_2062_1_171 Bool.true Bool.false (ec64359_2062_1_244 q p ec64359_2062_1_143 ec64359_2062_1_150 Bool.true Bool.false (ec64359_2062_1_244 q p ec64359_2062_1_119 ec64359_2062_1_129 Bool.true Bool.true (ec64359_2062_1_168 q p ec64359_2062_1_114 Bool.true (nat_lit 63) (ec64359_2062_1_209 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec64359_2062_1_246 q p) (ec64359_2062_1_245 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec64359_2062_1_245 q p) (ec64359_2062_1_246 q p) h) ((ec64359_2062_1_50 q p).2.1 ((ec64359_2062_1_37 q p).1 (ec64359_2062_1_174 q p)))))) (ec64359_2062_1_235 q p)) (ec64359_2062_1_242 q p)) (ec64359_2062_1_243 q p)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- The horizontal fraction test. -/
theorem zone_ratio (hi : 1 ≤ i) (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone 1) :
    |Q 0 / P 0 - 1 / i| ≤ p.chi := by
  have hp := zone_pos_q846 hi hP
  have hp' := zone_one hi hP
  have ht : |Q 0 - P 0 / i| ≤ 2 * p.w0 := by
    have hq : |Q 0 - l.t0| ≤ p.w0 := by simpa [dev] using hQ.1.le
    have hpp : |l.t0 - P 0 / i| ≤ p.w0 := by rw [abs_sub_comm]; exact hP.1.le
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hq hpp)
  calc
    _ = |(Q 0 - P 0 / i) / P 0| := by congr 1; field_simp
    _ ≤ 2 * p.w0 := by
      rw [abs_div, abs_of_pos hp]
      exact (div_le_self (abs_nonneg _) hp').trans ht
    _ ≤ _ := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec64359_2062_1_93 q p) (ec64359_2062_1_55 q p)) (ec64359_2062_1_247 q p))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Multiply
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the sum of representatives over retained packets (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

open Params (Bin)

variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}

private theorem ec2407_2229_1_1 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec2407_2229_1_14 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_6 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec2407_2229_1_6 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec2407_2229_1_6 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec2407_2229_1_6 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_6 q p) → @LE.le Real Real.instLE (ec2407_2229_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec2407_2229_1_6 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec2407_2229_1_6 q p)

private theorem ec2407_2229_1_36 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec2407_2229_1_6 q p) ec2407_2229_1_13)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec2407_2229_1_6 q p) ec2407_2229_1_13)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec2407_2229_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_6 q p) → @LE.le Real Real.instLE (ec2407_2229_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec2407_2229_1_6 q p) ec2407_2229_1_13) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec2407_2229_1_14 q p ec2407_2229_1_13 (@Eq.refl Bool Bool.true)).2

private theorem ec2407_2229_1_55 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec2407_2229_1_41 ec2407_2229_1_16) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec2407_2229_1_16) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec2407_2229_1_16) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec2407_2229_1_41 ec2407_2229_1_16 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec2407_2229_1_98 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec2407_2229_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92

private theorem ec2407_2229_1_99 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec2407_2229_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92

private theorem ec2407_2229_1_100 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92 ec2407_2229_1_17 ec2407_2229_1_92 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92

private theorem ec2407_2229_1_103 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_44 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_77 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_44 q p) → @LT.lt Real Real.instLT (ec2407_2229_1_77 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec2407_2229_1_44 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_77 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec2407_2229_1_44 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec2407_2229_1_77 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_44 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_77 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_44 q p) → @LE.le Real Real.instLE (ec2407_2229_1_77 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec2407_2229_1_44 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_77 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec2407_2229_1_44 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec2407_2229_1_77 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_44 q p) → @LE.le Real Real.instLE (ec2407_2229_1_44 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec2407_2229_1_77 P) → @LE.le Real Real.instLE (ec2407_2229_1_77 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_44 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_77 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_44 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_77 P)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)

private theorem ec2407_2229_1_136 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92 ec2407_2229_1_3 ec2407_2229_1_30 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92 ec2407_2229_1_3 ec2407_2229_1_69 ec2407_2229_1_30 ec2407_2229_1_100

private theorem ec2407_2229_1_152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P)

private theorem ec2407_2229_1_153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec2407_2229_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P)

private theorem ec2407_2229_1_154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec2407_2229_1_52 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P)

private theorem ec2407_2229_1_155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P)

private theorem ec2407_2229_1_157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec2407_2229_1_156 q p P)

private theorem ec2407_2229_1_158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec2407_2229_1_156 q p P)

private theorem ec2407_2229_1_159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec2407_2229_1_156 q p P)

private theorem ec2407_2229_1_160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec2407_2229_1_156 q p P)

private theorem ec2407_2229_1_161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec2407_2229_1_156 q p P)

private theorem ec2407_2229_1_162 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec2407_2229_1_156 q p P)

private theorem ec2407_2229_1_163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec2407_2229_1_156 q p P)

private theorem ec2407_2229_1_164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec2407_2229_1_156 q p P)

private theorem ec2407_2229_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec2407_2229_1_156 q p P)

private theorem ec2407_2229_1_168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_51 (ec2407_2229_1_150 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_51 ec2407_2229_1_9 (ec2407_2229_1_150 q p P) (ec2407_2229_1_152 q p P)

private theorem ec2407_2229_1_169 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec2407_2229_1_69 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec2407_2229_1_17 ec2407_2229_1_92 (Nat.add ec2407_2229_1_34 ec2407_2229_1_42) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec2407_2229_1_69 (nat_lit 0) (ec2407_2229_1_21 ec2407_2229_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec2407_2229_1_101) (ec2407_2229_1_98 ec2407_2229_1_3 ec2407_2229_1_69 ec2407_2229_1_30 ec2407_2229_1_100) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec2407_2229_1_101 ec2407_2229_1_34 ec2407_2229_1_42 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec2407_2229_1_101 ec2407_2229_1_29 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec2407_2229_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec2407_2229_1_19 (nat_lit 0) ec2407_2229_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec2407_2229_1_101) (ec2407_2229_1_99 (nat_lit 1) ec2407_2229_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec2407_2229_1_136) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec2407_2229_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec2407_2229_1_19) ec2407_2229_1_69 ec2407_2229_1_26 ec2407_2229_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec2407_2229_1_101 ec2407_2229_1_19 ec2407_2229_1_24 (nat_lit 10000) (ec2407_2229_1_98 (nat_lit 1) ec2407_2229_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec2407_2229_1_136)) (ec2407_2229_1_99 ec2407_2229_1_3 ec2407_2229_1_69 ec2407_2229_1_30 ec2407_2229_1_100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec2407_2229_1_69 ec2407_2229_1_19 Bool.false (nat_lit 10000) (nat_lit 0) ec2407_2229_1_55)))

private theorem ec2407_2229_1_170 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) ↦ (ec2407_2229_1_103 q p P).1 ((ec2407_2229_1_36 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec2407_2229_1_69 (ec2407_2229_1_6 q p) ec2407_2229_1_169 (ec2407_2229_1_1 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec2407_2229_1_19 (ec2407_2229_1_77 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule this)

private theorem ec2407_2229_1_171 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_49 (ec2407_2229_1_149 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_49 ec2407_2229_1_7 (ec2407_2229_1_149 q p P) (ec2407_2229_1_168 q p P)

private theorem ec2407_2229_1_172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_46 (ec2407_2229_1_147 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_46 ec2407_2229_1_8 (ec2407_2229_1_147 q p P) (ec2407_2229_1_171 q p P)

private theorem ec2407_2229_1_173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_40 (ec2407_2229_1_144 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_40 ec2407_2229_1_10 (ec2407_2229_1_144 q p P) (ec2407_2229_1_172 q p P)

private theorem ec2407_2229_1_174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_39 (ec2407_2229_1_143 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_39 ec2407_2229_1_72 (ec2407_2229_1_143 q p P) (ec2407_2229_1_173 q p P)

private theorem ec2407_2229_1_175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P)) (ec2407_2229_1_15 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec2407_2229_1_52 ec2407_2229_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_153 q p P ec2407_2229_1_38 (ec2407_2229_1_15 q p) (ec2407_2229_1_142 q p P) (ec2407_2229_1_174 q p P)

private theorem ec2407_2229_1_176 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_38 (ec2407_2229_1_142 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_38 (ec2407_2229_1_15 q p) (ec2407_2229_1_142 q p P) (ec2407_2229_1_174 q p P)

private theorem ec2407_2229_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_35 (ec2407_2229_1_141 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_35 (ec2407_2229_1_48 q p) (ec2407_2229_1_141 q p P) (ec2407_2229_1_176 q p P)

private theorem ec2407_2229_1_178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_31 (ec2407_2229_1_135 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_31 (ec2407_2229_1_80 P) (ec2407_2229_1_135 q p P) (ec2407_2229_1_177 q p P)

private theorem ec2407_2229_1_179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_27 (ec2407_2229_1_130 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_27 (ec2407_2229_1_47 q p) (ec2407_2229_1_130 q p P) (ec2407_2229_1_178 q p P)

private theorem ec2407_2229_1_180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_23 ec2407_2229_1_93 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_23 (ec2407_2229_1_106 q p P) ec2407_2229_1_93 (ec2407_2229_1_179 q p P)

private theorem ec2407_2229_1_181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec2407_2229_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec2407_2229_1_52 ec2407_2229_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_154 q p P ec2407_2229_1_11 ec2407_2229_1_45 ec2407_2229_1_50 (ec2407_2229_1_180 q p P)

private theorem ec2407_2229_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_11 ec2407_2229_1_50 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_11 ec2407_2229_1_45 ec2407_2229_1_50 (ec2407_2229_1_180 q p P)

private theorem ec2407_2229_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) ec2407_2229_1_5 ec2407_2229_1_32 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_155 q p P ec2407_2229_1_5 ec2407_2229_1_25 ec2407_2229_1_32 (ec2407_2229_1_182 q p P)

private theorem ec2407_2229_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 79935)) ec2407_2229_1_122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_122 Bool.false (nat_lit 79935) (ec2407_2229_1_160 q p P ec2407_2229_1_10 ec2407_2229_1_72 ec2407_2229_1_85 ec2407_2229_1_84 (ec2407_2229_1_154 q p P ec2407_2229_1_40 ec2407_2229_1_10 (ec2407_2229_1_144 q p P) (ec2407_2229_1_172 q p P)) (ec2407_2229_1_153 q p P ec2407_2229_1_39 ec2407_2229_1_72 (ec2407_2229_1_143 q p P) (ec2407_2229_1_173 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec2407_2229_1_69 Bool.false (nat_lit 10000) (nat_lit 1) ec2407_2229_1_55))

private theorem ec2407_2229_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec2407_2229_1_25 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add (nat_lit 0) ec2407_2229_1_58) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_160 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec2407_2229_1_25 (nat_lit 0) ec2407_2229_1_58 (ec2407_2229_1_161 q p P) (ec2407_2229_1_153 q p P ec2407_2229_1_5 ec2407_2229_1_25 ec2407_2229_1_32 (ec2407_2229_1_182 q p P))

private theorem ec2407_2229_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add (nat_lit 0) ec2407_2229_1_58) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_185 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

private theorem ec2407_2229_1_187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) ec2407_2229_1_45 ec2407_2229_1_62 → @Eq Real ec2407_2229_1_45 ec2407_2229_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_56 ec2407_2229_1_62) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_160 q p P ec2407_2229_1_19 ec2407_2229_1_45 ec2407_2229_1_56 ec2407_2229_1_62 (ec2407_2229_1_154 q p P (nat_lit 1) ec2407_2229_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12330704)) (ec2407_2229_1_183 q p P))

private theorem ec2407_2229_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec2407_2229_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add (nat_lit 0) ec2407_2229_1_57) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_164 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec2407_2229_1_19 (nat_lit 0) ec2407_2229_1_57 (ec2407_2229_1_161 q p P) (ec2407_2229_1_153 q p P (nat_lit 1) ec2407_2229_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12330704)) (ec2407_2229_1_183 q p P))

private theorem ec2407_2229_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add (nat_lit 0) ec2407_2229_1_57) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_188 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec2407_2229_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec2407_2229_1_63) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_63 Bool.false (nat_lit 15) (ec2407_2229_1_186 q p P)

private theorem ec2407_2229_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec2407_2229_1_72 (ec2407_2229_1_15 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_81 ec2407_2229_1_78) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_162 q p P ec2407_2229_1_72 (ec2407_2229_1_15 q p) ec2407_2229_1_81 ec2407_2229_1_78 (ec2407_2229_1_154 q p P ec2407_2229_1_39 ec2407_2229_1_72 (ec2407_2229_1_143 q p P) (ec2407_2229_1_173 q p P)) (ec2407_2229_1_175 q p P)

private theorem ec2407_2229_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec2407_2229_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec2407_2229_1_18 ec2407_2229_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_125 ec2407_2229_1_86) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_160 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec2407_2229_1_18 ec2407_2229_1_7) ec2407_2229_1_10 ec2407_2229_1_125 ec2407_2229_1_86 (ec2407_2229_1_157 q p P ec2407_2229_1_18 ec2407_2229_1_7 ec2407_2229_1_90 ec2407_2229_1_89 (ec2407_2229_1_158 q p P ec2407_2229_1_8 ec2407_2229_1_88 (nat_lit 4) (ec2407_2229_1_154 q p P ec2407_2229_1_46 ec2407_2229_1_8 (ec2407_2229_1_147 q p P) (ec2407_2229_1_171 q p P))) (ec2407_2229_1_154 q p P ec2407_2229_1_49 ec2407_2229_1_7 (ec2407_2229_1_149 q p P) (ec2407_2229_1_168 q p P))) (ec2407_2229_1_153 q p P ec2407_2229_1_40 ec2407_2229_1_10 (ec2407_2229_1_144 q p P) (ec2407_2229_1_172 q p P))

private theorem ec2407_2229_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_125 ec2407_2229_1_86) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_192 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec2407_2229_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 1061649)) ec2407_2229_1_60) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_60 Bool.true (nat_lit 1061649) (ec2407_2229_1_189 q p P)

private theorem ec2407_2229_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) ec2407_2229_1_68 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_64 ec2407_2229_1_68) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_159 q p P ec2407_2229_1_64 ec2407_2229_1_68 Bool.true Bool.false (ec2407_2229_1_194 q p P)

private theorem ec2407_2229_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec2407_2229_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec2407_2229_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_67 ec2407_2229_1_96) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_162 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec2407_2229_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec2407_2229_1_9) ec2407_2229_1_67 ec2407_2229_1_96 (ec2407_2229_1_158 q p P ec2407_2229_1_45 ec2407_2229_1_61 (nat_lit 594) (ec2407_2229_1_181 q p P)) (ec2407_2229_1_165 q p P ec2407_2229_1_9 ec2407_2229_1_94 (nat_lit 256) (ec2407_2229_1_153 q p P ec2407_2229_1_51 ec2407_2229_1_9 (ec2407_2229_1_150 q p P) (ec2407_2229_1_152 q p P)))

private theorem ec2407_2229_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_67 ec2407_2229_1_96) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_196 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec2407_2229_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 79935)) ec2407_2229_1_131) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_131 Bool.false (nat_lit 79935) (ec2407_2229_1_193 q p P)

private theorem ec2407_2229_1_199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 1248)) ec2407_2229_1_120) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_120 Bool.false (nat_lit 1248) (ec2407_2229_1_197 q p P)

private theorem ec2407_2229_1_200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec2407_2229_1_8 ec2407_2229_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_61 ec2407_2229_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_160 q p P ec2407_2229_1_45 ec2407_2229_1_8 ec2407_2229_1_61 ec2407_2229_1_87 (ec2407_2229_1_181 q p P) (ec2407_2229_1_153 q p P ec2407_2229_1_46 ec2407_2229_1_8 (ec2407_2229_1_147 q p P) (ec2407_2229_1_171 q p P))

private theorem ec2407_2229_1_201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_61 ec2407_2229_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_200 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec2407_2229_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_81 ec2407_2229_1_78) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_191 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec2407_2229_1_69 (ec2407_2229_1_6 q p) (ec2407_2229_1_1 q p) ec2407_2229_1_169)

private theorem ec2407_2229_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) ec2407_2229_1_140 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_133 ec2407_2229_1_140) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_159 q p P ec2407_2229_1_133 ec2407_2229_1_140 Bool.false Bool.false (ec2407_2229_1_198 q p P)

private theorem ec2407_2229_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec2407_2229_1_48 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec2407_2229_1_15 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_75 ec2407_2229_1_82) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec2407_2229_1_156 q p P) (ec2407_2229_1_48 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec2407_2229_1_15 q p)) ec2407_2229_1_75 ec2407_2229_1_82 (ec2407_2229_1_154 q p P ec2407_2229_1_35 (ec2407_2229_1_48 q p) (ec2407_2229_1_141 q p P) (ec2407_2229_1_176 q p P)) (ec2407_2229_1_165 q p P (ec2407_2229_1_15 q p) ec2407_2229_1_78 (nat_lit 4) (ec2407_2229_1_175 q p P))

private theorem ec2407_2229_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_75 ec2407_2229_1_82) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_204 q p P (ec2407_2229_1_14 q p ec2407_2229_1_16 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec2407_2229_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 319743)) ec2407_2229_1_113) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_113 Bool.false (nat_lit 319743) (ec2407_2229_1_201 q p P)

private theorem ec2407_2229_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) ec2407_2229_1_121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_123 ec2407_2229_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_159 q p P ec2407_2229_1_123 ec2407_2229_1_121 Bool.false Bool.false (ec2407_2229_1_199 q p P)

private theorem ec2407_2229_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 79935)) ec2407_2229_1_118) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_118 Bool.false (nat_lit 79935) (ec2407_2229_1_202 q p P)

private theorem ec2407_2229_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec2407_2229_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_117 Bool.false (nat_lit 15) (ec2407_2229_1_205 q p P)

private theorem ec2407_2229_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) ec2407_2229_1_127 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_116 ec2407_2229_1_127) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_159 q p P ec2407_2229_1_116 ec2407_2229_1_127 Bool.false Bool.false (ec2407_2229_1_206 q p P)

private theorem ec2407_2229_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec2407_2229_1_47 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec2407_2229_1_15 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_83 ec2407_2229_1_70) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_160 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec2407_2229_1_15 q p)) (ec2407_2229_1_47 q p) ec2407_2229_1_83 ec2407_2229_1_70 (ec2407_2229_1_158 q p P (ec2407_2229_1_15 q p) ec2407_2229_1_79 (nat_lit 5000) (ec2407_2229_1_154 q p P ec2407_2229_1_38 (ec2407_2229_1_15 q p) (ec2407_2229_1_142 q p P) (ec2407_2229_1_174 q p P))) (ec2407_2229_1_153 q p P ec2407_2229_1_27 (ec2407_2229_1_47 q p) (ec2407_2229_1_130 q p P) (ec2407_2229_1_178 q p P))

private theorem ec2407_2229_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_83 ec2407_2229_1_70) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_211 q p P (ec2407_2229_1_36 q p).2.1

private theorem ec2407_2229_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec2407_2229_1_114) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_114 Bool.false (nat_lit 15) (ec2407_2229_1_212 q p P)

private theorem ec2407_2229_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec2407_2229_1_106 q p P) (ec2407_2229_1_48 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_65 ec2407_2229_1_76) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_164 q p P (ec2407_2229_1_106 q p P) (ec2407_2229_1_48 q p) ec2407_2229_1_65 ec2407_2229_1_76 (ec2407_2229_1_154 q p P ec2407_2229_1_23 (ec2407_2229_1_106 q p P) ec2407_2229_1_93 (ec2407_2229_1_179 q p P)) (ec2407_2229_1_153 q p P ec2407_2229_1_35 (ec2407_2229_1_48 q p) (ec2407_2229_1_141 q p P) (ec2407_2229_1_176 q p P))

private theorem ec2407_2229_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec2407_2229_1_47 q p) (ec2407_2229_1_80 P))) (Nat.add ec2407_2229_1_71 ec2407_2229_1_74) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_157 q p P (ec2407_2229_1_47 q p) (ec2407_2229_1_80 P) ec2407_2229_1_71 ec2407_2229_1_74 (ec2407_2229_1_154 q p P ec2407_2229_1_27 (ec2407_2229_1_47 q p) (ec2407_2229_1_130 q p P) (ec2407_2229_1_178 q p P)) (ec2407_2229_1_154 q p P ec2407_2229_1_31 (ec2407_2229_1_80 P) (ec2407_2229_1_135 q p P) (ec2407_2229_1_177 q p P))

private theorem ec2407_2229_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) ec2407_2229_1_124 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_115 ec2407_2229_1_124) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_159 q p P ec2407_2229_1_115 ec2407_2229_1_124 Bool.false Bool.false (ec2407_2229_1_213 q p P)

private theorem ec2407_2229_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec2407_2229_1_156 q p P) (ec2407_2229_1_106 q p P) ec2407_2229_1_66 → @Eq Real (ec2407_2229_1_106 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec2407_2229_1_47 q p) (ec2407_2229_1_80 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_110 ec2407_2229_1_66) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_160 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec2407_2229_1_47 q p) (ec2407_2229_1_80 P)) (ec2407_2229_1_106 q p P) ec2407_2229_1_110 ec2407_2229_1_66 (ec2407_2229_1_215 q p P)

private theorem ec2407_2229_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec2407_2229_1_25 (ec2407_2229_1_80 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_59 ec2407_2229_1_73) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_162 q p P ec2407_2229_1_25 (ec2407_2229_1_80 P) ec2407_2229_1_59 ec2407_2229_1_73 (ec2407_2229_1_154 q p P ec2407_2229_1_5 ec2407_2229_1_25 ec2407_2229_1_32 (ec2407_2229_1_182 q p P)) (ec2407_2229_1_153 q p P ec2407_2229_1_31 (ec2407_2229_1_80 P) (ec2407_2229_1_135 q p P) (ec2407_2229_1_177 q p P))

private theorem ec2407_2229_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_59 ec2407_2229_1_73) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) ↦ ec2407_2229_1_218 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec2407_2229_1_19 (ec2407_2229_1_77 P) this OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec2407_2229_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec2407_2229_1_108) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_108 Bool.false (nat_lit 15) (ec2407_2229_1_219 q p P this)

private theorem ec2407_2229_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) ec2407_2229_1_129 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_109 ec2407_2229_1_129) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) ↦ ec2407_2229_1_159 q p P ec2407_2229_1_109 ec2407_2229_1_129 Bool.false Bool.false (ec2407_2229_1_220 q p P this)

private theorem ec2407_2229_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec2407_2229_1_45 ec2407_2229_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_56 ec2407_2229_1_62) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_187 q p P (ec2407_2229_1_153 q p P ec2407_2229_1_11 ec2407_2229_1_45 ec2407_2229_1_50 (ec2407_2229_1_180 q p P))

private theorem ec2407_2229_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_56 ec2407_2229_1_62) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_222 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec2407_2229_1_45 ec2407_2229_1_19 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec2407_2229_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_116 ec2407_2229_1_127) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_210 q p P (ec2407_2229_1_163 q p P ec2407_2229_1_126 Bool.false (nat_lit 79935) (ec2407_2229_1_160 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec2407_2229_1_9) ec2407_2229_1_7 ec2407_2229_1_97 ec2407_2229_1_91 (ec2407_2229_1_158 q p P ec2407_2229_1_9 ec2407_2229_1_95 (nat_lit 4) (ec2407_2229_1_154 q p P ec2407_2229_1_51 ec2407_2229_1_9 (ec2407_2229_1_150 q p P) (ec2407_2229_1_152 q p P))) (ec2407_2229_1_153 q p P ec2407_2229_1_49 ec2407_2229_1_7 (ec2407_2229_1_149 q p P) (ec2407_2229_1_168 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))))

private theorem ec2407_2229_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 1061649)) ec2407_2229_1_102) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_102 Bool.false (nat_lit 1061649) (ec2407_2229_1_223 q p P)

private theorem ec2407_2229_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) ec2407_2229_1_119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_104 ec2407_2229_1_119) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_159 q p P ec2407_2229_1_104 ec2407_2229_1_119 Bool.false Bool.false (ec2407_2229_1_225 q p P)

private theorem ec2407_2229_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_64 ec2407_2229_1_68) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_195 q p P (ec2407_2229_1_190 q p P)

private theorem ec2407_2229_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec2407_2229_1_106 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec2407_2229_1_47 q p) (ec2407_2229_1_80 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_110 ec2407_2229_1_66) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_217 q p P (ec2407_2229_1_153 q p P ec2407_2229_1_23 (ec2407_2229_1_106 q p P) ec2407_2229_1_93 (ec2407_2229_1_179 q p P))

private theorem ec2407_2229_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_115 ec2407_2229_1_124) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_216 q p P (ec2407_2229_1_184 q p P)

private theorem ec2407_2229_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_110 ec2407_2229_1_66) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) ↦ ec2407_2229_1_228 q p P ((ec2407_2229_1_103 q p P).2.2.2.2.2.2.2.2.2.2.1 (ec2407_2229_1_170 q p P this))

private theorem ec2407_2229_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_123 ec2407_2229_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_207 q p P (ec2407_2229_1_208 q p P)

private theorem ec2407_2229_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.mul (Nat.succ (nat_lit 15)) ec2407_2229_1_128) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) ↦ ec2407_2229_1_163 q p P ec2407_2229_1_128 Bool.false (nat_lit 15) (ec2407_2229_1_230 q p P this)

private theorem ec2407_2229_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) ec2407_2229_1_139 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_138 ec2407_2229_1_139) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_159 q p P ec2407_2229_1_138 ec2407_2229_1_139 Bool.false Bool.false (ec2407_2229_1_231 q p P)

private theorem ec2407_2229_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_133 ec2407_2229_1_140) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_203 q p P (ec2407_2229_1_224 q p P)

private theorem ec2407_2229_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) ec2407_2229_1_148 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_146 ec2407_2229_1_148) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_159 q p P ec2407_2229_1_146 ec2407_2229_1_148 Bool.false Bool.false (ec2407_2229_1_234 q p P)

private theorem ec2407_2229_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_104 ec2407_2229_1_119) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_226 q p P (ec2407_2229_1_209 q p P)

private theorem ec2407_2229_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) ec2407_2229_1_137 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_134 ec2407_2229_1_137) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_159 q p P ec2407_2229_1_134 ec2407_2229_1_137 Bool.false Bool.false (ec2407_2229_1_236 q p P)

private theorem ec2407_2229_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_109 ec2407_2229_1_129) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) ↦ ec2407_2229_1_221 q p P this (ec2407_2229_1_232 q p P this)

private theorem ec2407_2229_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_134 ec2407_2229_1_137) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_237 q p P (ec2407_2229_1_229 q p P)

private theorem ec2407_2229_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_138 ec2407_2229_1_139) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) ↦ ec2407_2229_1_233 q p P (ec2407_2229_1_238 q p P this)

private theorem ec2407_2229_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add ec2407_2229_1_146 ec2407_2229_1_148) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) ↦ ec2407_2229_1_235 q p P (ec2407_2229_1_240 q p P this)

private theorem ec2407_2229_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec2407_2229_1_156 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_159 q p P

private theorem ec2407_2229_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P) → Not (@LE.le Real Real.instLE (ec2407_2229_1_43 q p) (ec2407_2229_1_105 q p P)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (h : Not (@LE.le Real Real.instLE (ec2407_2229_1_43 q p) (ec2407_2229_1_105 q p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P) (Nat.add ec2407_2229_1_166 ec2407_2229_1_167) (ec2407_2229_1_244 q p P ec2407_2229_1_166 ec2407_2229_1_167 Bool.true Bool.false (ec2407_2229_1_244 q p P ec2407_2229_1_132 ec2407_2229_1_145 Bool.true Bool.false (ec2407_2229_1_244 q p P ec2407_2229_1_112 ec2407_2229_1_107 Bool.true Bool.true (ec2407_2229_1_163 q p P ec2407_2229_1_111 Bool.true (nat_lit 15) (ec2407_2229_1_214 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec2407_2229_1_243 q p P) (ec2407_2229_1_242 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec2407_2229_1_242 q p) (ec2407_2229_1_243 q p P) h) (ec2407_2229_1_170 q p P this)))) (ec2407_2229_1_227 q p P)) (ec2407_2229_1_239 q p P)) (ec2407_2229_1_241 q p P this)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem off_zone (hi : 1 ≤ i) (hz : P ∈ l.zone i) (h : P ∉ b.sector) : P ∈ off b := by
  have : 1 ≤ ‖P‖ :=
    (zone_one hi hz).trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  exact ⟨h, by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec2407_2229_1_43 q p) (ec2407_2229_1_105 q p P)) (ec2407_2229_1_245 q p P this))⟩

private theorem add_routed (hi : 1 ≤ i)
    (hP : P ∈ (l.zone 1 ∩ b.sector) ∩ down p)
    (hQ : Q ∈ (l.zone i ∩ c.sector) ∩ up p) : P + Q ∈ l.routed i b c := by
  rcases hP with ⟨⟨hzP, hsP⟩, hd⟩
  rcases hQ with ⟨⟨hzQ, hsQ⟩, hu⟩
  have hz : P + Q ∈ l.zone (i + 1) := add_comm 1 i ▸ add_mem_zone le_rfl hi hzP hzQ
  have hp := zone_pos_q846 le_rfl hzP
  have hq := zone_pos_q846 hi hzQ
  have rb := Bin.reg_of_mem hsP hp (zone_slope le_rfl hzP).le
  have rc := Bin.reg_of_mem hsQ hq (zone_slope hi hzQ).le
  have hb := (rb.sector hsP).2
  have hc := (rc.sector hsQ).2
  exact ⟨hz, Bin.exists_retain (Bin.acceptX rb hb hd) (Bin.acceptY rc hc hu)
    hp hq rfl hb hc (zone_ratio (Nat.succ_pos _) hz hzP)⟩

private theorem sector_routed (h : b.Retain c w (i + 1)) :
    l.zone (i + 1) ∩ w.sector ⊆ l.routed i b c :=
  fun _ hp => ⟨hp.1, w, h, (h.regW.sector hp.2).2⟩

private theorem off_routed (h : ¬b.Retain c w (i + 1)) :
    l.routed i b c ⊆ off w := by
  rintro P ⟨hz, w', h', hs⟩
  have hi := Nat.succ_pos i
  refine off_zone hi hz fun hw => ?_
  have e : w = w' := p.fan.unique hw (h'.regW.cover (zone_pos_q846 hi hz) hs)
  exact h (e.symm ▸ h')

variable {x y : Sig n E (ZMod q)} {z : p.Bin → Sig n E (ZMod q)} {s : Finset p.Bin}

/-- Also on the routed region, retained representatives agree with the
full genuine sum. Discarded packets need no localization, only the
genuine wall and exclusion even at a common boundary. -/
private theorem sum_high
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) :
    High p (lift D (∑ w, z w) - ∑ w ∈ s, l.rep D (i + 1) (z w)) (l.routed i b c) := by
  classical
  rw [map_sum, ← Finset.sum_sdiff (Finset.subset_univ s), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  exact Deep.add
    (Deep.sum fun w h => (hw w).restrict (off_routed fun hr =>
      (Finset.mem_sdiff.mp h).2 ((hs w).mpr hr)))
    (Deep.sum fun w h => ((hz w h).rem_high l).restrict fun _ hp => zone_strip hp.1)

/-- **Filtered multiplication** (t:multiplication). -/
theorem multiply_q846_oai
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
    (hd : l.Tight 1 (l.rep D 1 x) (down p)) (hu : l.Tight i (l.rep D i y) (up p))
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) (he : ∑ w, z w = x * y) :
    l.Cong (i + 1) (∑ w ∈ s, l.rep D (i + 1) (z w)) (l.rep D 1 x * l.rep D i y) := by
  refine Tight.patch (S := l.routed i b c) ?_ ?_
    (fun _ hp => zone_paid (Nat.succ_pos _) hik hp.1) ?_
  · exact Tight.sum fun w h =>
      ((hz w h).sector_q846 l (hw w)).enlarge (sector_routed ((hs w).mp h))
  · rw [add_comm i 1]
    exact ((hx.sector_q846 l hb).inter hd).mul ((hy.sector_q846 l hc).inter hu) fun _ hp _ =>
      add_routed hy.pos hp
  · simpa only [he, sub_sub_sub_cancel_left] using
      (product_high_q846 (l := l) hik hx hy hb hc).sub (sum_high hs hz hw)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.multiply_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.multiply_q846_oai
