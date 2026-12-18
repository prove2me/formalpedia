-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Klein.Elimination.verified_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:56:29.448917+00:00
-- url     : https://prove2.me/submissions/9147cbee-5d62-4315-ba3e-713aff0fd959

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_d7.hex_21.Def_OAIQ852BL012
import Definitions.hex_2f.hex_b7.Def_OAIQ852BL013

section
-- module Solutions.OAIQ852BL.Beal_Klein_Verify
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Mat.instMonoid _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The actual certificates and their verification

-/

namespace OAI.NumberTheory.Beal.Klein.Elimination
set_option autoImplicit false

/-! Match the tree shape from the candidate sieve, so we can run the verification
via kernel reduction on subtrees. As in the sieve, use `decide +kernel` in batches. -/

private lemma node {l r u v} (h : Checked l u) (k : Checked r v) :
    Checked (.node l r) (.node u v) :=
  ⟨by simp [batch, h.ok, k.ok]⟩

private lemma sound {t : Tree (InvData ℤ)} {cs : Tree Cert} (h : batch t cs = true) :
    ∀ a, t.has a → ∃ c, verify a c = true := by
  intro a ha
  induction t generalizing cs with
  | leaf x =>
    cases cs <;> simp [batch] at h
    rw [Tree.has] at ha
    exact ⟨_, ha.symm ▸ h⟩
  | node l r ihl ihr =>
    cases cs <;> simp [batch] at h
    rw [Tree.has] at ha
    exact ha.elim (ihl h.1) (ihr h.2)

/-!
Data format: tokens (one per candidate, matching order in `Params`) encoding:

* p: good, z=(0,0,1)
* g,p,z (z a comma-separated triple): good
* o,p,n,d,r,P (P by columns): obstruction
* b,i,r,P: box
-/

set_option Elab.async false
set_option maxHeartbeats 0 in
private lemma checked : Checked candidates certificates := by
  iterate 7
    all_goals apply node
  all_goals
    constructor
    decide +kernel

theorem verified_q852_oai : Verified := sound checked.ok

end OAI.NumberTheory.Beal.Klein.Elimination
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Klein.Elimination.verified_q852_oai := @OAI.NumberTheory.Beal.Klein.Elimination.verified_q852_oai
