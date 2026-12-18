-- Prove2me | solution 1 for OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_tap_id_atom_up_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:57:53.044713+00:00
-- url     : https://prove2.me/submissions/1515fd2f-07e6-4134-8ecd-728ecec9e9da

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Tuples
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

theorem Read.cost_tap_id_atom_up_q852_oai {I : Sector} {X : Type} [Finite X] [Nonempty X]
    {h : ℝ} (hh : 0 ≤ h) :
    (tap (up h) (fun _ => id) : Read L (fun _ => Env.atom I X)).cost =
      Asymptotic.const u (I.mass * h * Real.log (Nat.card X)) := by
  simp [cost_tap_atom, Asymptotic.mk_const, hh]

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_tap_id_atom_up_q852_oai := @OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_tap_id_atom_up_q852_oai
