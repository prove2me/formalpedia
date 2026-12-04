-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.correct_transition_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:52.859772+00:00
-- url     : https://prove2.me/submissions/5f092ffa-a6f7-42fc-9504-68c684ed03ee

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedBranch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact space certificates for root constructors and branches

The cap is measured on the encoded per-register stacks, including parked data.
Inspecting and popping a constructor preserves that cap. Only the pending
return from the single-instruction pop requires an additional return address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code

namespace BoundedFits

theorem pass {env : Env} {r : Deck} {cap depth : ℕ} (hc : DeckCap cap r) :
    BoundedFits env .pass r r 1 cap depth := ⟨1, le_rfl, .pass hc⟩

theorem give (b : Bool) (r : Deck) (i : ℕ) (env : Env) {cap depth : ℕ}
    (hc : DeckCap cap (pile i (.atom b) r)) :
    BoundedFits env (Code.give i b) r (pile i (.atom b) r) 1 cap depth := by
  refine ⟨1, le_rfl, ?_⟩
  rw [letters_pile]
  apply BoundedRun.push
  simpa [DeckCap, letters_pile, Tree.spell] using hc

end BoundedFits

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoom
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-register selection in a P192 finite series

The selected rank changes the control sequence. Each step consumes and discards
one preceding tree, and the final step copies the selected tree across the
remaining suffix. The three registers and the linear clock are independent
of the rank, number of fields, and field shapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

/-- A single absolute linear clock works for the whole family of projections. -/
theorem cell_fits {K : Type} (v : K → Tree) (xs : List K) (n : ℕ) (k : K)
    (hk : xs[n]? = some k) (env : Env) (r : Deck) :
    Fits env (cellCommand n) (pile 0 (Task.forest v xs) r) (pile 0 (v k) r)
      (90 * (Task.forest v xs).count) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst a
      let tail := Task.forest v xs
      have a := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide)
        (v k) env (pile 0 tail r)
      rw [pile_comm 1 _ r 0 _ (by decide)] at a
      have b := fits_discard 0 tail env (pile 1 (v k) r)
      have c := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) (v k) env r
      apply (fits_pair (a.join (b.join c))).mono
      simp only [Task.forest_cons, Tree.count, Nat.mul_add, Nat.mul_one, tail]
      omega
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      have rem := ih xs (by simpa using hk)
      have drop := fits_discard 0 (v a) env (pile 0 (Task.forest v xs) r)
      apply (fits_pair (drop.join rem)).mono
      simp only [Task.forest_cons, Tree.count, Nat.mul_add, Nat.mul_one]
      omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomColumn
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed-register column of a serialized matrix of P192 trees -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem count_le_forest {K : Type} (v : K → Tree) {xs : List K} {k : K}
    (h : k ∈ xs) : (v k).count ≤ (Task.forest v xs).count := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [Task.forest_cons, Tree.count]
    rcases List.mem_cons.mp h with h | h
    · subst k
      omega
    · have := ih h
      omega

private theorem forest_rows {K : Type} (rows : List K) (p q : K → Tree) (op : Cmd)
    (h : ∀ k, (q k).count ≤ (p k).count)
    (hc : ∀ k env r, Fits env op (pile 0 (p k) r) (pile 0 (q k) r) (90 * (p k).count))
    (env : Env) (r : Deck) :
    Fits (rowBody op :: env) (rowBody op) (pile 0 (Task.forest p rows) r)
      (pile 0 (Task.forest q rows) r) (190 * (Task.forest p rows).count) := by
  let G := rowBody op :: env
  induction rows generalizing r with
  | nil =>
    exact (fits_bit (b := false) (c := give 0) (fits_give false ..)).mono
      (by simp [Tree.count])
  | cons x xs ih =>
    have process := hc x G (pile 0 (Task.forest p xs) r)
    have send := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 (Task.forest p xs) r)
    rw [pile_comm 1 _ _ 0 _ (by decide)] at send
    have recurse := (ih (pile 1 (q x) r)).again0
    rw [pile_comm 0 (Task.forest q xs) r 1 (q x) (by decide)] at recurse
    have back := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 (Task.forest q xs) r)
    apply (fits_pair (process.join (send.join (recurse.join (back.join (fits_pack _ _ r 0 G)))))).mono
    have := h x
    simp only [Task.forest_cons, Tree.count, Nat.mul_add, Nat.mul_one]
    omega

/-- A column projection reads the matrix once with a uniform linear clock,
irrespective of both dimensions and of the selected field. -/
theorem column_fits {K A : Type} [DecidableEq K] (columns : Series K) (rows : Series A)
    (v : A → K → Tree) (k : K) (env : Env) (r : Deck) :
    Fits env (columnCommand (columns.explore.idxOf k)) (pile 0 (stripe rows (stripe columns ∘ v)) r)
      (pile 0 (stripe rows (fun a => v a k)) r) (191 * (stripe rows (stripe columns ∘ v)).count) := by
  let p := stripe columns ∘ v
  let q := fun a => v a k
  have small (a) : (q a).count ≤ (p a).count := by
    simpa only [p, q, Function.comp_apply, stripe_simple] using count_le_forest (v a) (columns.complete k)
  have cell (a env r) : Fits env (cellCommand (columns.explore.idxOf k))
      (pile 0 (p a) r) (pile 0 (q a) r) (90 * (p a).count) := by
    simpa only [p, q, Function.comp_apply, stripe_simple] using
      cell_fits (v a) columns.explore _ k (List.getElem?_idxOf (columns.complete k)) env r
  have run := (forest_rows rows.explore p q _ small cell env r).tie
  change Fits _ _ (pile 0 (stripe rows p) _) (pile 0 (stripe rows q) _) _
  simp only [stripe_simple] at ⊢
  apply run.mono
  have h := (Task.forest p rows.explore).count_pos
  change 190 * (Task.forest p rows.explore).count + 1 ≤ 191 * (Task.forest p rows.explore).count
  omega

theorem column_bounded {K A : Type} [DecidableEq K] (columns : Series K) (rows : Series A)
    (v : A → K → Tree) (k : K) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let V := (stripe rows (stripe columns ∘ v)).count
    BoundedFits env (columnCommand (columns.explore.idxOf k)) (pile 0 (stripe rows (stripe columns ∘ v)) r)
      (pile 0 (stripe rows (fun a => v a k)) r) (191 * V) (base + 192 * V) (191 * V) := by
  have ht := column_fits columns rows v k env r
  refine BoundedFits.of_fits ht (fun i => ?_) le_rfl
  have h := hr.pile 0 (stripe rows (stripe columns ∘ v)) i
  omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomSeries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-register builder for varying finite P192 series

Register one holds a single reusable copy of the source. The program visits
the selected fields in reverse order and accumulates their forest on register
zero. Scratch storage is reused after each field; only the final result,
source and largest single-field allowance enter its space bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

variable {K : Type}

private theorem past_le (q : K → Tree) (l : List K) (past : Tree) :
    past.count ≤ (appendForest q l past).count := by
  induction l generalizing past with
  | nil => rfl
  | cons a l ih =>
    have h := ih (.fork (q a) past)
    change _ ≤ (appendForest q l (.fork (q a) past)).count
    simp only [Tree.count] at h
    omega

private theorem append_reverse (q : K → Tree) (l : List K) :
    appendForest q l.reverse (.atom false) = Task.forest q l := by
  simp only [appendForest, List.foldl_reverse, Task.forest]

private theorem build_bounded
    (op : K → Cmd) (v : Tree) (q : K → Tree) (t : K → ℕ) (S D : ℕ) (env : Env)
    (child : ∀ a r base, DeckCap base r →
      BoundedFits env (op a) (pile 0 v r) (pile 0 (q a) r) (t a) (base + S) D)
    (l : List K) (past : Tree) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (build op l) (pile 1 v (pile 0 past r))
      (pile 1 v (pile 0 (appendForest q l past) r))
      (costSum (fun a => 45 * v.count + t a + 7) l + 1)
      (base + 60 * v.count + (appendForest q l past).count + S + 5) (60 * v.count + D + 5) := by
  induction l generalizing past with
  | nil =>
    have h := (hr.pile 0 past).pile 1 v
    exact BoundedFits.pass (r := pile 1 v (pile 0 past r)) (fun i => by
      have := h i
      change _ ≤ base + 60 * v.count + past.count + S + 5
      omega)
  | cons a l ih =>
    let next := Tree.fork (q a) past
    let final := appendForest q l next
    let cap := base + 60 * v.count + final.count + S + 5
    let depth := 60 * v.count + D + 5
    have big := past_le q l next
    change (q a).count + past.count + 1 ≤ final.count at big
    have copy := fits_clone (i := 1) (j := 0) (u := 2) (by decide) (by decide) (by decide)
      v env (pile 0 past r)
    have hc := BoundedFits.of_fits copy (cap := cap) (depth := depth - 3)
      (fun i => by have := (hr.pile 0 past |>.pile 1 v) i; dsimp [cap]; omega)
      (by dsimp [depth]; omega)
    rw [pile_comm 1 v _ 0 v (by decide), pile_comm 1 v r 0 past (by decide)] at hc
    have hchild := (child a _ _ ((hr.pile 1 v).pile 0 past)).mono le_rfl
      (show base + v.count + past.count + S ≤ cap by dsimp [cap]; omega)
      (show D ≤ depth - 3 by dsimp [depth]; omega)
    have pk := fits_pack (q a) past (pile 1 v r) 0 env
    have hp := BoundedFits.of_fits pk (cap := cap) (depth := depth - 2)
      (fun i => by have := ((hr.pile 1 v |>.pile 0 past).pile 0 (q a)) i; dsimp [cap]; omega)
      (by dsimp [depth]; omega)
    have inner := hc.join (hchild.join hp (by dsimp [depth]; omega)) (by dsimp [depth]; omega)
    have tail := ih next
    rw [pile_comm 1 v r 0 next (by decide)] at tail
    -- The height and contents of the reusable input bank are identical at the join.
    rw [pile_comm 1 v r 0 past (by decide)]
    apply (inner.join tail (by dsimp [depth]; omega)).mono
    · simp only [costSum_cons]
      omega
    · rfl
    · rfl

/-- The input is parked only once. The register count and the space overhead
are uniform in the number of compiled fields. -/
theorem series_bounded_at (op : K → Cmd) (v : Tree) (q : K → Tree) (t : K → ℕ) (S D : ℕ) (env : Env)
    (child : ∀ a r base, DeckCap base r →
      BoundedFits env (op a) (pile 0 v r) (pile 0 (q a) r) (t a) (base + S) D)
    (l : List K) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (seriesCommand op l) (pile 0 v r) (pile 0 (Task.forest q l) r)
      (seriesClock v.count t l) (base + 60 * v.count + (Task.forest q l).count + S + 10)
      (60 * v.count + D + 10) := by
  let out := Task.forest q l
  let cap := base + 60 * v.count + out.count + S + 10
  let depth := 60 * v.count + D + 10
  have mv := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide) v env r
  have hm := BoundedFits.of_fits mv (cap := cap) (depth := depth - 1)
    (fun i => by have := hr.pile 0 v i; dsimp [cap]; omega) (by dsimp [depth]; omega)
  have one := fits_give false (pile 1 v r) 0 env
  have hg := BoundedFits.of_fits one (cap := cap) (depth := depth - 1)
    (fun i => by have := hr.pile 1 v i; dsimp [cap]; omega) (by dsimp [depth]; omega)
  have hb := build_bounded op v q t S D env child l.reverse (.atom false) r base hr
  rw [append_reverse, pile_comm 1 v r 0 (.atom false) (by decide)] at hb
  have hb' := hb.mono le_rfl (show _ ≤ cap by dsimp [cap, out]; omega)
    (show _ ≤ depth - 1 by dsimp [depth]; omega)
  have clean := fits_discard 1 v env (pile 0 out r)
  have hd := BoundedFits.of_fits clean (cap := cap) (depth := depth)
    (fun i => by have := ((hr.pile 0 out).pile 1 v) i; dsimp [cap]; omega) (by dsimp [depth]; omega)
  apply (hm.join (hg.join (hb'.join hd (by dsimp [depth]; omega)) (by dsimp [depth]; omega))
    (by dsimp [depth]; omega)).mono _ le_rfl le_rfl
  simp only [seriesClock, costSum, List.map_reverse, List.sum_reverse]
  omega

theorem series_bounded (op : K → Cmd) (v : Tree) (q : K → Tree) (t : K → ℕ) (S : ℕ)
    (child : ∀ a env r base, DeckCap base r →
      BoundedFits env (op a) (pile 0 v r) (pile 0 (q a) r) (t a) (base + S) S)
    (l : List K) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (seriesCommand op l) (pile 0 v r) (pile 0 (Task.forest q l) r)
      (seriesClock v.count t l) (base + 60 * v.count + (Task.forest q l).count + S + 10)
      (60 * v.count + S + 10) :=
  series_bounded_at op v q t S S env (fun a => child a env) l r base hr

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the numbered source rows of an interchange route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters

variable {M : Type}

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

private theorem build_map {A B : Type} (c : B → Cmd) (f : A → B) (xs : List A) :
    build c (xs.map f) = build (c ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,build,Function.comp_apply,ih]

theorem series_map {A B : Type} (c : B → Cmd) (f : A → B) (xs : List A) :
    seriesCommand c (xs.map f) = seriesCommand (c ∘ f) xs := by
  simp only [seriesCommand,← List.map_reverse,build_map]

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal truth tables for an interchange bank instruction

The bank order, alphabet and table operation are inputs to the compiler. An
entry is a pair of raw P192 forests in the specified input and output orders.
The code reads the same literal table that is generated by enumerating all
input tuples. This includes nullary tables and empty output banks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

theorem word_mem {A : Type*} (alphabet : List A) (w : List A) (h : ∀ a ∈ w, a ∈ alphabet) :
    w ∈ words alphabet w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    exact List.mem_flatMap.mpr ⟨a,h _ List.mem_cons_self,
      List.mem_map.mpr ⟨w,ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),rfl⟩⟩

private theorem forest_inj {A : Type*} {enc : A → Tree} (h : Function.Injective enc) :
    Function.Injective (Task.forest enc) := by
  intro x
  induction x with
  | nil =>
    intro y e
    cases y with
    | nil => rfl
    | cons => contradiction
  | cons a w ih =>
    intro y e
    cases y with
    | nil => contradiction
    | cons b z =>
      exact congrArg₂ List.cons (h (Tree.fork.inj e).1) (ih (Tree.fork.inj e).2)

private theorem first_result {A : Type*} {enc : A → Tree} (h : Function.Injective enc)
    (out : List A → Tree) {w : List A} (t : List (List A)) (hw : w ∈ t) :
    RegisterLookup.read (t.map fun v => (Task.forest enc v,out v)) (Task.forest enc w) = out w := by
  induction t with
  | nil => cases hw
  | cons v t ih =>
    simp only [List.map_cons,RegisterLookup.read]
    by_cases he : v = w
    · simp [he]
    · rw [ite_eq_right ((forest_inj h).ne he)]
      exact ih ((List.mem_cons.mp hw).resolve_left (Ne.symm he))

theorem literal_correct {A : Type*} (alphabet : List A) (arity : ℕ) (enc : A → Tree)
    (henc : Function.Injective enc) (result : List A → Tree) (w : List A)
    (len : w.length = arity) (hw : ∀ a ∈ w, a ∈ alphabet) :
    RegisterLookup.read (literal alphabet arity enc result) (Task.forest enc w) = result w ∧
    (Task.forest enc w,result w) ∈ literal alphabet arity enc result := by
  have hm : w ∈ words alphabet arity := len ▸ word_mem alphabet w hw
  exact ⟨first_result henc result _ hm, List.mem_map.mpr ⟨w,hm,rfl⟩⟩

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating linear bank tables over a variable finite residue ring

The generator takes a modulus, an input arity and a matrix of natural numbers.
The resulting list of pairs is primitive recursive in all three arguments.
Physical letters are P192 tally trees; their entire truth table is generated from
the numerical matrix. Rectangular matrices and arity zero are included.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code

variable {X : Type*} [Primcodable X]

theorem numeral_injective : Function.Injective numeral := by
  intro i j h
  have e := congrArg Tree.count h
  change size (tally i) = size (tally j) at e
  simpa [size_tally,tally] using e

private theorem dot_sum (c w : List ℕ) (n : ℕ) :
    dot c w n = ∑ i ∈ Finset.range n, c.getD i 0 * w.getD i 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp [dot, ih, Finset.sum_range_succ]

private theorem get_residues {p n : ℕ} (v : Fin n → ZMod p) (i : Fin n) :
    (residues v).getD i.val 0 = (v i).val := by
  simp [List.getD, residues]

theorem dot_mod {p n : ℕ} [NeZero p] (c w : Fin n → ZMod p) :
    dot (residues c) (residues w) n % p = (∑ i, c i * w i).val := by
  have hc : (dot (residues c) (residues w) n : ZMod p) = ∑ i, c i * w i := by
    rw [dot_sum, ← Fin.sum_univ_eq_sum_range]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [get_residues, get_residues, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hc

/-- The literal table used on tape realizes multiplication by the requested
matrix over the actual residue ring. -/
theorem matrixTable_correct {p m n : ℕ} [NeZero p]
    (M : Matrix (Fin m) (Fin n) (ZMod p)) (x : Fin n → ZMod p) :
    let t := matrixTable p n (List.ofFn fun i => residues (M i))
    let u := numeralWord (residues x)
    let v := numeralWord (residues (M.mulVec x))
    RegisterLookup.read t u = v ∧ (u,v) ∈ t := by
  have hw (a : ℕ) (h : a ∈ residues x) : a ∈ List.range p := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact List.mem_range.mpr (ZMod.val_lt _)
  have h := literal_correct (List.range p) n numeral numeral_injective
    (fun w => numeralWord ((List.ofFn fun i => residues (M i)).map fun c => dot c w n % p))
    (residues x) (by simp [residues]) hw
  simp only [List.map_ofFn,Function.comp_def,dot_mod] at h
  simpa only [matrixTable,matrixRows,List.map_map,literal,Function.comp_def,
    List.map_ofFn,residues,Matrix.mulVec,dotProduct,numeralWord] using h

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableSeries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Adopt.tab_one _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix table rows in native interchange serialization order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

variable {K L : Type} {p : ℕ}

private theorem tab_ofFn {A B : Type} (s : Series A) (f : A → B) :
    List.ofFn (fun i => f (s.follow i)) = s.tab f := by
  apply List.ext_getElem (by simp)
  intro k hk hk'
  simp [Series.tab,Series.follow]
  rfl

private theorem ordered_mulVec [Fintype K] (input : Series K) (output : Series L)
    (M : Matrix L K (ZMod p)) (x : K → ZMod p) (i : Fin output.count) :
    Matrix.mulVec (fun i j => M (output.follow i) (input.follow j)) (x ∘ input.follow) i =
      M.mulVec x (output.follow i) := by
  change (∑ j, M (output.follow i) (input.follow j) * x (input.follow j)) =
    ∑ j, M (output.follow i) j * x j
  exact input.index.symm.sum_comp (fun j => M (output.follow i) j * x j)

/-- A generated numeric matrix table acts on the native P192 stripe for each
enumerated ground ring row, including non-canonical row orders. -/
theorem ordered_correct [NeZero p] [Fintype K] (input : Series K) (output : Series L)
    (M : Matrix L K (ZMod p)) (x : K → ZMod p) :
    let t := matrixTable p input.count (orderedCoefficients input output M)
    let u := stripe input (fun j => numeral (x j).val)
    let v := stripe output (fun i => numeral (M.mulVec x i).val)
    RegisterLookup.read t u = v ∧ (u,v) ∈ t := by
  let M' : Matrix (Fin output.count) (Fin input.count) (ZMod p) :=
    fun i j => M (output.follow i) (input.follow j)
  have H := matrixTable_correct M' (x ∘ input.follow)
  have em : (List.ofFn fun i => residues (M' i)) = orderedCoefficients input output M := by
    calc
      _ = List.ofFn (fun i => input.tab (fun j => (M (output.follow i) j).val)) :=
        congrArg (fun f => List.ofFn f) (funext fun i => tab_ofFn input (fun j => (M (output.follow i) j).val))
      _ = _ := tab_ofFn output (fun i => input.tab fun j => (M i j).val)
  have word {S : Type} (order : Series S) (v : S → ZMod p) :
      numeralWord (residues (v ∘ order.follow)) = stripe order (fun j => numeral (v j).val) := by
    simp only [numeralWord,residues,Function.comp_apply]
    rw [tab_ofFn order (fun j => (v j).val)]
    simp only [Series.tab,Task.forest_map,stripe_simple]
  have ei := word input x
  have hfun : M'.mulVec (x ∘ input.follow) = (M.mulVec x) ∘ output.follow :=
    funext (ordered_mulVec input output M x)
  have eo := word output (M.mulVec x)
  rw [← hfun] at eo
  dsimp only at H
  rw [em,ei,eo] at H
  exact H

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective two-register lookup over finite tree spelling tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTable
open IntegerMultiplication Code CommonRegisters GeneratorSyntax

private theorem test_run (env : Env) (w : Word) (r : Reg Ltr) :
    ∃ t ≤ 8*w.length+1, Prog.Run env (testWord w) r t
      (mark r ((w.map symbol).isPrefixOf (r 0))) := by
  induction w generalizing r with
  | nil => exact ⟨1,by simp,.push⟩
  | cons a w ih =>
    let z := symbol a
    change ∃ t ≤ _, Prog.Run env (testStep z (testWord w)) _ t _
    by_cases e : (r 0).head? = some z
    · obtain ⟨tail,tail_eq⟩ := List.head?_eq_some_iff.mp e
      let rr := setTape r 0 tail
      obtain ⟨t,ht,h⟩ := ih rr
      let b := (w.map symbol).isPrefixOf tail
      change Prog.Run env (testWord w) rr t (mark rr b) at h
      have pop : Prog.Run env (.pop 0) r 1 rr := by
        simpa only [rr, tail_eq, List.tail_cons] using (Prog.Run.pop (Γ := env) (i := 0) (r := r))
      have push : Prog.Run env (.push 0 z) (mark rr b) 1 (mark r b) := by
        convert (Prog.Run.push (Γ := env) (i := 0) (x := z) (r := mark rr b)) using 1
        all_goals try with_reducible_and_instances rfl
        funext j
        by_cases h₀ : j = 0 <;> by_cases h₁ : j = 1 <;> simp_all [mark,rr,setTape,b]
      have done := pop.join (h.join push)
      refine ⟨1+(1+1+1+(1+t+1+1)),by simp at ht ⊢; omega,?_⟩
      unfold testStep
      apply Prog.Run.look
      simpa [e,tail_eq,b,z, List.isPrefixOf] using done
    · have bad : ((a::w).map symbol).isPrefixOf (r 0) = false := by
        cases he : r 0 with
        | nil => rfl
        | cons v vs =>
          have hv : v ≠ symbol a := by simpa [he,z] using e
          simp [List.isPrefixOf,hv.symm]
      refine ⟨2,by simp; omega,?_⟩
      rw [bad]
      unfold testStep
      apply Prog.Run.look (n := 1)
      simpa [e,give,mark,setTape] using (Prog.Run.push (Γ := env) (i := 1) (x := Ltr.bit false) (r := r))

private theorem literal_run (env : Env) (w : Word) (r : Reg Ltr) :
    Prog.Run env (literal w) r (3*w.length+1) (setTape r 0 (w.map symbol ++ r 0)) := by
  induction w with
  | nil => simpa [literal,setTape] using (Prog.Run.pass (Γ := env) (r := r) (A := Ltr))
  | cons a w ih =>
    let rr := setTape r 0 (w.map symbol ++ r 0)
    have h := ih.join (Prog.Run.push (Γ := env) (i := 0) (x := symbol a) (r := rr))
    convert h using 1
    · rfl
    · rw [List.length_cons]; omega
    · simp [rr,setTape]

private theorem spell_unique (x y : Tree) (r s : List Ltr) (e : x.spell++r = y.spell++s) :
    x=y ∧ r=s := by
  induction x generalizing y r s with
  | atom b =>
    cases y <;> simp_all [Tree.spell]
  | fork x₁ x₂ h₁ h₂ =>
    cases y with
    | atom b => simp [Tree.spell] at e
    | fork y₁ y₂ =>
      simp only [Tree.spell,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at e
      obtain ⟨rfl,he⟩ := h₁ _ _ _ e
      obtain ⟨rfl,rfl⟩ := h₂ _ _ _ he
      exact ⟨rfl,rfl⟩

private theorem match_tree (u x : Tree) (rest : List Ltr) :
    u.spell.isPrefixOf (x.spell++rest) = decide (u=x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.isPrefixOf_iff_prefix,decide_eq_true_eq]
  exact ⟨fun ⟨t,ht⟩ => (spell_unique u x t rest ht).1,fun h => h ▸ ⟨rest,rfl⟩⟩

private theorem compare (env : Env) (u x : Tree) (r : Deck) :
    Fits env (testWord (u.spell.map ltr)) (pile 0 x r)
      (pile 1 (.atom (decide (u=x))) (pile 0 x r)) (8*u.count+1) := by
  obtain ⟨t,ht,h⟩ := test_run env (u.spell.map ltr) (letters (pile 0 x r))
  refine ⟨t,by simpa using ht,?_⟩
  simpa [letters_pile,mark,setTape,List.map_map,Function.comp_def,match_tree,Tree.spell] using h

private theorem write (env : Env) (v : Tree) (r : Deck) :
    Fits env (literal (v.spell.map ltr)) r (pile 0 v r) (3*v.count+1) := by
  refine ⟨3*v.count+1,le_rfl,?_⟩
  simpa [letters_pile,setTape,List.map_map,Function.comp_def] using
    literal_run env (v.spell.map ltr) (letters r)

/-- Every input, including one outside the finite table, preserves all parked data. -/
theorem run (t : List (Tree × Tree)) (x : Tree) (env : Env) (r : Deck) :
    Fits env (command t) (pile 0 x r) (pile 0 (result t x) r) (cost t) := by
  induction t with
  | nil => exact Fits.pass _
  | cons v t ih =>
    rcases v with ⟨u,v⟩
    let choose (b : Bool) : Cmd := bif b then (Code.discard 0).join (literal (v.spell.map ltr))
      else command t
    change Fits env ((testWord (u.spell.map ltr)).join (splitRoot 1 choose .pass))
      (pile 0 x r) (pile 0 (if u=x then v else result t x) r)
      (50*(u.count+v.count+1)+cost t)
    have cmp := compare env u x r
    by_cases e : u=x
    · subst u
      have ok := (fits_discard 0 x env r).join (write env v r)
      have branch := fits_bit (i := 1) (c := choose) (d := .pass) (b := true)
        (show Fits env (choose true) _ _ _ from ok)
      simp only [decide_true] at cmp
      simp only [ite_true, if_true,eq_self] at *
      exact (cmp.join branch).mono (by omega)
    · have branch := fits_bit (i := 1) (c := choose) (d := .pass) (b := false)
        (show Fits env (choose false) _ _ _ from ih)
      simp only [decide_eq_false e] at cmp
      rw [ite_eq_right e]
      exact (cmp.join branch).mono (by omega)

/-- The contract for any key occurring in the table, using the same selection
convention as the single-register lookup. -/
theorem run_lookup (t : List (Tree × Tree)) (x y : Tree) (hmem : (x,y) ∈ t)
    (hread : RegisterLookup.read t x = y) (env : Env) (r : Deck) :
    Fits env (command t) (pile 0 x r) (pile 0 y r) (cost t) := by
  have agrees : ∀ t : List (Tree × Tree), (x,y) ∈ t → result t x = RegisterLookup.read t x := by
    intro t
    induction t with
    | nil => simp
    | cons uv t ih =>
      rcases uv with ⟨u,v⟩
      intro h
      by_cases e : u=x
      · simp [e,result,RegisterLookup.read]
      · have tail : (x,y) ∈ t := (List.mem_cons.mp h).resolve_left (fun he => e (congrArg Prod.fst he).symm)
        simp [e,result,RegisterLookup.read,ih tail]
  simpa only [agrees t hmem,hread] using run t x env r

end RegisterTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableTagged
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A sign-indexed matrix lookup in one effective two-register command

A tagged bank word is a pair of its sign code and its complete input stripe.
The command contains a table for each possible sign pattern. It accepts each
physical word in the corresponding correction row, independent of all other
payload positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax

private theorem read_other (x a b : Tree) (e : a ≠ b) (t s : List (Tree × Tree)) :
    RegisterLookup.read (tagRows a t ++ s) (.fork b x) = RegisterLookup.read s (.fork b x) := by
  induction t with
  | nil => rfl
  | cons kv t ih =>
    simp only [tagRows,List.map_cons,List.cons_append,RegisterLookup.read,Tree.fork.injEq,e,
      false_and,ite_false, if_false]
    exact ih

private theorem read_same (x y a : Tree) (t s : List (Tree × Tree)) (hm : (x,y) ∈ t) :
    RegisterLookup.read (tagRows a t ++ s) (.fork a x) = RegisterLookup.read t x := by
  induction t with
  | nil => cases hm
  | cons kv t ih =>
    simp only [tagRows,List.map_cons,List.cons_append,RegisterLookup.read,Tree.fork.injEq,
      true_and]
    by_cases e : kv.1 = x
    · simp [e]
    · simp only [e,ite_false, if_false]
      apply ih
      exact (List.mem_cons.mp hm).resolve_left (fun h => e (congrArg Prod.fst h).symm)

theorem tagged_correct {A : Type} (tags : List A) (enc : A → Tree) (he : Function.Injective enc)
    (t : A → List (Tree × Tree)) (a : A) (x y : Tree) (ha : a ∈ tags)
    (h : RegisterLookup.read (t a) x = y ∧ (x,y) ∈ t a) :
    RegisterLookup.read (tagged tags enc t) (.fork (enc a) x) = y ∧
      (.fork (enc a) x,y) ∈ tagged tags enc t := by
  refine ⟨?_, List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨(x,y),h.2,rfl⟩⟩⟩
  induction tags with
  | nil => cases ha
  | cons b l ih =>
    change RegisterLookup.read (tagRows (enc b) (t b) ++ tagged l enc t) _ = _
    by_cases e : a = b
    · subst b
      exact (read_same x y (enc a) (t a) _ h.2).trans h.1
    · rw [read_other x _ _ (he.ne (Ne.symm e))]
      exact ih ((List.mem_cons.mp ha).resolve_left e)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableCorrection
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.NumericMinor.instDecidableLaws _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Adopt.tab_one _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.act_add _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.act_neg _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.act_scale _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete two-output correction on independent packed labels

The raw instruction reads both correction inputs per packed label and computes
both outputs in one physical lookup. Each coordinate is (input/output bit,
label, check row). The slot field above the row bank is the current sign mask.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax

theorem correctionMatrix_mulVec {R D : Type} [Semiring R] [Fintype D] [DecidableEq D] {s : ℕ}
    (M : Bool → Bool → Matrix (Fin s) (Fin s) R) (x : CheckRole D s → R) (u : CheckRole D s) :
    (correctionMatrix M).mulVec x u =
      (M u.1 false).mulVec (fun j => x (false,u.2.1,j)) u.2.2 +
      (M u.1 true).mulVec (fun j => x (true,u.2.1,j)) u.2.2 := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,correctionMatrix,ite_mul,
    Finset.sum_ite_irrel,add_comm]

variable {p s w m : ℕ} {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] in
theorem checkRows_ordered (η : Fin m → Bool) (t : Raw.Tape) (oi ii : Series (CheckRole D s))
    (lane : D → ℕ) (inj : Function.Injective lane) :
    checkRows p s m (Raw.mask η).val t (oi.tab (checkIndex lane)) (ii.tab (checkIndex lane)) =
      orderedCoefficients ii oi (correctionMatrix ((Raw.decode p w s m t).correct η)) := by
  simp only [checkRows,Series.tab,List.map_map,orderedCoefficients,Function.comp_def]
  apply congrArg (fun f => List.map f oi.explore)
  funext u
  apply congrArg (fun f => List.map f ii.explore)
  funext v
  by_cases he : u.2.1 = v.2.1 <;>
    simp [checkIndex,checkEntry,correctSlot,inj.eq_iff,correctionMatrix,he,Raw.decode,Raw.interpret]

theorem checkTable_correct (η : Fin m → Bool) (t : Raw.Tape) (oi ii : Series (CheckRole D s))
    (lane : D → ℕ) (inj : Function.Injective lane) (x : CheckRole D s → ZMod (p+1)) :
    let T := checkTable p s m t (oi.tab (checkIndex lane)) (ii.tab (checkIndex lane))
    let M := (Raw.decode p w s m t).correct η
    let u := Tree.fork (numeral (Raw.mask η).val) (stripe ii (fun i => numeral (x i).val))
    let y := stripe oi (fun i => numeral
      (((M i.1 false).mulVec (fun j => x (false,i.2.1,j)) i.2.2 +
        (M i.1 true).mulVec (fun j => x (true,i.2.1,j)) i.2.2).val))
    RegisterLookup.read T u = y ∧ (u,y) ∈ T := by
  let M := (Raw.decode p w s m t).correct η
  apply tagged_correct _ numeral numeral_injective _ (Raw.mask η).val _ _ (List.mem_range.mpr (Raw.mask η).isLt)
  rw [checkRows_ordered (w := w) η t oi ii lane inj,Series.card]
  simpa only [correctionMatrix_mulVec] using ordered_correct ii oi (correctionMatrix M) x

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomMap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register-preserving traversal of a P192 forest

Each application of the row command runs above the unconsumed input. The
traversal parks the resulting row on register one and restores it in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code
open CommonRegisters Space

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (rowBody)

private theorem row_fits {K : Type*} (rows : List K) (p q : K → Tree) (op : Cmd) (t : K → ℕ)
    (hc : ∀ k env r, Fits env op (pile 0 (p k) r) (pile 0 (q k) r) (t k))
    (env : Env) (r : Deck) :
    Fits (rowBody op :: env) (rowBody op) (pile 0 (Task.forest p rows) r)
      (pile 0 (Task.forest q rows) r) (costSum t rows + 100 * (Task.forest q rows).count) := by
  let G := rowBody op :: env
  induction rows generalizing r with
  | nil =>
    exact (fits_bit (b := false) (c := give 0) (fits_give false ..)).mono (by simp [Tree.count])
  | cons x xs ih =>
    have head := hc x G (pile 0 (Task.forest p xs) r)
    have park := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 (Task.forest p xs) r)
    rw [pile_comm 1 _ _ 0 _ (by decide)] at park
    have tail := (ih (pile 1 (q x) r)).again0
    rw [pile_comm 0 (Task.forest q xs) r 1 (q x) (by decide)] at tail
    have restore := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 (Task.forest q xs) r)
    apply (fits_pair (head.join (park.join (tail.join (restore.join (fits_pack _ _ r 0 G)))))).mono
    simp only [costSum_cons, Task.forest_cons, Tree.count, Nat.mul_add, Nat.mul_one]
    omega

/-- The calls add their own clocks. Parking and rebuilding the forest costs
a linear function of the output volume. -/
theorem map_fits {K : Type*} (rows : List K) (p q : K → Tree) (op : Cmd) (t : K → ℕ)
    (hc : ∀ k env r, Fits env op (pile 0 (p k) r) (pile 0 (q k) r) (t k))
    (env : Env) (r : Deck) :
    Fits env (mapCommand op) (pile 0 (Task.forest p rows) r) (pile 0 (Task.forest q rows) r)
      (costSum t rows + 100 * (Task.forest q rows).count + 10) :=
  (row_fits rows p q op t hc env r).tie.mono (by omega)


private theorem row_bounded {K : Type*} (rows : List K) (p q : K → Tree) (op : Cmd) (t : K → ℕ)
    (S : ℕ) (hc : ∀ k env r base, DeckCap base r →
      BoundedFits env op (pile 0 (p k) r) (pile 0 (q k) r) (t k) (base + S) S)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let depth := mapSpace S (Task.forest p rows) (Task.forest q rows)
    BoundedFits (rowBody op :: env) (rowBody op) (pile 0 (Task.forest p rows) r)
      (pile 0 (Task.forest q rows) r) (costSum t rows + 100 * (Task.forest q rows).count)
      (base + depth) depth := by
  let G := rowBody op :: env
  induction rows generalizing r base with
  | nil =>
    let depth := mapSpace S (.atom false) (.atom false)
    have cap : DeckCap (base + depth) (pile 0 (.atom false) r) :=
      (hr.pile 0 _).mono (by simp [depth, mapSpace, Tree.count])
    have write := BoundedFits.give false r 0 G (depth := depth) cap
    exact (BoundedFits.bit (b := false) (c := give 0) write cap
      (by simp [depth, mapSpace, Tree.count])).mono (by simp [Tree.count]) le_rfl le_rfl
  | cons x xs ih =>
    let tailIn := Task.forest p xs
    let tailOut := Task.forest q xs
    let parentIn := Tree.fork (p x) tailIn
    let parentOut := Tree.fork (q x) tailOut
    let depth := mapSpace S parentIn parentOut
    let cap := base + depth
    have amount : depth = S + 50 * ((p x).count + tailIn.count + 1 +
        ((q x).count + tailOut.count + 1)) := rfl
    have one : 1 ≤ depth := by omega
    have room : depth - 1 + 1 ≤ depth := by omega
    have hi : DeckCap cap (pile 0 parentIn r) := (hr.pile 0 _).mono (by
      dsimp only [cap, parentIn, Tree.count]
      omega)
    have ho : DeckCap cap (pile 0 parentOut r) := (hr.pile 0 _).mono (by
      dsimp only [cap, parentOut, Tree.count]
      omega)
    have head := (hc x G (pile 0 tailIn r) _ (hr.pile 0 _)).mono le_rfl
      (show base + tailIn.count + S ≤ cap by dsimp only [cap]; omega)
      (show S ≤ depth - 1 by omega)
    have park := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 tailIn r)
    have store := BoundedFits.of_fits park (cap := cap) (depth := depth - 1)
      (fun i => by have := ((hr.pile 0 tailIn).pile 0 (q x)) i; dsimp only [cap]; omega)
      (by omega)
    rw [pile_comm 1 _ _ 0 _ (by decide)] at store
    have tail := (ih (pile 1 (q x) r) _ (hr.pile 1 _)).again0
    have tailCap : base + (q x).count + mapSpace S tailIn tailOut ≤ cap := by
      dsimp only [cap, mapSpace]; omega
    have tailDepth : mapSpace S tailIn tailOut ≤ depth - 1 := by
      dsimp only [mapSpace]; omega
    have remaining := tail.mono le_rfl tailCap tailDepth
    rw [pile_comm 0 (Task.forest q xs) r 1 (q x) (by decide)] at remaining
    have restore := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
      (q x) G (pile 0 tailOut r)
    have back := BoundedFits.of_fits restore (cap := cap) (depth := depth - 1)
      (fun i => by have := ((hr.pile 0 tailOut).pile 1 (q x)) i; dsimp only [cap]; omega)
      (by omega)
    have pack := BoundedFits.pack (q x) tailOut r 0 G (depth := depth) ho
    have whole := head.join (store.join (remaining.join (back.join pack room) room) room) room
    apply (BoundedFits.pair whole hi one).mono _ le_rfl le_rfl
    simp only [costSum_cons, Task.forest_cons, Tree.count, Nat.mul_add, Nat.mul_one]
    omega

/-- Space for the forest and the largest row call suffices, even for a leaf
whose clock exceeds its space bound. -/
theorem map_bounded {K : Type*} (rows : List K) (p q : K → Tree) (op : Cmd) (t : K → ℕ)
    (S : ℕ) (hc : ∀ k env r base, DeckCap base r →
      BoundedFits env op (pile 0 (p k) r) (pile 0 (q k) r) (t k) (base + S) S)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let depth := mapSpace S (Task.forest p rows) (Task.forest q rows)
    BoundedFits env (mapCommand op) (pile 0 (Task.forest p rows) r) (pile 0 (Task.forest q rows) r)
      (costSum t rows + 100 * (Task.forest q rows).count + 10) (base + depth) depth :=
  (row_bounded rows p q op t S hc env r base hr).tie.mono (by omega) le_rfl le_rfl


end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomTranspose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A three-register compiler for P192's narrow transpose

The finite number of fields determines the compiled sequence of scans. The
record dimension is a runtime input. The live data bound contains a single
input matrix, a single output matrix, and fixed multiples of one scan's
working volume. No charge for the number of scans enters the space bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

private theorem sum_add {K : Type} (a b : K → ℕ) (l : List K) :
    costSum (fun k => a k + b k) l = costSum a l + costSum b l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [costSum_cons, ih]; omega

private theorem sum_const_p1 {K : Type} (a : ℕ) (l : List K) :
    costSum (fun _ => a) l = l.length * a := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_swap {K A : Type} (f : A → K → ℕ) (rows : List A) (cols : List K) :
    costSum (fun a => costSum (f a) cols) rows =
      costSum (fun k => costSum (fun a => f a k) rows) cols := by
  induction rows with
  | nil => simp only [costSum_nil, sum_const_p1, Nat.mul_zero]
  | cons a rows ih =>
    simp only [costSum_cons]
    rw [sum_add, ih]

private theorem sum_forest {K A : Type} (v : A → K → Tree) (rows : List A) (cols : List K) :
    costSum (fun a => (Task.forest (v a) cols).count) rows =
      rows.length * (cols.length + 1) + costSum (fun a => costSum (fun k => (v a k).count) cols) rows := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    rw [costSum_cons, costSum_cons, ih, List.length_cons, Nat.succ_mul, Task.forest_count]
    omega

/-- The only volume difference between a forest matrix and its transpose comes from
the two forest constructors per outer row. This also covers empty dimensions. -/
theorem forest_transpose_volume {K A : Type} (cols : List K) (rows : List A) (v : A → K → Tree) :
    (Task.forest (fun k => Task.forest (fun a => v a k) rows) cols).count + 2 * rows.length =
      (Task.forest (fun a => Task.forest (v a) cols) rows).count + 2 * cols.length := by
  rw [Task.forest_count, Task.forest_count]
  rw [sum_forest, sum_forest, sum_swap (fun k a => (v a k).count)]
  ring

theorem transpose_volume {K A : Type} (cols : Series K) (rows : Series A) (v : A → K → Tree) :
    (stripe cols (fun k => stripe rows (fun a => v a k))).count + 2 * rows.count =
      (stripe rows (stripe cols ∘ v)).count + 2 * cols.count := by
  simpa only [Function.comp_def, stripe_simple, Series.count] using
    forest_transpose_volume cols.explore rows.explore v

/-- A uniform narrow transpose for raw serialized P192 matrices. A pass
per output field keeps its clock linear for each fixed finite field layout.
All layouts use the same three data registers and the same space constants. -/
theorem transpose_bounded {K A : Type} [DecidableEq K] (cols : Series K) (rows : Series A)
    (v : A → K → Tree) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let src := stripe rows (stripe cols ∘ v)
    let dst := stripe cols (fun k => stripe rows (fun a => v a k))
    BoundedFits env (transposeCommand cols) (pile 0 src r) (pile 0 dst r)
      (250 * (cols.count + 1) * (src.count + 1))
      (base + 253 * src.count + 2 * cols.count + 10) (252 * src.count + 10) := by
  let src := stripe rows (stripe cols ∘ v)
  let dst := stripe cols (fun k => stripe rows (fun a => v a k))
  have volume := transpose_volume cols rows v
  change dst.count + _ = src.count + _ at volume
  have run := series_bounded (fun k => columnCommand (cols.explore.idxOf k)) src
    (fun k => stripe rows (fun a => v a k)) (fun _ => 191 * src.count) (192 * src.count)
    (fun k env r base h =>
      (column_bounded cols rows v k env r base h).mono le_rfl le_rfl (by dsimp [src]; omega))
    cols.explore env r base hr
  rw [← stripe_simple] at run
  apply run.mono
  · change seriesClock src.count (fun _ => 191 * src.count) cols.explore ≤
      250 * (cols.count + 1) * (src.count + 1)
    simp only [seriesClock, sum_const_p1, Series.count]
    ring_nf
    omega
  · change base + 60 * src.count + dst.count + 192 * src.count + 10 ≤
      base + 253 * src.count + 2 * cols.count + 10
    omega
  · change 60 * src.count + 192 * src.count + 10 ≤ 252 * src.count + 10
    omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomZip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resource bounds for the P192 two-forest zipper

This is the command that P192 uses to pair records in tape order. The heads
of the two streams, a reusable transit register and a register holding
completed pairs suffice for every input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Code.Task
open CommonRegisters Space

open _root_.OAI.Computability.IntegerMultiplication.Code.Task (zipBody)

/-- Both forests have one record for each entry of the same input list. -/
theorem zip_fits {X : Type*} (f g : X → Tree) (l : List X) (E : Env) (r : Deck) :
    Fits E zipCommand (pile 0 (.fork (forest f l) (forest g l)) r)
      (pile 0 (forest (fun x => .fork (f x) (g x)) l) r)
      (200 * ((forest f l).count + (forest g l).count + 1)) := by
  let j := fun x => Tree.fork (f x) (g x)
  let b := zipBody
  let H := fun l => 150 * ((forest f l).count + (forest g l).count)
  suffices hc : Fits (b::E) b (pile 1 (forest f l) (pile 0 (forest g l) r))
      (pile 0 (forest j l) r) (H l) by
    refine (fits_pair ((fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide)
      (forest f l) E _).join hc.tie)).mono ?_
    simp only [H]
    omega
  induction l generalizing r with
  | nil => exact (fits_bit (b:=false) (fits_bit (b:=false) (fits_give false r _ _))).mono (by simp [H])
  | cons x l ih =>
    let env := b::E
    let z := pile 1 (forest f l) (pile 0 (forest g l) r)
    have h₁ := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) (f x) env
      (pile 0 (g x) z)
    have h₂ := fits_pack (f x) (g x) z 0 env
    have h₃ := fits_move (i:=0) (j:=3) (u:=2) (by decide) (by decide) (j x) env z
    have hi := ih (pile 3 (j x) r)
    rw [pile_comm 0 _ r 3 _ (by decide), pile_comm 1 _ _ 3 _ (by decide),
        pile_comm 0 (forest j l) _ _ _ (by decide)] at hi
    have h₄ := fits_move (i:=3) (j:=0) (u:=2) (by decide) (by decide) (j x) env (pile 0 (forest j l) r)
    have he := h₁.join (h₂.join (h₃.join ((Fits.again0 hi).join (h₄.join (fits_pack _ _ _ _ _)))))
    dsimp only [z] at he
    rw [pile_comm 1 (f x) _ 0 (g x) (by decide),
        pile_comm 1 _ r 0 (forest g l) (by decide),
        pile_comm 1 _ _ 0 (forest g l) (by decide)] at he
    have he' := fits_pair (c := fun _ => .pass) he
    rw [pile_comm 0 (.fork ..) _ 1 _ (by decide),
        pile_comm 0 (.fork ..) r 1 _ (by decide)] at he'
    refine (fits_pair he').mono ?_
    simp only [H, Tree.count, j, forest_cons]
    omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomBlend
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse narrow transpose with four P192 data registers

The input is a forest of columns and a same-height column of empty rows.
The interpreter parks the first column, recursively transposes the remaining
columns, and zips the first column onto the resulting rows. The parked
columns are disjoint parts of the initial input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

private theorem empty_count {A : Type} (rows : List A) : (emptyRows rows).count = 2 * rows.length + 1 := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    change 1 + (emptyRows rows).count + 1 = _
    rw [ih, List.length_cons]
    omega

private theorem row_bound {K A : Type} (v : A → K → Tree) (rows : List A) (cols : List K) :
    (rowForest v rows cols).count ≤ (blendInput v rows cols).count := by
  have eq := forest_transpose_volume cols rows v
  change (colForest v rows cols).count + _ = (rowForest v rows cols).count + _ at eq
  simp only [blendInput, Tree.count, empty_count]
  omega

private theorem blend_body_bounded {K A : Type} (v : A → K → Tree) (rows : List A) (cols : List K)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let src := blendInput v rows cols
    BoundedFits (blendBody :: env) blendBody (pile 0 src r) (pile 0 (rowForest v rows cols) r)
      (400 * (cols.length + 1) * (src.count + 1)) (base + 300 * src.count) (300 * src.count) := by
  let G := blendBody :: env
  induction cols generalizing base r with
  | nil =>
    let src := blendInput v rows []
    have origin : DeckCap (base + 300 * src.count) (pile 0 src r) :=
      (hr.pile 0 src).mono (by omega)
    have ha : 1 ≤ 300 * src.count := by have := src.count_pos; omega
    have ret := BoundedFits.pass (env := G) (depth := 300 * src.count)
      ((hr.pile 0 (emptyRows rows)).mono (show base + (emptyRows rows).count ≤ base + 300 * src.count by
        change _ ≤ base + 300 * (1 + (emptyRows rows).count + 1)
        omega))
    apply (BoundedFits.pair (BoundedFits.bit (b := false) (c := fun _ => .pass) ret origin.exposeFork ha)
      origin ha).mono _ le_rfl le_rfl
    change _ ≤ 400 * (0 + 1) * (src.count + 1)
    omega
  | cons k cols ih =>
    let front := Task.forest (fun a => v a k) rows
    let left := colForest v rows cols
    let blanks := emptyRows rows
    let next := blendInput v rows cols
    let result := rowForest v rows cols
    let src := blendInput v rows (k :: cols)
    let cap := base + 300 * src.count
    let depth := 300 * src.count
    have sizes : src.count = front.count + next.count + 1 := by
      change (front.count + left.count + 1) + blanks.count + 1 =
        front.count + (left.count + blanks.count + 1) + 1
      omega
    have hn : next.count = left.count + blanks.count + 1 := rfl
    have small : result.count ≤ next.count := row_bound v rows cols
    have hd : 1 ≤ depth := by dsimp [depth]; omega
    have origin : DeckCap cap (pile 0 src r) := (hr.pile 0 src).mono (by dsimp [cap]; omega)
    have park := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide) front G
      (pile 0 left (pile 0 blanks r))
    have hp := BoundedFits.of_fits park (cap := cap) (depth := depth - 1)
      (fun i => by have := (((hr.pile 0 blanks).pile 0 left).pile 0 front) i; dsimp [cap]; omega)
      (by dsimp [depth]; omega)
    rw [pile_comm 1 front _ 0 left (by decide), pile_comm 1 front r 0 blanks (by decide)] at hp
    have mk := BoundedFits.pack left blanks (pile 1 front r) 0 G (depth := depth - 1)
      ((hr.pile 1 front |>.pile 0 next).mono (show base + front.count + next.count ≤ cap by
        dsimp [cap]; omega))
    have recurse := (ih (pile 1 front r) _ (hr.pile 1 front)).again0
    have call := recurse.mono le_rfl (show base + front.count + 300 * next.count ≤ cap by
      dsimp [cap]; omega) (show 300 * next.count ≤ depth - 1 by dsimp [depth]; omega)
    rw [pile_comm 0 result r 1 front (by decide)] at call
    have move := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide) front G (pile 0 result r)
    have hb := BoundedFits.of_fits move (cap := cap) (depth := depth - 1)
      (fun i => by have := ((hr.pile 0 result).pile 1 front) i; dsimp [cap]; omega)
      (by dsimp [depth]; omega)
    let pair := Tree.fork front result
    have fused : pair.count = front.count + result.count + 1 := rfl
    have mk2 := BoundedFits.pack front result r 0 G (depth := depth - 1)
      ((hr.pile 0 pair).mono (show base + pair.count ≤ cap by dsimp [cap]; omega))
    have zip := zip_fits (fun a => v a k) (fun a => Task.forest (v a) cols) rows G r
    change Fits G zipCommand (pile 0 pair r) (pile 0 (rowForest v rows (k :: cols)) r)
      (200 * (front.count + result.count + 1)) at zip
    have joined := BoundedFits.of_fits zip (cap := cap) (depth := depth)
      (fun i => by have := hr.pile 0 pair i; dsimp [cap]; omega) (by dsimp [depth]; omega)
    have room : depth - 1 + 1 ≤ depth := by omega
    have stage := hp.join (mk.join (call.join (hb.join (mk2.join joined room) room) room) room) room
    apply (BoundedFits.pair (BoundedFits.pair stage origin.exposeFork hd) origin hd).mono _ le_rfl le_rfl
    have child := Nat.mul_le_mul_left (400 * (cols.length + 1)) (show next.count + 1 ≤ src.count + 1 by omega)
    change 42 * front.count + (1 + ((400 * (cols.length + 1) * (next.count + 1) + 1) +
      (42 * front.count + (1 + 200 * (front.count + result.count + 1) + 2) + 2) + 2) + 2) + 2 + 4 + 4 ≤
      400 * ((k :: cols).length + 1) * (src.count + 1)
    rw [List.length_cons, show 400 * (cols.length + 1 + 1) * (src.count + 1) =
      400 * (cols.length + 1) * (src.count + 1) + 400 * (src.count + 1) by ring]
    omega

/-- The inverse with its supplied column of empty rows uses linear space in
their combined encoded volume and requires one linear pass per column. -/
theorem blend_bounded {K A : Type} (cols : Series K) (rows : Series A) (v : A → K → Tree)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let src := Tree.fork (stripe cols (fun k => stripe rows (fun a => v a k)))
      (stripe rows (fun _ => .atom false))
    BoundedFits env blendCommand (pile 0 src r) (pile 0 (stripe rows (stripe cols ∘ v)) r)
      (401 * (cols.count + 1) * (src.count + 1))
      (base + 300 * src.count) (300 * src.count) := by
  have run := (blend_body_bounded v rows.explore cols.explore env r base hr).tie
  simp only [Function.comp_def, stripe_simple, Series.count]
  apply run.mono _ le_rfl le_rfl
  let V := (blendInput v rows.explore cols.explore).count
  change 400 * (cols.explore.length + 1) * (V + 1) + 1 ≤ 401 * (cols.explore.length + 1) * (V + 1)
  ring_nf
  omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomAligned
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiled table calls on aligned column banks

A scaffold provides one empty leaf for each record. A nonempty input bank
supplies the same scaffold by erasing one of its columns. A record operation
then acts on the ordered tuple of input fields and produces its output tuple.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

private theorem erase_fits (v : Tree) (env : Env) (r : Deck) :
    Fits env eraseCell (pile 0 v r) (pile 0 (.atom false) r) (17 * v.count + 3) :=
  (fits_discard 0 v env r).join (fits_give false ..)

private theorem erase_charge {A : Type} (v : A → Tree) (l : List A) :
    costSum (fun a => 17 * (v a).count + 3) l + 100 * (Task.forest (fun _ => .atom false) l).count + 10 ≤
      240 * (Task.forest v l).count := by
  induction l with
  | nil => exact (by decide : 0 + 100 * 1 + 10 ≤ 240 * 1)
  | cons a l ih =>
    simp only [Task.forest_cons, Tree.count, costSum_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Construct the row scaffold from one column, with all other columns restored. -/
theorem scaffold_fits {K A : Type} [DecidableEq K] (cols : Series K) (rows : Series A)
    (v : A → K → Tree) (k : K) (env : Env) (r : Deck) :
    let bank := stripe cols (fun k => stripe rows (fun a => v a k))
    Fits env (scaffold (cols.explore.idxOf k)) (pile 0 bank r)
      (pile 0 (.fork bank (stripe rows (fun _ => .atom false))) r) (430 * bank.count + 10) := by
  let col k := stripe rows (fun a => v a k)
  let bank := stripe cols col
  let blank := stripe rows (fun _ => .atom false)
  have small : (col k).count ≤ bank.count := by
    rw [show bank = Task.forest col cols.explore from stripe_simple ..]
    exact count_le_forest col (cols.complete k)
  have cp := fits_clone (i := 0) (j := 1) (u := 2) (by decide) (by decide) (by decide) bank env r
  have sel := cell_fits col cols.explore _ k (List.getElem?_idxOf (cols.complete k)) env (pile 1 bank r)
  rw [← stripe_simple] at sel
  have er := map_fits rows.explore (fun a => v a k) (fun _ => .atom false) eraseCell
    (fun a => 17 * (v a k).count + 3) (fun a => erase_fits (v a k)) env (pile 1 bank r)
  have er' := er.mono (erase_charge (fun a => v a k) rows.explore)
  rw [← stripe_simple, ← stripe_simple] at er'
  change Fits _ _ _ (pile 0 blank (pile 1 bank r)) _ at er'
  rw [pile_comm 0 blank r 1 bank (by decide)] at er'
  have mv := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide) bank env (pile 0 blank r)
  apply (cp.join (sel.join (er'.join (mv.join (fits_pack bank blank r 0 env))))).mono
  change 45 * bank.count + (90 * bank.count + (240 * (col k).count +
    (42 * bank.count + 1 + 2) + 2) + 2) + 2 ≤ 430 * bank.count + 10
  omega

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (row_bound)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (rowForest)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (blendInput)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (colForest)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (emptyRows)

theorem alignedCore_bounded {K L A : Type} [DecidableEq L] (cols : Series K) (dst : Series L)
    (rows : Series A) (v : A → K → Tree) (w : A → L → Tree) (op : Cmd) (t : A → ℕ) (S : ℕ)
    (hc : ∀ a env r base, DeckCap base r →
      BoundedFits env op (pile 0 (stripe cols (v a)) r) (pile 0 (stripe dst (w a)) r)
        (t a) (base + S) S) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let p := Tree.fork (stripe cols (fun k => stripe rows (fun a => v a k))) (stripe rows (fun _ => .atom false))
    let out := stripe dst (fun l => stripe rows (fun a => w a l))
    let V := (stripe rows (stripe dst ∘ w)).count
    let D := alignSpace S dst.count p.count V
    BoundedFits env (alignedCore dst op) (pile 0 p r) (pile 0 out r)
      (alignClock cols.count dst.count p.count V (costSum t rows.explore)) (base + D) D := by
  let p := Tree.fork (stripe cols (fun k => stripe rows (fun a => v a k))) (stripe rows (fun _ => .atom false))
  let ri := stripe rows (stripe cols ∘ v)
  let ro := stripe rows (stripe dst ∘ w)
  let D := alignSpace S dst.count p.count ro.count
  have small : ri.count ≤ p.count := by
    simpa only [ri, p, stripe_simple, Function.comp_def, rowForest, blendInput, colForest, emptyRows] using row_bound v rows.explore cols.explore
  have b := (blend_bounded cols rows v env r base hr).mono le_rfl
    (show base + 300 * p.count ≤ base + D by dsimp only [D,alignSpace]; omega)
    (show 300 * p.count ≤ D - 1 by dsimp only [D,alignSpace]; omega)
  have m := map_bounded rows.explore (stripe cols ∘ v) (stripe dst ∘ w) op t S hc env r base hr
  dsimp only at m
  rw [← stripe_simple, ← stripe_simple] at m
  have m' := m.mono le_rfl (show base + mapSpace S ri ro ≤ base + D by dsimp only [D,alignSpace,mapSpace]; omega)
    (show mapSpace S ri ro ≤ D - 1 by dsimp only [D,alignSpace,mapSpace]; omega)
  have u := (transpose_bounded dst rows w env r base hr).mono le_rfl
    (show base + 253 * ro.count + 2 * dst.count + 10 ≤ base + D by dsimp only [D,alignSpace]; omega)
    (show 252 * ro.count + 10 ≤ D by dsimp only [D,alignSpace]; omega)
  have room : D - 1 + 1 ≤ D := by dsimp only [D,alignSpace]; omega
  apply (b.join (m'.join u room) room).mono _ le_rfl le_rfl
  dsimp only [alignClock]
  omega

/-- An ordinary nonempty column bank constructs the scaffold before the aligned call. -/
theorem aligned_bounded {K L A : Type} [DecidableEq K] [DecidableEq L] (cols : Series K) (dst : Series L)
    (rows : Series A) (k : K) (v : A → K → Tree) (w : A → L → Tree) (op : Cmd) (t : A → ℕ) (S : ℕ)
    (hc : ∀ a env r base, DeckCap base r →
      BoundedFits env op (pile 0 (stripe cols (v a)) r) (pile 0 (stripe dst (w a)) r)
        (t a) (base + S) S) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let bank := stripe cols (fun k => stripe rows (fun a => v a k))
    let p := Tree.fork bank (stripe rows (fun _ => .atom false))
    let out := stripe dst (fun l => stripe rows (fun a => w a l))
    let V := (stripe rows (stripe dst ∘ w)).count
    let D := alignSpace S dst.count p.count V + 432 * bank.count + 12
    BoundedFits env (alignedCommand (cols.explore.idxOf k) dst op) (pile 0 bank r) (pile 0 out r)
      (430 * bank.count + 12 + alignClock cols.count dst.count p.count V (costSum t rows.explore))
      (base + D) D := by
  let bank := stripe cols (fun k => stripe rows (fun a => v a k))
  let p := Tree.fork bank (stripe rows (fun _ => .atom false))
  let V := (stripe rows (stripe dst ∘ w)).count
  let d := alignSpace S dst.count p.count V
  let D := d + 432 * bank.count + 12
  have sf := scaffold_fits cols rows v k env r
  have one := BoundedFits.of_fits sf (cap := base + D) (depth := D - 1)
    (fun i => by have b := hr.pile 0 bank i; change (letters (pile 0 bank r) i).length + (430 * bank.count + 10) ≤ _; dsimp only [D]; omega)
    (by change 430 * bank.count + 10 ≤ _; dsimp only [D]; omega)
  have run := (alignedCore_bounded cols dst rows v w op t S hc env r base hr).mono le_rfl
    (show base + d ≤ base + D by dsimp only [D]; omega) (show d ≤ D by dsimp only [D]; omega)
  apply (one.join run (by dsimp only [D]; omega)).mono _ le_rfl le_rfl
  omega

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomAlignedCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform linear costs of aligned record calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space

private theorem stream_size {A : Type} (s : Series A) (v : A → Tree) (C W : ℕ)
    (hW : 1 ≤ W) (h : ∀ a, (v a).count ≤ C * W) :
    (stripe s v).count ≤ (C + 2) * (s.count * W + 1) := by
  apply (stripe_size s v _ h).trans
  have hm := Nat.mul_le_mul_left s.count hW
  simp only [Nat.mul_one] at hm
  nlinarith

private theorem bank_size {A : Type} (s : Series A) (v : A → Tree) (C W : ℕ)
    (hW : 1 ≤ W) (h : ∀ a, (v a).count ≤ C * W) :
    (stripe s v).count ≤ (s.count * (C + 1) + 1) * W := by
  apply (stripe_size s v _ h).trans
  have hm := Nat.mul_le_mul_left s.count hW
  simp only [Nat.mul_one] at hm
  nlinarith

private theorem sum_const_p0 {A : Type} (l : List A) (n : ℕ) : costSum (fun _ => n) l = l.length * n := by
  induction l with
  | nil => simp
  | cons a t ih => rw [costSum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem time_scaled (f o bank vin vout work X : ℕ) (h : 1 ≤ X)
    (hb : bank ≤ X) (hi : vin + 1 ≤ X) (ho : vout + 1 ≤ X) (hw : work ≤ X) :
    430 * bank + 12 + alignClock f o vin vout work ≤ (3000 + 401 * (f + 1) + 250 * (o + 1) + 2 * o) * X := by
  have hv : vout ≤ X := by omega
  have const (u : ℕ) : u ≤ u * X := Nat.le_mul_of_pos_right _ h
  calc
    _ ≤ 430 * X + 12 * X + (401 * (f + 1) * X + X + 100 * X +
          10 * X + 250 * (o + 1) * X + 4 * X) := by
      unfold alignClock
      gcongr
      all_goals first | assumption | apply const
    _ = (557 + 401 * (f + 1) + 250 * (o + 1)) * X := by ring
    _ ≤ _ := Nat.mul_le_mul_right X (by omega)

private theorem space_scaled (f o bank vin vout space X : ℕ) (h : 1 ≤ X)
    (hb : bank ≤ X) (hi : vin + 1 ≤ X) (ho : vout + 1 ≤ X) (hw : space ≤ X) :
    alignSpace space o vin vout + 432 * bank + 12 ≤ (3000 + 401 * (f + 1) + 250 * (o + 1) + 2 * o) * X := by
  have d := Nat.mul_le_mul_left (2 * o) h
  simp only [Nat.mul_one] at d
  simp only [alignSpace, Nat.add_mul]
  omega

/-- The clock and workspace both scale with total record volume. For an empty
stream, the bound is independent of the field width. -/
theorem aligned_linear {K L A : Type} [DecidableEq K] [DecidableEq L]
    (cols : Series K) (dst : Series L) (rows : Series A) (k : K)
    (v : A → K → Tree) (w : A → L → Tree) (op : Cmd) (C W : ℕ) (hW : 1 ≤ W)
    (hv : ∀ a j, (v a j).count ≤ C * W) (hw : ∀ a j, (w a j).count ≤ C * W)
    (hc : ∀ a env r base, DeckCap base r →
      BoundedFits env op (pile 0 (stripe cols (v a)) r) (pile 0 (stripe dst (w a)) r)
        (C * W) (base + C * W) (C * W))
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let D := alignedFactor cols.count dst.count C * (rows.count * W + 1)
    BoundedFits env (alignedCommand (cols.explore.idxOf k) dst op)
      (pile 0 (stripe cols (fun j => stripe rows (fun a => v a j))) r)
      (pile 0 (stripe dst (fun j => stripe rows (fun a => w a j))) r) D (base + D) D := by
  let V := rows.count * W + 1
  let B := volumeFactor cols.count dst.count C
  let X := (B + 1) * V
  let S := if rows.count = 0 then 0 else C * W
  let bank := stripe cols (fun j => stripe rows (fun a => v a j))
  let blank := stripe rows (fun _ => .atom false)
  let input := Tree.fork bank blank
  let output := stripe rows (stripe dst ∘ w)
  have child (a : A) (env r base) (h : DeckCap base r) := hc a env r base h
  have arg (a : A) : S = C * W := by
    have pos := List.length_pos_of_mem (rows.complete a)
    simp [S, Nat.ne_of_gt (show 0 < rows.count from pos)]
  have run := aligned_bounded cols dst rows k v w op (fun _ => C * W) S
    (fun a e d b hd => by simpa only [arg a] using child a e d b hd) env r base hr
  have hV : 1 ≤ V := by dsimp [V]; omega
  have cn := Nat.mul_le_mul_left rows.count hW
  simp only [Nat.mul_one] at cn
  have bankCap : bank.count ≤ (cols.count * (C + 3) + 1) * V :=
    bank_size _ _ (C + 2) V hV fun j => stream_size _ _ C W hW fun a => hv a j
  have blankCap := stripe_size rows (fun _ => .atom false) 1 (fun _ => le_refl 1)
  change blank.count ≤ rows.count * (1 + 1) + 1 at blankCap
  have pCap : input.count ≤ B * V := by
    have hb : cols.count * (C + 3) + 4 ≤ B := by dsimp [B,volumeFactor]; omega
    have hg := Nat.mul_le_mul_right V hb
    change bank.count + blank.count + 1 ≤ _
    rw [Nat.add_mul] at bankCap hg
    dsimp only [V] at bankCap hg ⊢
    omega
  have roCap : output.count ≤ B * V := by
    have hd := stream_size rows (stripe dst ∘ w) (dst.count * (C + 1) + 1) W hW
      (fun a => bank_size dst _ C W hW (hw a))
    apply hd.trans (Nat.mul_le_mul_right _ ?_)
    dsimp [B,volumeFactor]
    rw [show dst.count * (C + 2) = dst.count * (C + 1) + dst.count by ring]
    omega
  have sCap : S ≤ B * V := by
    by_cases h : rows.count = 0
    · simp [S,h]
    have hh := Nat.mul_le_mul_right W (show 1 ≤ rows.count by omega)
    simp only [Nat.one_mul] at hh
    have bC : C ≤ B := by dsimp [B, volumeFactor]; omega
    have hv' : W ≤ V := by dsimp [V]; omega
    simpa only [S, ite_eq_right h] using Nat.mul_le_mul bC hv'
  have tCap : costSum (fun _ : A => C * W) rows.explore ≤ B * V := by
    rw [sum_const_p0]
    change rows.count * (C * W) ≤ _
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul (by dsimp [B,volumeFactor]; omega) (by dsimp [V]; omega)
  have x_pos : 1 ≤ X := Nat.mul_pos (by omega : 0 < B + 1) hV
  have bound1 : B * V + 1 ≤ X := by dsimp only [X]; rw [Nat.add_mul]; omega
  have bankX : bank.count ≤ X := by
    change bank.count + blank.count + 1 ≤ _ at pCap
    omega
  have ipX : input.count + 1 ≤ X := by omega
  have opX : output.count + 1 ≤ X := by omega
  have tX : costSum (fun _ : A => C * W) rows.explore ≤ X := by omega
  have sX : S ≤ X := by omega
  have tim := time_scaled cols.count dst.count bank.count input.count output.count _ X x_pos bankX ipX opX tX
  have sp := space_scaled cols.count dst.count bank.count input.count output.count _ X x_pos bankX ipX opX sX
  have scale : alignedFactor cols.count dst.count C * V =
      (3000 + 401 * (cols.count + 1) + 250 * (dst.count + 1) + 2 * dst.count) * X := Nat.mul_assoc ..
  rw [← scale] at tim sp
  exact run.mono tim (Nat.add_le_add_left sp base) sp

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomPayload
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Literal P192 table programs for aligned records and their contiguous payloads

Both applications read the same serialized column bank as the interchange.
The inner application assembles the tuple at a payload address. The outer
one groups and restores corresponding record streams. The emitted program
and its integer resource factors are determined by its finite table, field
orders and the selected scaffold column.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space RegisterLookup

/-- The physical clock and space match record count times payload width. In
particular a zero record count never incurs a charge for absent payloads. -/
theorem packed_bounded {K L A : Type} {P : A → Type} [DecidableEq K] [DecidableEq L]
    (cols : Series K) (dst : Series L) (rows : Series A) (payload : (a : A) → Series (P a))
    (width : ℕ) (hw : ∀ a, (payload a).count ≤ width) (k : K)
    (v : (a : A) → P a → K → Tree) (w : (a : A) → P a → L → Tree) (op : Cmd) (C : ℕ)
    (hv : ∀ a j z, (v a j z).count ≤ C) (hout : ∀ a j z, (w a j z).count ≤ C)
    (hc : ∀ a j env r base, DeckCap base r → BoundedFits env op
      (pile 0 (stripe cols (v a j)) r) (pile 0 (stripe dst (w a j)) r) C (base + C) C)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let D := packedFactor cols.count dst.count C * (rows.count * (width + 1) + 1)
    BoundedFits env (alignedCommand (cols.explore.idxOf k) dst (alignedCommand (cols.explore.idxOf k) dst op))
      (pile 0 (stripe cols (fun z => stripe rows fun a => stripe (payload a) (fun j => v a j z))) r)
      (pile 0 (stripe dst (fun z => stripe rows fun a => stripe (payload a) (fun j => w a j z))) r)
      D (base + D) D := by
  let G := alignedFactor cols.count dst.count C
  let F := G + C + 2
  have size {a : A} (f : P a → Tree) (hf : ∀ j, (f j).count ≤ C) :
      (stripe (payload a) f).count ≤ F * (width + 1) := by
    apply (stripe_size (payload a) f C hf).trans
    have := Nat.mul_le_mul_right (C + 1) (hw a)
    dsimp only [F]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at *
    nlinarith
  apply aligned_linear cols dst rows k _ _ (alignedCommand (cols.explore.idxOf k) dst op)
    F (width + 1) (by omega)
  · exact fun a j => size _ (fun u => hv a u j)
  · exact fun a j => size _ (fun u => hout a u j)
  · intro a e d b hd
    have h := aligned_linear cols dst (payload a) k (v a) (w a) op C 1 le_rfl
      (fun j z => by simpa using hv a j z) (fun j z => by simpa using hout a j z)
      (fun j e' d' b' h' => by simpa only [Nat.mul_one] using hc a j e' d' b' h') e d b hd
    dsimp only at h
    simp only [Nat.mul_one] at h
    have le : G * ((payload a).count + 1) ≤ F * (width + 1) :=
      Nat.mul_le_mul (by dsimp only [F]; omega) (by have := hw a; omega)
    exact h.mono le (Nat.add_le_add_left le _) le
  · exact hr

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomCostSyntax
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective resource coefficients for the packed literal-table instructions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code InterchangeROMTable

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (volumeFactor)

theorem wordClock_spelledTable (tab : List (Tree × Tree)) :
    wordClock (spelledTable tab) = RegisterTable.cost tab := by
  induction tab with
  | nil => rfl
  | cons uv tab ih =>
    simp only [wordClock, spelledTable, List.map_cons, List.foldr_cons, spelling,
      List.length_map, Tree.spell_length, RegisterTable.cost] at *
    rw [ih]

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomSyntax
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable syntax of aligned columns and record operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip GeneratorSyntax

variable {X : Type} [Primcodable X]

private theorem index_range {K : Type} [DecidableEq K] (cols : Series K) :
    cols.explore.map (fun a => cols.explore.idxOf a) = List.range cols.count := by
  apply List.ext_getElem (by simp [Series.count])
  intro i hi hj
  simp only [List.getElem_map, List.getElem_range, cols.nodup.idxOf_getElem]

/-- Every enumeration of the same width emits the identical rank sequence. -/
theorem transpose_eq_range {K : Type} [DecidableEq K] (cols : Series K) :
    transposeCommand cols = seriesCommand columnCommand (List.range cols.count) := by
  rw [← index_range cols, InterchangeROM.series_map]
  rfl

/-- A numeric width can replace an abstract output layout in the emitted command. -/
theorem aligned_eq_natural {L : Type} [DecidableEq L] (rank : ℕ) (cols : Series L) (op : Cmd) :
    alignedCommand rank cols op = alignedCommand rank (Series.natural cols.count) op := by
  simp only [alignedCommand, alignedCore, transpose_eq_range, Series.count_natural]

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (scaffold)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (eraseCell)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomROM
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A packed arithmetic command generated from a literal table file -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space InterchangeROMTable GeneratorSyntax

private theorem rows_le_clock {x y : Tree} {tab : List (Tree × Tree)} (hm : (x,y) ∈ tab) :
    x.count + y.count + 1 ≤ RegisterTable.cost tab := by
  induction tab with
  | nil => contradiction
  | cons uv tab ih =>
    rcases uv with ⟨u,v⟩
    rw [RegisterTable.cost]
    rcases List.mem_cons.mp hm with h | h
    · cases h
      omega
    · have := ih h
      omega

/-- Actual execution and absolute register ceiling for the literal, effective
table reader, including all copies, cleanup, and both restores of column order. -/
theorem romLayout_bounded {K L A : Type} [DecidableEq K] [DecidableEq L] {P : A → Type}
    (src : Series K) (dst : Series L) (k : K)
    (rows : Series A) (payload : (a : A) → Series (P a)) (width : ℕ) (hw : ∀ a, (payload a).count ≤ width)
    (v : (a : A) → P a → K → Tree) (w : (a : A) → P a → L → Tree) (tab : List (Tree × Tree))
    (ht : ∀ a j, RegisterLookup.read tab (stripe src (v a j)) = stripe dst (w a j) ∧
      (stripe src (v a j), stripe dst (w a j)) ∈ tab)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let bytes := spelledTable tab
    let D := romPayloadFactor src.count dst.count bytes * (rows.count * (width + 1) + 1)
    BoundedFits env (romPayload (src.explore.idxOf k) dst.count bytes)
      (pile 0 (stripe src (fun z => stripe rows fun a => stripe (payload a) (fun j => v a j z))) r)
      (pile 0 (stripe dst (fun z => stripe rows fun a => stripe (payload a) (fun j => w a j z))) r)
      D (base + D) D := by
  have sz (a j) := rows_le_clock (ht a j).2
  have h (a j env r base) (hd : DeckCap base r) :
      BoundedFits env (RegisterTable.command tab) (pile 0 (stripe src (v a j)) r)
        (pile 0 (stripe dst (w a j)) r) (2 * RegisterTable.cost tab)
        (base + 2 * RegisterTable.cost tab) (2 * RegisterTable.cost tab) := by
    have one := RegisterTable.run_lookup tab _ _ (ht a j).2 (ht a j).1 env r
    have hsize := sz a j
    change (stripe src (v a j)).count + _ + 1 ≤ _ at hsize
    exact (BoundedFits.of_fits one (cap := base + 2 * RegisterTable.cost tab) (depth := 2 * RegisterTable.cost tab)
      (fun i => by have := hd.pile 0 (stripe src (v a j)) i; change (letters (pile 0 (stripe src (v a j)) r) i).length + _ ≤ _; omega)
      (by omega)).mono (by omega) le_rfl le_rfl
  have call := packed_bounded src dst rows payload width hw k v w (RegisterTable.command tab)
    (2 * RegisterTable.cost tab)
    (fun a j z => by
      have sf := count_le_forest (v a j) (src.complete z)
      rw [← stripe_simple] at sf
      have u := sz a j
      change (stripe src (v a j)).count + _ + 1 ≤ _ at u
      omega)
    (fun a j z => by
      have sf := count_le_forest (w a j) (dst.complete z)
      rw [← stripe_simple] at sf
      have u := sz a j
      change _ + (stripe dst (w a j)).count + 1 ≤ _ at u
      omega)
    h env r base hr
  dsimp only at call ⊢
  let rank := src.explore.idxOf k
  rw [aligned_eq_natural rank dst (RegisterTable.command tab),
    aligned_eq_natural rank dst (alignedCommand rank (Series.natural dst.count) (RegisterTable.command tab))] at call
  have eqleaf : RegisterTable.build (spelledTable tab) = RegisterTable.command tab := rfl
  rw [romPayloadFactor, wordClock_spelledTable]
  unfold romPayload
  rw [eqleaf]
  exact call

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The sign-conditioned correction on packed check banks

The first input row is the numerical sign mask, repeated at each payload cell.
It supplies the scaffold for both transposes, including when the check width
vanishes. A single finite lookup at each cell produces both correction blocks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangePayloadBank

variable {D A : Type} [Fintype D] [DecidableEq D] {s p w m : ℕ} {P : A → Type}

private theorem stripe_template {U : Type} (ii : Series U) (z : Tree) (v : U → Tree) :
    stripe (templateRows ii) (fun a => a.elim z v) = Tree.fork z (stripe ii v) := by
  simp only [stripe_simple,templateRows,Task.forest_cons,Option.elim_none,Task.forest_map]
  rfl

omit [Fintype D] [DecidableEq D] in
private theorem stripe_two (q : Series (D × Fin s)) (rows : Series A) (payload : (a : A) → Series (P a))
    (v : Bool → D → (a : A) → P a → Fin s → ZMod (p+1)) :
    stripe (twoBlocks q) (fun t => encodedRow rows payload (fun a j => v t.1 t.2.1 a j t.2.2)) =
      Task.forest id (encodedBank q rows payload (v false) ++ encodedBank q rows payload (v true)) := by
  simp [twoBlocks,encodedBank,stripe,Series.tab,List.map_map,Function.comp_def]

theorem kernel_bounded (t : Raw.Tape) (η : A → Fin m → Bool)
    (src dst : Series (D × Fin s)) (lane : D → ℕ) (inj : Function.Injective lane)
    (rows : Series A) (payload : (a : A) → Series (P a)) (width : ℕ) (hw : ∀ a, (payload a).count ≤ width)
    (v : Bool → D → (a : A) → P a → Fin s → ZMod (p+1))
    (env : Env) (deck : Deck) (base : ℕ) (hr : DeckCap base deck) :
    let ii := (twoBlocks src).tab (checkIndex lane)
    let oi := (twoBlocks dst).tab (checkIndex lane)
    let z := broadcast rows payload (fun a => numeral (Raw.mask (η a)).val)
    let out := correctValue (w:=w) t η v
    let cost := kernelFactor p s m t oi ii * (rows.count * (width+1)+1)
    BoundedFits env (kernel p s m t oi ii)
      (pile 0 (Task.forest id (z :: (encodedBank src rows payload (v false) ++ encodedBank src rows payload (v true)))) deck)
      (pile 0 (Task.forest id (encodedBank dst rows payload (out false) ++ encodedBank dst rows payload (out true))) deck)
      cost (base+cost) cost := by
  let si := twoBlocks src
  let so := twoBlocks dst
  let ii := si.tab (checkIndex lane)
  let oi := so.tab (checkIndex lane)
  let tab := checkTable p s m t oi ii
  let z a := numeral (Raw.mask (η a)).val
  let vin (a : A) (j : P a) (u : Option (CheckRole D s)) :=
    u.elim (z a) fun k => numeral (v k.1 k.2.1 a j k.2.2).val
  let out := correctValue (w:=w) t η v
  let vout (a : A) (j : P a) (u : CheckRole D s) := numeral (out u.1 u.2.1 a j u.2.2).val
  have hcell (a : A) (j : P a) : RegisterLookup.read tab (stripe (templateRows si) (vin a j)) =
      stripe so (vout a j) ∧ (stripe (templateRows si) (vin a j), stripe so (vout a j)) ∈ tab := by
    simp only [vin,stripe_template]
    exact checkTable_correct (p:=p) (w:=w) (η a) t so si lane inj (fun k => v k.1 k.2.1 a j k.2.2)
  have h := romLayout_bounded (templateRows si) so none rows payload width hw vin vout tab hcell env deck base hr
  have hinput : stripe (templateRows si) (fun u => stripe rows fun a => stripe (payload a) (fun j => vin a j u)) =
      Tree.fork (broadcast rows payload z)
        (Task.forest id (encodedBank src rows payload (v false) ++ encodedBank src rows payload (v true))) := by
    trans stripe (templateRows si) (fun u => u.elim (broadcast rows payload z) (fun k =>
      encodedRow rows payload fun a j => v k.1 k.2.1 a j k.2.2))
    · congr 1; funext u; cases u <;> rfl
    rw [stripe_template,stripe_two]
  have houtput := stripe_two dst rows payload out
  have hi : (templateRows si).count = ii.length + 1 := by simp [templateRows,Series.count,ii,Series.tab]
  have ho : so.count = oi.length := by simp [oi,Series.tab,Series.count]
  dsimp only at h ⊢
  rw [hinput,show stripe so (fun u => stripe rows (fun a => stripe (payload a) (fun j => vout a j u))) = _ from houtput,
    hi,ho] at h
  simp only [templateRows,List.idxOf_cons_self] at h
  convert h using 1 <;> rfl

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionBroadcast
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Broadcasting a numerical sign mask over packed payloads

The zipper aligns the narrow mask with one existing wide row. At each address
the inner loop consumes the original payload and copies its mask once for each
payload cell, including the empty payload.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters LoomRegisters Space

private theorem repeatBody_fits {K : Type} (tag : Tree) (v : K → Tree) (l : List K) (env : Env) (deck : Deck) :
    let E := repeatBody::env
    Fits E repeatBody (pile 0 (Task.forest v l) (pile 1 tag deck))
      (pile 0 (Task.forest (fun _ => tag) l) (pile 1 tag deck))
      (80 * ((Task.forest v l).count + (Task.forest (fun _ => tag) l).count)) := by
  let E := repeatBody::env
  induction l with
  | nil => exact (fits_bit (i:=0) (c:=fun _ => give 0 false) (b:=false) (fits_give false _ 0 E)).mono (m:=160) (by decide)
  | cons a l ih =>
    let ys := Task.forest (fun _ : K => tag) l
    let xs := Task.forest v l
    have drop := fits_discard 0 (v a) E (pile 0 xs (pile 1 tag deck))
    have tail := ih.again0
    have clone := fits_clone (i:=1) (j:=0) (u:=2) (by decide) (by decide) (by decide)
      tag E (pile 0 ys deck)
    rw [pile_comm 1 tag _ 0 _ (by decide),pile_comm 1 tag _ 0 _ (by decide),
      pile_comm 1 tag _ 0 _ (by decide)] at clone
    have pair := fits_pack tag ys (pile 1 tag deck) 0 E
    have h := fits_pair (c:=fun _ => give 0 false) (drop.join (tail.join (clone.join pair)))
    apply h.mono
    simp only [Task.forest_cons,Tree.count,Nat.mul_add]
    omega

theorem repeatMask_fits {K : Type} (tag : Tree) (v : K → Tree) (l : List K) (env : Env) (deck : Deck) :
    Fits env repeatMask (pile 0 (.fork tag (Task.forest v l)) deck)
      (pile 0 (Task.forest (fun _ => tag) l) deck)
      (100 * (tag.count + (Task.forest v l).count + (Task.forest (fun _ => tag) l).count + 1)) := by
  have mv := fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide)
    tag env (pile 0 (Task.forest v l) deck)
  rw [pile_comm 1 _ _ 0 _ (by decide)] at mv
  have core := repeatBody_fits tag v l env deck
  dsimp only at core
  have sub := core.tie
  have dr := fits_discard 1 tag env (pile 0 (Task.forest (fun _ : K => tag) l) deck)
  rw [pile_comm 1 _ _ 0 _ (by decide)] at dr
  exact (fits_pair (mv.join (sub.join dr))).mono (by omega)

theorem amplify_fits {A : Type} {P : A → Type} (tag : A → Tree) (v : (a : A) → P a → Tree)
    (l : List A) (payload : (a : A) → List (P a)) (env : Env) (deck : Deck) :
    let tags := Task.forest tag l
    let row := Task.forest (fun a => Task.forest (v a) (payload a)) l
    let out := Task.forest (fun a => Task.forest (fun _ => tag a) (payload a)) l
    Fits env amplify (pile 0 (.fork tags row) deck) (pile 0 out deck)
      (500 * (tags.count + row.count + out.count + 1)) := by
  let row a := Task.forest (v a) (payload a)
  let wide a := Task.forest (fun _ => tag a) (payload a)
  let pair a := Tree.fork (tag a) (row a)
  let t a := 100 * ((tag a).count + (row a).count + (wide a).count + 1)
  have h (a : A) (env : Env) (deck : Deck) :
      Fits env repeatMask (pile 0 (pair a) deck) (pile 0 (wide a) deck) (t a) :=
    repeatMask_fits (tag a) (v a) (payload a) env deck
  have bound : costSum t l ≤ 100*((Task.forest tag l).count+(Task.forest row l).count+(Task.forest wide l).count) := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [costSum_cons,Task.forest_cons,Tree.count,t,Nat.mul_add] at *; omega
  have x := zip_fits tag row l env deck
  have y := map_fits l pair wide repeatMask t h env deck
  apply (x.join y).mono
  change _ ≤ 500*((Task.forest tag l).count + (Task.forest row l).count + (Task.forest wide l).count + 1)
  omega

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correction on the native header and the two live check banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangeROM

theorem prependMask_fits (h parent mask : Tree) (emit : Cmd) (env : Env) (time : ℕ)
    (d : Deck)
    (he : Fits env emit (pile 0 h (pile 0 parent (pile 1 h d))) (pile 0 mask (pile 0 parent (pile 1 h d))) time) :
    Fits env (prependMask emit) (pile 0 (.fork h parent) d)
      (pile 0 (.fork h (.fork mask parent)) d) (time + 100*(h.count+1)) := by
  let park := pile 1 h d
  have save := fits_clone (i:=0) (j:=1) (u:=2) (by decide) (by decide) (by decide)
    h env (pile 0 parent d)
  rw [pile_comm 1 h d 0 parent (by decide)] at save
  have run := he
  have join := fits_pack mask parent park 0 env
  have restore := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) h env (pile 0 (.fork mask parent) d)
  rw [pile_comm 1 h d 0 _ (by decide)] at restore
  exact (fits_pair (save.join (run.join (join.join (restore.join (fits_pack ..)))))).mono (by omega)

private theorem pairScaffold_fits (mask head tail : Tree) (env : Env) (d : Deck) :
    Fits env pairScaffold (pile 0 (.fork mask (.fork head tail)) d)
      (pile 0 (.fork (.fork mask head) (.fork head tail)) d) (100*(mask.count+head.count+1)) := by
  let bank := Tree.fork head tail
  let deck := pile 3 mask d
  have park := fits_move (i:=0) (j:=3) (u:=2) (by decide) (by decide) mask env (pile 0 bank d)
  rw [pile_comm 3 mask d 0 _ (by decide)] at park
  have clone := fits_clone (i:=0) (j:=1) (u:=2) (by decide) (by decide) (by decide)
    head env (pile 0 tail deck)
  rw [pile_comm 1 head deck 0 tail (by decide)] at clone
  have pack := fits_pack head tail (pile 1 head deck) 0 env
  have take := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) head env (pile 0 bank deck)
  rw [pile_comm 1 head deck 0 bank (by decide)] at take
  have restore := fits_move (i:=3) (j:=0) (u:=2) (by decide) (by decide) mask env (pile 0 head (pile 0 bank d))
  rw [pile_comm 3 mask _ 0 head (by decide),pile_comm 3 mask d 0 bank (by decide)] at restore
  have saved := fits_pack mask head (pile 0 bank d) 0 env
  have final := fits_pack (.fork mask head) bank d 0 env
  have hs := fits_pair (c:=fun _=>.pass) (clone.join (pack.join (take.join (restore.join saved))))
  have hp := fits_pair (c:=fun _=>.pass) (park.join hs)
  exact ((hp.join final).mono (by omega))

theorem widenHead_fits {A : Type} {P : A → Type} (tag : A → Tree) (v : (a : A) → P a → Tree)
    (rows : Series A) (payload : (a : A) → Series (P a)) (tail : Tree) (env : Env) (deck : Deck) :
    let narrow := stripe rows tag
    let row := stripe rows fun a => stripe (payload a) (v a)
    let wide := broadcast rows payload tag
    let bank := Tree.fork row tail
    Fits env widenHead (pile 0 (.fork narrow bank) deck) (pile 0 (.fork wide bank) deck)
      (700*(narrow.count+row.count+wide.count+1)) := by
  intro narrow row wide bank
  have prep := pairScaffold_fits narrow row tail env deck
  have copy := amplify_fits tag v rows.explore (fun a => (payload a).explore) env (pile 0 bank deck)
  simp only [← stripe_simple] at copy
  change Fits env amplify (pile 0 (.fork narrow row) (pile 0 bank deck))
    (pile 0 wide (pile 0 bank deck)) (500*(narrow.count+row.count+wide.count+1)) at copy
  exact (prep.join (fits_pair (copy.join (fits_pack wide bank deck 0 env)))).mono (by omega)

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionLeaf
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiled correction leaf on an ordinary repair packet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangeROM

variable {D A X : Type} [Fintype D] [DecidableEq D] {s p w m : ℕ} {P : A → Type}

private theorem underHeader_fits_at (h input output : Tree) (c : Cmd) (t : ℕ) (env : Env) (d : Deck)
    (run : Fits env c (pile 0 input (pile 1 h d)) (pile 0 output (pile 1 h d)) t) :
    Fits env (underHeader c) (pile 0 (.fork h input) d) (pile 0 (.fork h output) d)
      (84*h.count+t+11) := by
  have start := fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide) h env (pile 0 input d)
  have finish := fits_move (i:=1) (u:=2) (j:=0) (by decide) (by decide) h env (pile 0 output d)
  rw [pile_comm 1 h d 0 _ (by decide)] at start finish
  exact (fits_pair (start.join (run.join (finish.join (fits_pack ..))))).mono (by omega)

/-- The emitted packet has the original header followed by both corrected
check banks. The numerical address mask is generated once from the header. -/
theorem leaf_bounded (h : Tree) (emit : Cmd) (maskTime : ℕ) (t : Raw.Tape) (η : A → Fin m → Bool)
    (src dst : Series (D × Fin s)) (lane : D → ℕ) (inj : Function.Injective lane)
    (rows : Series A) (payload : (a : A) → Series (P a)) (width : ℕ) (hw : ∀ a, (payload a).count ≤ width)
    (v : Bool → D → (a : A) → P a → Fin s → ZMod (p+1)) (env : Env)
    (he : ∀ d b, DeckCap b d → Fits env emit (pile 0 h d)
      (pile 0 (stripe rows (fun a => numeral (Raw.mask (η a)).val)) d) maskTime)
    (deck : Deck) (base : ℕ) (hr : DeckCap base deck) :
    let ii := (twoBlocks src).tab (checkIndex lane)
    let oi := (twoBlocks dst).tab (checkIndex lane)
    let tag a := numeral (Raw.mask (η a)).val
    let out := correctValue (w:=w) t η v
    let xs := encodedBank src rows payload (v false) ++ encodedBank src rows payload (v true)
    let ys := encodedBank dst rows payload (out false) ++ encodedBank dst rows payload (out true)
    let cost := localClock h (Task.forest id xs) (stripe rows tag) (broadcast rows payload tag)
      maskTime (kernelFactor p s m t oi ii * (rows.count*(width+1)+1))
    BoundedFits env (leaf emit p s m t oi ii) (pile 0 (packet h xs) deck) (pile 0 (packet h ys) deck)
      cost (base+2*cost) cost := by
  intro ii oi tag out xs ys cost
  let bank := Task.forest id xs
  let n := stripe rows tag
  let wide := broadcast rows payload tag
  let T := kernelFactor p s m t oi ii * (rows.count*(width+1)+1)
  have hc : cost = maskTime+T+1200*(h.count+bank.count+n.count+wide.count+1) := rfl
  apply BoundedFits.of_fits (data := ?_) (ret := le_rfl)
  · cases hs : src.explore with
    | nil =>
      have hd : dst.explore = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro u _
        have no := src.complete u
        simp [hs] at no
      have ei : ii = [] := by simp [ii,Series.tab,twoBlocks,hs]
      have ex : xs = [] := by simp [xs,encodedBank,Series.tab,hs]
      have ey : ys = [] := by simp [ys,encodedBank,Series.tab,hd]
      rw [leaf,ei,ex,ey]
      exact (Fits.pass _).mono (by omega)
    | cons u us =>
      have ei : ii.isEmpty = false := by simp [ii,Series.tab,twoBlocks,hs]
      rw [leaf,ei]
      let head a j := numeral (v false u.1 a j u.2).val
      let top := stripe rows (fun a => stripe (payload a) (head a))
      let tail := (us.map fun z => encodedRow rows payload fun a j => v false z.1 a j z.2) ++
        encodedBank src rows payload (v true)
      have ex : xs = top::tail := by simp [xs,encodedBank,top,tail,head,Series.tab,hs,encodedRow]
      have eb : bank = Tree.fork top (Task.forest id tail) := by change Task.forest id xs = _; rw [ex]; rfl
      have topBound : top.count ≤ bank.count := by rw [eb]; change _ ≤ top.count + _ + 1; omega
      have pre := prependMask_fits h bank n emit env maskTime deck
        (he (pile 0 bank (pile 1 h deck)) _ ((hr.pile 1 h).pile 0 bank))
      have sc := widenHead_fits tag head rows payload (Task.forest id tail) env (pile 1 h deck)
      change Fits env widenHead (pile 0 (.fork n (.fork top (Task.forest id tail))) (pile 1 h deck))
        (pile 0 (.fork wide (.fork top (Task.forest id tail))) (pile 1 h deck))
        (700*(n.count+top.count+wide.count+1)) at sc
      rw [← eb] at sc
      have run := (kernel_bounded (w:=w) t η src dst lane inj rows payload width hw v env
        (pile 1 h deck) _ (hr.pile 1 h)).fits
      change Fits env (kernel p s m t oi ii) (pile 0 (.fork wide bank) (pile 1 h deck))
        (pile 0 (Task.forest id ys) (pile 1 h deck)) T at run
      have cmd := pre.join (underHeader_fits_at _ _ _ _ _ _ deck (sc.join run))
      exact cmd.mono (by omega)
  · intro i
    have hi := (hr.pile 0 (packet h xs)) i
    change (letters (pile 0 (packet h xs) deck) i).length + cost ≤ _
    change _ ≤ base+(h.count+bank.count+1) at hi
    omega

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear local volume and clocks for the packed correction leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters GeneratorSyntax InterchangeROMTable InterchangeROM

private theorem forest_upper {A : Type} (v : A → Tree) (l : List A) (B : ℕ)
    (h : ∀ a ∈ l, (v a).count ≤ B) : (Task.forest v l).count ≤ (B+1)*l.length + 1 := by
  induction l with
  | nil => simp [Tree.count]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hh := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [Task.forest_cons,Tree.count,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

private theorem stripe_upper {A : Type} (v : A → Tree) (rows : Series A) (B : ℕ)
    (h : ∀ a, (v a).count ≤ B) : (stripe rows v).count ≤ (B+1)*rows.count+1 := by
  rw [stripe_simple]
  exact forest_upper _ _ B (fun a _ => h a)

private theorem nested_upper {A : Type} {P : A → Type} (rows : Series A) (payload : (a : A) → Series (P a))
    (width B : ℕ) (hw : ∀ a, (payload a).count ≤ width) (v : (a : A) → P a → Tree)
    (hv : ∀ a j, (v a j).count ≤ B) :
    (stripe rows fun a => stripe (payload a) (v a)).count ≤ (B+3)*(rows.count*(width+1)+1) := by
  have hi (a : A) : (stripe (payload a) (v a)).count ≤ (B+1)*width+1 :=
    (stripe_upper _ _ _ (hv a)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hw a)) _)
  refine (stripe_upper _ _ _ hi).trans ?_
  nlinarith

private theorem numeral_count (k : ℕ) : (numeral k).count = 2*k+1 := by
  change size (tally k) = _
  rw [size_tally,tally_length]

theorem clock_le {A D : Type} {P : A → Type} {p s m : ℕ}
    (header : Tree) (maskTime : ℕ) (t : Raw.Tape) (η : A → Fin m → Bool)
    (src dst : Series (D × Fin s)) (lane : D → ℕ)
    (rows : Series A) (payload : (a : A) → Series (P a)) (width : ℕ) (hw : ∀ a, (payload a).count ≤ width)
    (v : Bool → D → (a : A) → P a → Fin s → ZMod (p+1)) :
    let ii := (twoBlocks src).tab (checkIndex lane)
    let oi := (twoBlocks dst).tab (checkIndex lane)
    let tag a := numeral (Raw.mask (η a)).val
    let xs := encodedBank src rows payload (v false) ++ encodedBank src rows payload (v true)
    localClock header (Task.forest id xs) (stripe rows tag) (broadcast rows payload tag)
      maskTime (kernelFactor p s m t oi ii * (rows.count*(width+1)+1)) ≤
      maskTime + 1200*header.count + linearFactor p s m t oi ii * (rows.count*(width+1)+1) := by
  intro ii oi tag xs
  let M := rows.count*(width+1)+1
  have hm : 1 ≤ M := by dsimp only [M]; omega
  have hr : rows.count ≤ M := by dsimp only [M] <;> nlinarith
  have len : xs.length = ii.length := by simp [xs,ii,twoBlocks,encodedBank,Series.tab]
  have hd (b : Bool) (u : D × Fin s) :
      (encodedRow rows payload fun a j => v b u.1 a j u.2).count ≤ (2*p+6)*M := by
    apply (nested_upper rows payload width (2*p+3) hw _ ?_).trans (by simp [M])
    intro a j
    rw [numeral_count]
    dsimp only
    have hp := ZMod.val_lt (v b u.1 a j u.2)
    omega
  have hx : (Task.forest id xs).count ≤ ((ii.length+1)*(2*p+8))*M := by
    have := forest_upper id xs ((2*p+6)*M) (by
      intro row hrow
      rcases List.mem_append.mp hrow with h|h
      all_goals
        obtain ⟨u,rfl⟩ := Series.elements _ _ _ |>.mp h
        apply hd)
    rw [len] at this
    apply this.trans
    nlinarith
  have htag (a : A) : (tag a).count ≤ 2*(2^m)+1 := by
    dsimp only [tag]; rw [numeral_count]
    have := (Raw.mask (η a)).isLt
    omega
  have hn := (stripe_upper tag rows _ htag).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)
  have hw' := nested_upper rows payload width _ hw (fun a _ => tag a) (fun a _ => htag a)
  change (broadcast rows payload tag).count ≤ _ * M at hw'
  change _ ≤ (2*2^m+1+1)*M+1 at hn
  dsimp only [localClock,linearFactor]
  change _ ≤ maskTime+1200*header.count+(_+1200*(_+4*2^m+9))*M
  change maskTime + _*M + 1200*(header.count + _ + _ + _ + 1) ≤ _
  nlinarith

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Collecting compiled native comparison stripes

One parked copy of the parent header serves every selected pair. The compiled
list of syntactic ranks determines the physical order of the output stripes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMaskCompile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMAddress Space CommonRegisters GeneratorSyntax LoomRegisters

private theorem height_bound (b n j : ℕ) (h : Header) (hj : j < n) :
    size (numeric b n j j,h) ≤ height b n h := by
  simp only [numeric,height,size_prod,size_tally,tally_length]
  omega

private theorem output_size (q : ℕ → Tree) (l : List ℕ) (cap : ℕ)
    (good : ∀ j ∈ l, (q j).count ≤ cap) : (Task.forest q l).count ≤ (cap+1)*l.length+1 := by
  induction l with
  | nil => simp [Task.forest,Tree.count]
  | cons j l ih =>
    have hc := good j (by simp)
    have hl := ih (fun i hi => good i (by simp [hi]))
    rw [Task.forest_cons,Tree.count,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

private theorem sameClock {A : Type} (v u : ℕ) (l : List A) :
    seriesClock v (fun _ : A => u) l = (45*v+u+7)*l.length+60*v+10 := by
  simp [seriesClock,costSum,List.map_const',Nat.mul_comm]

/-- All field computations have the same input header. A large encoded
header polynomial is paid once per field in time and once total in space. -/
theorem collect_bounded (kernel : Cmd) (K d : ℕ) :
    ∃ C D : ℕ, ∀ b n (ranks : List ℕ) (h : Header) (y : ℕ → Tree) N env deck base,
      DeckCap base deck → (∀ j ∈ ranks, j < n) → (∀ j ∈ ranks, (y j).count ≤ 4*N+1) →
      (∀ j ∈ ranks, ∀ dr,
        let z := desc (numeric b n j j,h)
        Fits env kernel (pile 0 (send z) dr) (pile 0 (y j) dr) (K*(N+(size z+1)^d+1))) →
      let U := C*(N+(height b n h+1)^D+1)
      BoundedFits env (collect kernel b n ranks) (pile 0 (send h) deck)
        (pile 0 (Task.forest y ranks) deck)
        ((45*size h+U+7)*ranks.length+60*size h+10)
        (base+60*size h+(4*N+2)*ranks.length+U+11)
        (60*size h+U+10) := by
  obtain ⟨C,D,child⟩ := compiled_bounded kernel K d
  refine ⟨C,D,?_⟩
  intro b n ranks h y N env deck base hd valid output scan
  let U := C*(N+(height b n h+1)^D+1)
  let op (j : ℕ) := compiled kernel (numeric b n j j)
  let val : {j // j ∈ ranks} → ℕ := Subtype.val
  have runChild (j : {j // j ∈ ranks}) dr s (hs : DeckCap s dr) :
      BoundedFits env (op (val j)) (pile 0 (send h) dr) (pile 0 (y (val j)) dr) U (s+U) U := by
    have run := child (numeric b n j j) h (y j) N env dr s hs (scan j j.property dr)
    have le := height_bound b n j h (valid j j.property)
    have pay : C*(N+(size (numeric b n j j,h)+1)^D+1) ≤ U :=
      Nat.mul_le_mul_left _ (by gcongr)
    exact run.mono pay (Nat.add_le_add_left pay s) pay
  have all := series_bounded_at (op ∘ val) (send h) (y ∘ val) (fun _ => U) U U env runChild
    ranks.attach deck base hd
  have mapRanks : ranks.attach.map val = ranks := by simp [val]
  rw [← InterchangeROM.series_map, mapRanks] at all
  have forestRank : Task.forest (y ∘ val) ranks.attach = Task.forest y ranks := by
    calc
      _ = Task.forest y (ranks.attach.map val) := (Task.forest_map ..).symm
      _ = _ := congrArg (Task.forest y) mapRanks
  rw [forestRank,sameClock,List.length_attach] at all
  have vol := output_size y ranks (4*N+1) output
  change (Task.forest y ranks).count ≤ (4*N+2)*ranks.length+1 at vol
  exact all.mono le_rfl (by change base+60*size h+_+U+10 ≤ _; omega) le_rfl

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Adopt.tab_one _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From three-way comparison marks to the repair ROM mask

A field order can be any permutation of the main comparisons. The committed
bit number for each physical position is an explicit entry in the instruction.
Only a greater-than comparison sets its bit in the little-endian sign mask.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax

private theorem comparisonMark_inj : Function.Injective comparisonMark := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

private theorem tab_getD {K A : Type} (s : Series K) (v : K → A) (d : A) (i : Fin s.count) :
    (s.tab v).getD i.val d = v (s.follow i) := by
  have h : i.val < (s.tab v).length := by simp
  rw [List.getD_eq_getElem _ _ h, s.get v i h, Series.index_symm]

theorem maskValue_tab {m : ℕ} (order : Series (Fin m)) (v : Fin m → Ordering) :
    maskValue (order.tab Fin.val) (order.tab (comparisonCode ∘ v)) =
      (Raw.mask (fun j => decide (v j = .gt))).val := by
  change _ = (finFunctionFinEquiv (fun j : Fin m => finTwoEquiv.symm (decide (v j = .gt))) : ℕ)
  rw [finFunctionFinEquiv_apply,maskValue,Series.card,← Fin.sum_univ_eq_sum_range]
  simp_rw [tab_getD]
  calc
    _ = ∑ j : Fin m, (if (comparisonCode ∘ v) j = 2 then 1 else 0) * 2^j.val :=
      order.index.symm.sum_comp (fun j => (if (comparisonCode ∘ v) j = 2 then 1 else 0) * 2^j.val)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      cases h : v j <;> simp [h,comparisonCode,finTwoEquiv]

theorem comparisonTable_correct {m : ℕ} (order : Series (Fin m)) (v : Fin m → Ordering) :
    let t := comparisonTable (order.tab Fin.val)
    let u := stripe order (comparisonMark ∘ comparisonCode ∘ v)
    let y := numeral (Raw.mask (fun j => decide (v j = .gt))).val
    RegisterLookup.read t u = y ∧ (u,y) ∈ t := by
  have all (a : Fin 3) : a ∈ ([0,1,2] : List (Fin 3)) := by fin_cases a <;> decide
  have h := literal_correct ([0,1,2] : List (Fin 3)) (order.tab Fin.val).length comparisonMark
    comparisonMark_inj (fun w => numeral (maskValue (order.tab Fin.val) w))
    (order.tab (comparisonCode ∘ v)) (by simp) (fun a _ => all a)
  rw [maskValue_tab] at h
  simpa only [comparisonTable,Series.tab,Task.forest_map,stripe_simple,Function.comp_def] using h

theorem direction_flag {A : Type} [LinearOrder A] (early late : A) :
    decide (InterchangeSpectralStep.direction early late = .gt) = decide (late < early) := by
  rcases lt_trichotomy early late with h | h | h
  · simp [InterchangeSpectralStep.direction,h,ne_of_lt h,not_lt_of_gt h]
  · simp [InterchangeSpectralStep.direction,h]
  · simp [InterchangeSpectralStep.direction,h,ne_of_gt h,not_lt_of_gt h]

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMaskRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling the persistent mask row from individual direction rows

The physical input and output are banks of whole address streams. Each input
stream contains a single three-way comparison at every address. One four-register
program combines them into the singleton stream containing the little-endian sign
mask at every address. Its coefficient is computable from the layout and its
linear clock is independent of the number of addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair GeneratorSyntax LoomRegisters Space

private theorem mapResult {s : List (Tree × Tree)} {x y : Tree} (hm : (x,y) ∈ s) (f : Tree → Tree) :
    RegisterLookup.read (s.map fun kv => (kv.1, f kv.2)) x = f (RegisterLookup.read s x) := by
  induction s with
  | nil => cases hm
  | cons kv s ih =>
    simp only [List.map_cons,RegisterLookup.read]
    by_cases h : kv.1 = x
    · simp [h]
    · simp only [h,ite_false, if_false]
      exact ih ((List.mem_cons.mp hm).resolve_left fun e => h (congrArg Prod.fst e).symm)

theorem maskResult_correct {m : ℕ} (cols : Series (Fin m)) (v : Fin m → Ordering) :
    let t := maskResultTable (cols.tab Fin.val)
    let p := stripe cols (comparisonMark ∘ comparisonCode ∘ v)
    let q := stripe (Series.natural 1) (fun _ => numeral (Raw.mask (fun j => decide (v j = .gt))).val)
    RegisterLookup.read t p = q ∧ (p,q) ∈ t := by
  have h := comparisonTable_correct cols v
  exact ⟨(mapResult h.2 (fun t => Tree.fork t (.atom false))).trans
    (congrArg (fun t => Tree.fork t (.atom false)) h.1),List.mem_map.mpr ⟨_,h.2,rfl⟩⟩

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (rows_le_clock)

/-- The designated existing input field supplies the row-count scaffold. -/
theorem maskRows_bounded {m : ℕ} {A : Type} (cols : Series (Fin m)) (rows : Series A)
    (k : Fin m) (v : A → Fin m → Ordering) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let pos := cols.tab Fin.val
    let D := maskRowsFactor pos * (rows.count+1)
    BoundedFits env (maskRowsCommand (cols.explore.idxOf k) pos)
      (pile 0 (stripe cols (fun j => stripe rows fun a => comparisonMark (comparisonCode (v a j)))) r)
      (pile 0 (stripe (Series.natural 1) (fun _ => stripe rows fun a =>
        numeral (Raw.mask (fun j => decide (v a j = .gt))).val)) r) D (base+D) D := by
  let pos := cols.tab Fin.val
  let tab := maskResultTable pos
  let src (a : A) := comparisonMark ∘ comparisonCode ∘ v a
  let dst (a : A) (_ : Fin 1) := numeral (Raw.mask (fun j => decide (v a j = .gt))).val
  have pair (a : A) : RegisterLookup.read tab (stripe cols (src a)) = stripe (Series.natural 1) (dst a) ∧
      (stripe cols (src a),stripe (Series.natural 1) (dst a)) ∈ tab := maskResult_correct cols (v a)
  have vol (a : A) := rows_le_clock (pair a).2
  have letter {K : Type} (s : Series K) (f : K → Tree) (j : K) : (f j).count ≤ (stripe s f).count := by
    rw [stripe_simple]
    exact count_le_forest f (s.complete j)
  have run := aligned_linear cols (Series.natural 1) rows k src dst (RegisterTable.command tab)
    (2*RegisterTable.cost tab) 1 (by decide)
    (fun a j => by have h := letter cols (src a) j; have hsize := vol a; omega)
    (fun a j => by have h := letter (Series.natural 1) (dst a) j; have hsize := vol a; omega)
    (fun a env r base hd => by
      have one := RegisterTable.run_lookup _ _ _ (pair a).2 (pair a).1 env r
      have h := vol a
      exact (BoundedFits.of_fits one (cap := base+2*RegisterTable.cost tab) (depth := 2*RegisterTable.cost tab)
        (fun i => by have hj := hd.pile 0 (stripe cols (src a)) i; omega)
        (by omega)).mono (by omega) (by omega) (by omega)) env r base hr
  simpa only [maskRowsCommand,maskRowsFactor,Series.card,Series.count_natural,Nat.mul_one,src,dst,tab,pos,
    Function.comp_def] using run

theorem maskRow_bounded {m : ℕ} {A : Type} (cols : Series (Fin m)) (rows : Series A)
    (k : Fin m) (v : A → Fin m → Ordering) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let pos := cols.tab Fin.val
    let D := maskRowFactor pos * (rows.count+1)
    BoundedFits env (maskRowCommand (cols.explore.idxOf k) pos)
      (pile 0 (stripe cols (fun j => stripe rows fun a => comparisonMark (comparisonCode (v a j)))) r)
      (pile 0 (stripe rows fun a => numeral (Raw.mask (fun j => decide (v a j = .gt))).val) r)
      D (base+D) D := by
  let pos := cols.tab Fin.val
  let out (a : A) := numeral (Raw.mask (fun j => decide (v a j = .gt))).val
  let C := RegisterTable.cost (maskResultTable pos)
  let F := maskRowsFactor pos
  let V := rows.count+1
  let word := stripe rows out
  let bank := Tree.fork word (.atom false)
  have hx (a : A) : (out a).count ≤ C := by
    have z := rows_le_clock (maskResult_correct cols (v a)).2
    change _ + (Tree.fork (out a) (.atom false)).count + 1 ≤ C at z
    simp only [Tree.count] at z
    omega
  have vol := stripe_size rows out C hx
  have bankSize : bank.count ≤ (C+4)*V := by
    change (stripe rows out).count + 1 + 1 ≤ (C+4) * (rows.count+1)
    nlinarith
  have left := maskRows_bounded cols rows k v env r base hr
  have right := cell_fits id [word] 0 word rfl env r
  change Fits env (cellCommand 0) (pile 0 bank r) (pile 0 word r) (90*bank.count) at right
  let D := (F+100*(C+4)+3)*V
  have hV : 1 ≤ V := Nat.le_add_left 1 rows.count
  have resources : D = F*V+100*((C+4)*V)+3*V := by dsimp [D] <;> ring
  have hcap := BoundedFits.of_fits right (cap := base+D) (depth := D)
    (fun i => by have hj := hr.pile 0 bank i; omega) (by omega)
  have call := (left.mono le_rfl (cap' := base+D) (by change base+F*V ≤ _; omega)
    (depth' := F*V) le_rfl).join hcap (by omega)
  exact call.mono (by change F*V+90*bank.count+2 ≤ D; omega) le_rfl le_rfl

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskEmit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the persistent repair mask directly from the parent header

The rank list selects native slots. The bit-position list selects where the
corresponding three-way comparisons contribute to the repair lookup index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMaskCompile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port Space CommonRegisters GeneratorSyntax InterchangeROMAddress
  InterchangeROMTable InterchangeROMRepair InterchangeROMRepair.Physical

/-- The input is the bare native header. The output is a single stream of
little-endian repair indices, in the exact original order of the addresses. -/
theorem emit_bounded :
    ∃ C D : ℕ, ∀ {J : Type} [DecidableEq J] {n b m : ℕ} (ord : J ≃ Fin n)
      (cols : Series (Fin m)) (chooseSlot : Fin m → J) (scaffold : Fin m) (P G B : Tape)
      (_ : 2 ≤ b) (_ : solid P) (_ : solid G) (_ : solid B) (f : ℕ) (env : Env) deck base,
      DeckCap base deck →
      let ranks := cols.tab fun j => (ord (chooseSlot j)).val
      let bits := cols.tab Fin.val
      let rows := arrays ord (line b f) P G B
      let h := header f P G B
      let w := price C D b n m h bits rows.count
      BoundedFits env (emit b n ranks (cols.explore.idxOf scaffold) bits)
        (pile 0 (send h) deck) (pile 0 (stripe rows fun a =>
          numeral (Raw.mask (fun j => decide (number (a.2.2.2.1 (chooseSlot j)) <
            number (a.2.1 (chooseSlot j))))).val) deck) w (base+w) w := by
  obtain ⟨K,scanner⟩ := Mask.scanner_native
  obtain ⟨C,D,collects⟩ := collect_bounded Mask.scanner K 2
  refine ⟨C,D,?_⟩
  intro J dec n b m ord cols chooseSlot scaffold P G B hb hp hg hs f env deck base hd
  let rows := arrays ord (line b f) P G B
  let rank (j : Fin m) := (ord (chooseSlot j)).val
  let ranks := cols.tab rank
  let bits := cols.tab Fin.val
  let h := header f P G B
  let N := rows.count
  let y (j : ℕ) : Tree := if hj : j<n then Mask.maskRow (b:=b) ord P G B f (ord.symm ⟨j,hj⟩)
    else .atom false
  let tag (a : Keys P G B J (Block b f)) (j : Fin m) :=
    InterchangeSpectralStep.direction (number (a.2.1 (chooseSlot j))) (number (a.2.2.2.1 (chooseSlot j)))
  have legit (j : ℕ) (hj : j ∈ ranks) : j < n := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
    exact (ord (chooseSlot a)).isLt
  have volume (j : ℕ) (hj : j ∈ ranks) : (y j).count ≤ 4*N+1 := by
    rw [show y j = _ from dite_eq_left (legit j hj)]
    apply (stripe_size _ _ 3 _).trans (by simp [N,rows,Nat.mul_comm])
    intro a
    have small (s : Ordering) : (Mask.mark s).count ≤ 3 := by cases s <;> decide
    exact small _
  have scan (j : ℕ) (hj : j ∈ ranks) (dr : Deck) :
      let z := desc (numeric b n j j,h)
      Fits env Mask.scanner (pile 0 (send z) dr) (pile 0 (y j) dr) (K*(N+(size z+1)^2+1)) := by
    have hjn := legit j hj
    have out := scanner ord (ord.symm ⟨j,hjn⟩) P G B hb hp hg hs f env dr
    simpa only [Equiv.apply_symm_apply,Mask.parameter,y,dite_eq_left hjn] using out
  have left := collects b n ranks h y N env deck base hd legit volume scan
  have forest : Task.forest y ranks =
      stripe cols (fun j => stripe rows fun a => comparisonMark (comparisonCode (tag a j))) := by
    rw [stripe_simple]
    change Task.forest y (cols.explore.map rank) = _
    rw [Task.forest_map]
    congr 1
    funext j
    simp [y,rank,Mask.maskRow,rows,tag]
  rw [forest] at left
  have right := maskRow_bounded cols rows scaffold tag env deck base hd
  simp_rw [show ∀ (a : Keys P G B J (Block b f)) j, decide (tag a j = .gt) =
      decide (number (a.2.2.2.1 (chooseSlot j)) < number (a.2.1 (chooseSlot j))) from
      fun a j => direction_flag _ _] at right
  let U := C*(N+(height b n h+1)^D+1)
  let V := maskRowFactor bits*(N+1)
  let W := price C D b n m h bits N
  have len : ranks.length = m := by simp [ranks,Series.card]
  change BoundedFits env _ _ _ ((45*size h+U+7)*ranks.length+60*size h+10)
    (base+60*size h+(4*N+2)*ranks.length+U+11) (60*size h+U+10) at left
  change BoundedFits env _ _ _ V (base+V) V at right
  rw [len] at left
  have lcap : base+60*size h+(4*N+2)*m+U+11 ≤ base+W := by
    dsimp only [W,price]; dsimp only [U,V] at *; omega
  have rcap : V ≤ W := by dsimp only [W,price,V]; omega
  have reserve : (60*size h+U+10)+1 ≤ W := by dsimp only [W,price,U]; omega
  have out := (left.mono le_rfl lcap le_rfl).join
    (right.mono le_rfl (Nat.add_le_add_left rcap base) rcap) reserve
  change BoundedFits env _ _ _ W (base+W) W
  apply out.mono _ le_rfl le_rfl
  dsimp only [W,price,U,V]
  omega

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionNative
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native sign-dependent Hermite leaf from a raw selected repair table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port Space CommonRegisters GeneratorSyntax InterchangeROMAddress
  InterchangeROMTable InterchangeROM InterchangeROMMaskCompile

/-- The only external input at a data address is its compact native header.
A physical comparison reads the specified slot ranks, the result is duplicated
over the variable payload, and the selected two-by-two correction acts on all
payload symbols. -/
theorem nativeLeaf_bounded :
    ∃ C E : ℕ, ∀ {J D : Type} [DecidableEq J] [Fintype D] [DecidableEq D]
      {n b m p s w : ℕ} (ord : J ≃ Fin n) (cols : Series (Fin m))
      (chooseSlot : Fin m → J) (k : Fin m) (P G B : Tape) (_ : 2 ≤ b)
      (_ : solid P) (_ : solid G) (_ : solid B) (f : ℕ) (t : Raw.Tape)
      (src dst : Series (D × Fin s)) (lane : D → ℕ) (_ : Function.Injective lane)
      {Y : Keys P G B J (Block b f) → Type} (payload : (a : _) → Series (Y a))
      (width : ℕ) (_ : ∀ a, (payload a).count ≤ width)
      (v : Bool → D → (a : _) → Y a → Fin s → ZMod (p+1)) (env : Env) deck base,
      DeckCap base deck →
      let ranks := cols.tab fun j => (ord (chooseSlot j)).val
      let pos := cols.tab Fin.val
      let ii := (twoBlocks src).tab (checkIndex lane)
      let oi := (twoBlocks dst).tab (checkIndex lane)
      let rows := arrays ord (line b f) P G B
      let h := header f P G B
      let charge := _root_.OAI.Computability.NearSquareRoot.InterchangeROMMaskCompile.price C E b n m h pos rows.count + 1200*size h +
        linearFactor p s m t oi ii * (rows.count*(width+1)+1)
      let out := correctValue (w:=w) t (sign chooseSlot) v
      let xs := encodedBank src rows payload (v false) ++ encodedBank src rows payload (v true)
      let ys := encodedBank dst rows payload (out false) ++ encodedBank dst rows payload (out true)
      BoundedFits env (nativeLeaf b n ranks (cols.explore.idxOf k) pos p s m t oi ii)
        (pile 0 (packet (send h) xs) deck) (pile 0 (packet (send h) ys) deck)
        charge (base+2*charge) charge := by
  obtain ⟨C,E,emitRuns⟩ := emit_bounded
  refine ⟨C,E,?_⟩
  intro J D decJ finD decD n b m p s w ord cols chooseSlot k P G B hb hP hG hB f t
    src dst lane inj Y payload width hw v env deck base hr ranks pos ii oi rows h charge out xs ys
  let time := _root_.OAI.Computability.NearSquareRoot.InterchangeROMMaskCompile.price C E b n m h pos rows.count
  have result := leaf_bounded (w:=w) (send h) (emit b n ranks (cols.explore.idxOf k) pos)
    time t (sign chooseSlot) src dst lane inj rows payload width hw v env
    (fun d z hd => (emitRuns ord cols chooseSlot k P G B hb hP hG hB f env d z hd).fits)
    deck base hr
  have c := clock_le (send h) time t (sign chooseSlot) src dst lane rows payload width hw v
  exact result.mono c (Nat.add_le_add_left (Nat.mul_le_mul_left 2 c) base) c

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable row-linear clock for the persistent repair mask -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMMaskCompile

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port Space CommonRegisters GeneratorSyntax InterchangeROMAddress
  InterchangeROMTable InterchangeROMRepair InterchangeROMRepair.Physical

theorem price_bound (C D b n m : ℕ) (h : Header) (pos : List ℕ) (N : ℕ) :
    price C D b n m h pos N ≤ factor C m pos * (N+(height b n h+1)^(D+1)+1) := by
  let u := height b n h+1
  let V := N+u^(D+1)+1
  have one : 1 ≤ V := Nat.le_add_left _ _
  have posu : 0 < u := by dsimp [u]; omega
  have grow : u^D ≤ u^(D+1) := Nat.pow_le_pow_right posu (Nat.le_succ D)
  have hu : u ≤ u^(D+1) := by simpa only [pow_one] using
    (Nat.pow_le_pow_right posu (by omega : 1 ≤ D+1))
  have len : size h ≤ V := by dsimp only [V]; dsimp only [u,height] at hu; dsimp only [u,height]; omega
  have vu : N+u^D+1 ≤ V := by dsimp only [V]; omega
  have vn : N+1 ≤ V := by dsimp only [V]; omega
  have cost := Nat.mul_le_mul_left C vu
  have term : 45*size h + C*(N+u^D+1)+7 ≤ (52+C)*V := by
    rw [Nat.add_mul]
    omega
  calc
    _ ≤ ((52+C)*V)*m + 60*V + (6*V)*m + C*V + maskRowFactor pos*V + 20*V := by
      unfold price
      change (45*size h+C*(N+u^D+1)+7)*m + _ + _ + _ + _ + _ ≤ _
      gcongr <;> omega
    _ = _ := by unfold factor; change _ = _*V; ring

private theorem double_header (b n j : ℕ) (h : Header) (hj : j<n) :
    height b n h+1 ≤ 2*(size (Mask.parameter b n j,h)+1) := by
  simp only [height,Mask.parameter,numeric,size_prod,size_tally,tally_length]
  omega

/-- Admissible tapes absorb the full header polynomial into their native
address volume. The constant A depends only on the degree. -/
theorem price_le (D : ℕ) :
    ∃ A : ℕ, ∀ (C m : ℕ) (bits : List ℕ) {J : Type} [DecidableEq J] {n b : ℕ}
      (ord : J ≃ Fin n) (_ : J) (P G B : Tape) (_ : 2 ≤ b)
      (_ : ∀ k ∈ P ++ G ++ B, 2 ≤ k ∧ k ≤ b) (f : ℕ),
      let rows := arrays ord (line b f) P G B
      price C D b n m (header f P G B) bits rows.count ≤ linearFactor C D A b n m bits*rows.count := by
  obtain ⟨A,sh⟩ := Mask.shape_power (D+1)
  refine ⟨A,?_⟩
  intro C m bits J dec n b ord slot P G B hb ok f
  let h := header f P G B
  let rows := arrays ord (line b f) P G B
  let N := rows.count
  let j := (ord slot).val
  let u := size (Mask.parameter b n j,h)+1
  let F := ((4*b+8*n+24)^(D+1)*A)
  have hs : u^(D+1) ≤ F*N := sh ord slot P G B hb ok f
  have nh : N>0 := by
    by_contra! z
    have zero : N=0 := by omega
    have pos : 0<u^(D+1) := Nat.pow_pos (by dsimp [u]; omega)
    simp [zero] at hs
  have h2 := double_header b n j h (ord slot).isLt
  have hh := (Nat.pow_le_pow_left h2 (D+1)).trans (show (2*u)^(D+1) ≤ 2^(D+1)*(F*N) by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ hs)
  have bound := price_bound C D b n m h bits N
  apply bound.trans
  unfold linearFactor
  rw [Nat.mul_assoc,Nat.add_mul]
  apply Nat.mul_le_mul_left
  change N+_+1 ≤ (2^(D+1)*F)*N+2*N
  rw [Nat.mul_assoc]
  omega

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedIndices
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The recorded order of the two sign-correction blocks. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Strip InterchangeROMTable

theorem indices_typed (l s : ℕ) :
    (Correction.twoBlocks (checkSeries l s)).tab (checkIndex Fin.val) = indices l s := by
  simp only [Correction.twoBlocks, Series.tab, checkSeries, Series.via, Series.natural, Series.fixed,
    List.map_append, List.map_map, indices]
  have h : (List.finRange (l*s)).map Fin.val = List.range (l*s) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp
  rw [← h]
  simp only [List.map_map]
  rfl

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed forward and reverse sweeps on both auxiliary check banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM GeneratorSyntax InterchangeSpectralRequest InterchangeSpectralFibre

open Physical (Positions directions Allowance Bank sweep)

theorem slots_eq (a m : ℕ) (inv : Bool) : (order a m inv).map Fin.val = slots a m inv := by
  have e : ((List.finRange m).map (Interchange.RepairSchedule.mainSlots a m)).map Fin.val = (List.range m).map (a+·) := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range]
      rfl
  cases inv with
  | false => exact e
  | true => exact (List.map_reverse).trans (congrArg List.reverse e)

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionCanonical
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two-bank correction on the canonical packed repair layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Correction

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port Space CommonRegisters GeneratorSyntax InterchangeROMAddress
  InterchangeROMTable InterchangeROM

theorem encodedBank_packed {a m b f p l s : ℕ} {P G S : Tape} {D : Type}
    (rows : Series (Positions P G S a m b f)) (pay : Series D)
    (x : Bank (ZMod (p+1)) (Fin l) (Positions P G S a m b f × D) (Fin s)) :
    encodedBank (Selected.checkSeries l s) rows (fun _ => pay) (fun u k j => x u (k,j)) =
      SweepBank.packed rows pay x := by
  simp only [encodedBank,Selected.checkSeries,Series.tab,Series.via,Series.natural,Series.fixed,
    List.map_map,SweepBank.packed,LocalTable.Lift.bank,LocalTable.Lift.render,List.ofFn_eq_map]
  rfl

theorem packed_bounded :
    ∃ C E H : ℕ, ∀ {a m b f p l s w : ℕ} [Fact (p+1).Prime] [NeZero b]
      (_ : 2 ≤ b) (_ : 0 < m) (P G S : Tape) (_ : ∀ j ∈ P ++ G ++ S, 2 ≤ j ∧ j ≤ b)
      (t : Raw.Tape) {D : Type} (pay : Series D) (width : ℕ) (_ : pay.count ≤ width)
      (x y : Bank (ZMod (p+1)) (Fin l) (Positions P G S a m b f × D) (Fin s))
      (env : Env),
      let h := send (header f P G S)
      let rows := SweepBank.layout P G S a m b f
      let js := Selected.indices l s
      let price := nativeFactor C E H b a p l s m t * (rows.count*(width+1)+1)
      let op := applyTag (Raw.decode p w s m t) (flags ∘ Prod.fst)
      SweepBank.Run env (nativeLeaf b (a+m+a) ((List.range m).map (a+·)) 0
        (List.range m) p s m t js js) (packet h (SweepBank.packed rows pay x ++ SweepBank.packed rows pay y))
        (packet h (SweepBank.packed rows pay (op false x y) ++ SweepBank.packed rows pay (op true x y)))
        ⟨price,2*price,price⟩ := by
  obtain ⟨C,E,native⟩ := nativeLeaf_bounded
  obtain ⟨H,shape⟩ := InterchangeROMMaskCompile.price_le E
  refine ⟨C,E,H,?_⟩
  intro a m b f p l s w prime nz hb hm P G S ok t D pay width hw x y env h rows js price op deck base hr
  let ord := Equiv.refl (Fin (a+m+a))
  let slot := Interchange.RepairSchedule.mainSlots a m
  let cols := Series.natural m
  let src := Selected.checkSeries l s
  let data (o : Bool) (d : Fin l) (z : Positions P G S a m b f) (j : D) := (if o then y else x) d (z,j)
  have hp : solid P := fun i hi => (ok i (by simp [hi])).1
  have hg : solid G := fun i hi => (ok i (by simp [hi])).1
  have hs : solid S := fun i hi => (ok i (by simp [hi])).1
  let k : Fin m := ⟨0,hm⟩
  have res := native (p:=p) (w:=w) ord cols slot k P G S hb hp hg hs f t src src
    Fin.val Fin.val_injective (fun _ => pay) width (fun _ => hw) data env deck base hr
  have rank : cols.tab (fun j => (ord (slot j)).val) = (List.range m).map (a+·) := by
    have r := SweepBank.slots_eq a m false
    change (((List.finRange m).map slot).map Fin.val) = _ at r
    rw [List.map_map] at r
    exact r
  have bits : cols.tab Fin.val = List.range m := by
    change (List.finRange m).map Fin.val = _
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp
  have zero : cols.explore.idxOf k = 0 := List.idxOf_finRange k
  have indices : (twoBlocks src).tab (checkIndex Fin.val) = js := Selected.indices_typed l s
  have out (o : Bool) : correctValue (w:=w) t (sign (b:=b) (f:=f) slot) data o =
      (fun d z j => op o x y d (z,j)) := by rfl
  dsimp only at res
  rw [rank,bits,zero,indices] at res
  rw [out,out] at res
  change BoundedFits env _ (pile 0 (packet h
    (encodedBank src rows (fun _ => pay) (fun d z j => x d (z,j)) ++
    encodedBank src rows (fun _ => pay) (fun d z j => y d (z,j)))) deck)
    (pile 0 (packet h (encodedBank src rows (fun _ => pay) (fun d z j => op false x y d (z,j)) ++
    encodedBank src rows (fun _ => pay) (fun d z j => op true x y d (z,j)))) deck) _ _ _ at res
  simp only [src,encodedBank_packed] at res
  let mask := InterchangeROMMaskCompile.price C E b (a+m+a) m (header f P G S) (List.range m) rows.count
  let L := InterchangeROMMaskCompile.linearFactor C E H b (a+m+a) m (List.range m)
  have hM : mask ≤ L*rows.count := shape C m (List.range m) ord (slot k) P G S hb ok f
  have hsize : size (header f P G S) ≤ mask := by dsimp only [mask,InterchangeROMMaskCompile.price]; omega
  let M := rows.count*(width+1)+1
  have rM : rows.count ≤ M := by dsimp only [M] <;> nlinarith
  have hL := hM.trans (Nat.mul_le_mul_left L rM)
  have clk : mask+1200*size (header f P G S)+linearFactor p s m t js js*M ≤ price := by
    change _ ≤ (1201*L+linearFactor p s m t js js)*M
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  exact res.mono clk (Nat.add_le_add_left (Nat.mul_le_mul_left 2 clk) base) clk

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionSelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of the selected correction instruction on its two packed banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port Space
  InterchangeROMAddress InterchangeROM Interchange.Template

/-- On the actual selected instruction, the compact header is preserved and
both packed check banks receive their tag-dependent Hermite matrices. -/
theorem correct_transition_q684_oai :
    ∃ C E H : ℕ, ∀ (x : Data) [Fact (x.modulusIndex+1).Prime] [NeZero x.b]
      {j threshold : ℕ} (_ : Data.Valid j threshold x) (P G S : Tape)
      (_ : ∀ k ∈ P ++ G ++ S, 2 ≤ k ∧ k ≤ x.b) (f : ℕ) {D : Type}
      (pay : Series D) (width : ℕ) (_ : pay.count ≤ width)
      (u v : x.Short P G S f D) (env : Env),
      let h := send (header f P G S)
      let rows := SweepBank.layout P G S x.a x.m x.b f
      let price := correctFactor C E H x * InterchangeROMStageVolume.mass h rows.count width
      let op := applyTag x.spec (flags ∘ Prod.fst)
      SweepBank.Run env (commands x .correct)
        (packet h (SweepBank.packed rows pay u ++ SweepBank.packed rows pay v))
        (packet h (SweepBank.packed rows pay (op false u v) ++ SweepBank.packed rows pay (op true u v)))
        ⟨price,price,price⟩ := by
  obtain ⟨C,E,H,run⟩ := Correction.packed_bounded
  refine ⟨C,E,H,?_⟩
  intro x prime nz j threshold valid P G S ok f D pay width hw u v env h rows price op d base hd
  have hm : 2 ≤ x.m := valid.1.2.2.2.2.2.1
  have out := run (w:=Raw.rowCount x.m) (Data.radix_gt_one valid) (by omega : 0 < x.m)
    P G S ok x.repair pay width hw u v env d base hd
  let K := Correction.nativeFactor C E H x.b x.a x.modulusIndex x.labels (checks x) x.m x.repair
  let M := rows.count*(width+1)+1
  have hM : M ≤ InterchangeROMStageVolume.mass h rows.count width := by
    unfold M InterchangeROMStageVolume.mass
    omega
  have charge : 2*(K*M) ≤ price := by
    change _ ≤ 2*K*_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left K hM)
  have child : K*M ≤ price := (by omega : K*M ≤ 2*(K*M)).trans charge
  exact out.mono child (Nat.add_le_add_left charge base) child

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.correct_transition_q684_oai := @OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.correct_transition_q684_oai
