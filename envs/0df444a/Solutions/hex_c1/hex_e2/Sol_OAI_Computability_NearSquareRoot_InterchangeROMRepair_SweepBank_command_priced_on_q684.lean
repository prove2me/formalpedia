-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.command_priced_on_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:36:58.930317+00:00
-- url     : https://prove2.me/submissions/f742cd51-1dd3-4e18-85a4-f0413db96d4a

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
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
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
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.Logic.Equiv.Defs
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024
import Theorems.hex_3b.hex_96.Thm_OAI_Computability_NearSquareRoot_InterchangeROMRepair_Sweep_native_cost_le_q684
import Theorems.hex_d5.hex_49.Thm_OAI_Computability_NearSquareRoot_InterchangeROMRepair_Sweep_packed_trees_q684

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
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTailBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Batching successive full-stream recursive interchanges

A single control loop consumes a forest of physical headers, one per call.
It keeps the remaining headers on register one and hands the only copy of the
current payload to the child. Each header crosses between registers twice
over the entire batch. The right-hand jump reuses the loop's continuation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeBatch

open IntegerMultiplication IntegerMultiplication.Code Space

private theorem run_loop {X : Type*} (header payload reply : X → Tree)
    (time : X → ℕ) (invoke : Cmd) (env : Env) (V H S D : ℕ)
    {x y : Tree} {qs : List X} (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (hsize : (headers header qs).count ≤ H)
    (child : ∀ q ∈ qs, ∀ d base, DeckCap base d →
      BoundedFits (loop invoke :: env) invoke
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q) (base + S) D)
    (r : Code.Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits (loop invoke :: env) (loop invoke)
      (pile 1 (headers header qs) (pile 0 x r)) (pile 0 y r)
      ((qs.map time).sum + 60*(headers header qs).count)
      (base + dataSpace V H S) (returnSpace H D) := by
  have hw : V + 100*(H+1) ≤ dataSpace V H S := le_max_left ..
  have hc : H + S ≤ dataSpace V H S := le_max_right ..
  have rd : 100*(H+1) ≤ returnSpace H D := le_max_left ..
  have cd : D+1 ≤ returnSpace H D := le_max_right ..
  induction chain with
  | nil x =>
    have raw := hr.pile 0 x
    have tag := raw.pile 1 (.atom false)
    refine (BoundedFits.bit (c := fun _ => .pass) (b := false)
      (BoundedFits.pass (raw.mono (by omega)))
      (tag.mono (by simp only [Tree.count]; omega)) (by omega)).mono ?_ le_rfl le_rfl
    simp [headers,Tree.count]
  | @cons q qs y rest ih =>
    let tail := headers header qs
    let Γ := loop invoke :: env
    let cap := base + dataSpace V H S
    have ht : (header q).count + tail.count + 1 ≤ H := by
      simpa only [headers, Task.forest_cons, Tree.count, tail] using hsize
    have hv := hx q List.mem_cons_self
    have Htail : (headers header qs).count ≤ H := by change tail.count ≤ H; omega
    have next := ih (fun k hk => hx k (List.mem_cons_of_mem _ hk)) hy Htail
      (fun k hk => child k (List.mem_cons_of_mem _ hk))
    have saved := hr.pile 1 tail
    have call := child q List.mem_cons_self _ _ saved
    have call' := call.mono le_rfl (show base + tail.count + S ≤ cap by dsimp [cap]; omega) le_rfl
    have rr := (hr.pile 0 (payload q)).pile 1 tail
    have loaded := rr.pile 1 (header q)
    have shell := (hr.pile 0 (payload q)).pile 1 (.fork (header q) tail)
    have trans : Fits Γ prepare (pile 1 (header q) (pile 1 tail (pile 0 (payload q) r)))
        (pile 0 (.fork (header q) (payload q)) (pile 1 tail r)) (42*(header q).count+3) := by
      have mv := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
        (header q) Γ (pile 1 tail (pile 0 (payload q) r))
      have close := fits_pack (header q) (payload q) (pile 1 tail r) 0 Γ
      rw [pile_comm 0 (payload q) r 1 tail (by decide)] at close
      exact mv.join close
    have prep := BoundedFits.of_fits trans (cap := cap) (depth := 42*(header q).count+3)
      (fun j => by have u := loaded j; dsimp only [cap]; omega) le_rfl
    rw [← pile_comm 0 (reply q) r 1 tail (by decide)] at next
    have ret := next.again0
    have calls := call'.join ret cd
    have body := prep.join calls (by omega)
    refine (BoundedFits.pair (c := fun _ => .pass) body
      (shell.mono (by simp only [Tree.count]; dsimp only [cap]; omega)) (by omega)).mono ?_
      le_rfl le_rfl
    simp only [headers, Task.forest_cons, Tree.count, List.map_cons, List.sum_cons, tail] at *
    omega

/-- A fixed batch command, for an arbitrary runtime-length header list.
The non-child time is linear in the total serialized header length. Peak
space takes a maximum between local processing and the child with its
pending headers. It is independent of the number of preceding calls. -/
theorem run_batch {X : Type*} (header payload reply : X → Tree)
    (time : X → ℕ) (invoke : Cmd) (env : Env) (V S D : ℕ)
    {x y : Tree} {qs : List X} (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (child : ∀ q ∈ qs, ∀ d base, DeckCap base d →
      BoundedFits (loop invoke :: env) invoke
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q) (base + S) D)
    (r : Code.Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (batch invoke) (pile 0 (.fork (headers header qs) x) r) (pile 0 y r)
      ((qs.map time).sum + 110*((headers header qs).count+1))
      (base + dataSpace V (headers header qs).count S)
      (returnSpace (headers header qs).count D) := by
  let h := headers header qs
  have hV : x.count ≤ V := by cases chain with
    | nil => exact hy
    | cons q => exact hx q List.mem_cons_self
  have opened : Fits env openBatch (pile 0 (.fork h x) r) (pile 1 h (pile 0 x r))
      (42*h.count+4) :=
    fits_pair (fits_move (i:=0) (j:=1) (u:=2) (by decide) (by decide) h env (pile 0 x r))
  have work : V + 100*(h.count+1) ≤ dataSpace V h.count S := le_max_left ..
  have depth : 100*(h.count+1) ≤ returnSpace h.count D := le_max_left ..
  have pre := BoundedFits.of_fits opened (cap := base+dataSpace V h.count S)
    (depth := 42*h.count+4) (fun i => by
      have := hr.pile 0 (.fork h x) i
      simp only [Tree.count] at this
      omega) le_rfl
  have execute := run_loop header payload reply time invoke env V h.count S D
    chain hx hy le_rfl child r base hr
  exact (pre.join execute.tie (by omega)).mono (by dsimp only [h] at *; omega) le_rfl le_rfl

end InterchangeBatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBQuestResolve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing recursive calls on the bounded P192 stack machine

One fixed command serves all requests of a recursive family. The step proof
may call its body on lower-height requests with arbitrary parked decks.
The outer tie adds one transition and reuses the body's stack bounds.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpace

open IntegerMultiplication IntegerMultiplication.Code Space

variable {X : Type*}

open IntegerMultiplication.Loom

theorem le_childPeak (budget : X → ℕ) {y : X} {children : List X}
    (hy : y ∈ children) : budget y ≤ childPeak budget children := by
  induction children with
  | nil => simp at hy
  | cons z rest ih =>
    change budget y ≤ max (budget z) (childPeak budget rest)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left ..
    · exact (ih hy).trans (le_max_right ..)

theorem childPeak_le (budget : X → ℕ) (children : List X) (bound : ℕ)
    (h : ∀ y ∈ children, budget y ≤ bound) : childPeak budget children ≤ bound := by
  induction children with
  | nil => exact Nat.zero_le _
  | cons z rest ih =>
    exact max_le (h z List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem z hy))

open InterchangeBatch

/-- A full-stream batch calls the surrounding recursive body from underneath
its private loop. The pending headers and the single continuation are the
only local items charged on top of each child's occupied stacks. -/
theorem run_recursive_batch (header payload reply : X → Tree) (time data depth : X → ℕ)
    (parent : Cmd) (env : Env) (V cap ret : ℕ) {x y : Tree} {qs : List X}
    (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (localCap : V + 100 * ((headers header qs).count + 1) ≤ cap)
    (localRet : 100 * ((headers header qs).count + 1) ≤ ret)
    (childCap : ∀ q ∈ qs, (headers header qs).count + data q ≤ cap)
    (childRet : ∀ q ∈ qs, depth q + 1 ≤ ret)
    (child : ∀ q ∈ qs, ∀ d base, DeckCap base d →
      BoundedFits (parent :: env) parent
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q) (base + data q) (depth q))
    (deck : Deck) (base : ℕ) (hc : DeckCap base deck) :
    BoundedFits (parent :: env) (batch (.again 1))
      (pile 0 (.fork (headers header qs) x) deck) (pile 0 y deck)
      (((qs.map time).sum + qs.length) + 110 * ((headers header qs).count + 1))
      (base + cap) ret := by
  let H := (headers header qs).count
  have jump (q : X) (hq : q ∈ qs) (d : Deck) (b : ℕ) (hb : DeckCap b d) :
      BoundedFits (loop (.again 1) :: parent :: env) (.again 1)
        (pile 0 (.fork (header q) (payload q)) d) (pile 0 (reply q) d)
        (time q + 1) (b + childPeak data qs) (childPeak depth qs) := by
    obtain ⟨n, hn, run⟩ := (child q hq d b hb).mono le_rfl
      (Nat.add_le_add_left (le_childPeak data hq) b) (le_childPeak depth hq)
    exact ⟨1 + n, by omega, .again rfl run⟩
  have boundCap : childPeak data qs ≤ cap - H :=
    childPeak_le data qs _ fun q hq => by have := childCap q hq; dsimp only [H]; omega
  have boundRet : childPeak depth qs ≤ ret - 1 :=
    childPeak_le depth qs _ fun q hq => by have := childRet q hq; omega
  have price (l : List X) : (l.map fun q => time q + 1).sum = (l.map time).sum + l.length := by
    induction l with
    | nil => simp
    | cons z rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have run := run_batch header payload reply (fun q => time q + 1) (.again 1) (parent :: env)
    V (childPeak data qs) (childPeak depth qs) chain hx hy jump deck base hc
  apply run.mono (by rw [price])
  · apply Nat.add_le_add_left
    exact max_le localCap (by dsimp only [H] at boundCap; omega)
  · exact max_le localRet (by omega)

open IntegerMultiplication.Strip

end InterchangeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressCommand
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single pivot descriptor kernel and its recursive command

The literal carrying the radix and the cuts varies with the finite template.
The register cutoff, the descriptor kernel and the exponents in its clock
are common to all templates. Neither the descriptor kernel nor the call loop
duplicates the live payload.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims NearSquareRoot.InterchangeBatch Space
  CommonRegisters RegisterWitness InterchangeSpace
open Filter

variable {X : Type*}

/-- Child time is charged once per element of the linked schedule. Header
construction contributes no term depending on the number of payload cells. -/
theorem run (core : Cmd) (K d : ℕ)
    (ok : ∀ spec h (stream : Tree) env deck,
      Fits env (prepare core spec) (pile 0 (.fork (send h) stream) deck)
        (pile 0 (.fork (send (plan (spec,h))) stream) deck) (headerTime spec h K d))
    (spec : Spec) (h : Header) (hdr payload reply : X → Tree)
    (time data depth : X → ℕ) (parent : Cmd) (env : Env) (V : ℕ)
    {x y : Tree} {qs : List X} (tags : send (plan (spec,h)) = headers hdr qs)
    (chain : Chain payload reply x qs y)
    (hx : ∀ q ∈ qs, (payload q).count ≤ V) (hy : y.count ≤ V)
    (child : ∀ q ∈ qs, ∀ deck base, DeckCap base deck →
      BoundedFits (parent :: env) parent (pile 0 (.fork (hdr q) (payload q)) deck)
        (pile 0 (reply q) deck) (time q) (base + data q) (depth q))
    (deck : Deck) (base : ℕ) (hc : DeckCap base deck) :
    let T := headerTime spec h K d
    let H := (headers hdr qs).count
    let input := Tree.fork (send h) x
    BoundedFits (parent :: env) (command core spec)
      (pile 0 input deck) (pile 0 y deck)
      (T + (((qs.map time).sum + qs.length) + 110 * (H + 1)) + 2)
      (base + max (input.count + T) (dataSpace V H (childPeak data qs)))
      (max (T+1) (returnSpace H (childPeak depth qs))) := by
  let T := headerTime spec h K d
  let H := (headers hdr qs).count
  let input := Tree.fork (send h) x
  let cap := max (input.count + T) (dataSpace V H (childPeak data qs))
  let ret := max (T+1) (returnSpace H (childPeak depth qs))
  have pre := ok spec h x (parent :: env) deck
  rw [tags] at pre
  have ready := BoundedFits.of_fits pre (cap:=base+cap) (depth:=T) (fun j => ?_) le_rfl
  · have calls := run_recursive_batch hdr payload reply time data depth parent env V
      (dataSpace V H (childPeak data qs)) (returnSpace H (childPeak depth qs))
      chain hx hy (le_max_left ..) (le_max_left ..)
      (fun q hq => (Nat.add_le_add_left (le_childPeak data hq) H).trans (le_max_right ..))
      (fun q hq => (Nat.succ_le_succ (le_childPeak depth hq)).trans (le_max_right ..))
      child deck base hc
    exact ready.join (calls.mono le_rfl (Nat.add_le_add_left (le_max_right ..) base)
      (le_max_right ..)) (le_max_left ..)
  · have sz := hc.pile 0 input j
    have lo : input.count + T ≤ cap := le_max_left ..
    change (letters (pile 0 input deck) j).length + T ≤ base + cap
    omega

end InterchangeROMAddress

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
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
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

theorem underHeader_fits (header input output : Tree) (c : Cmd) (t : ℕ) (env : Env)
    (run : ∀ deck, Fits env c (pile 0 input deck) (pile 0 output deck) t) (deck : Deck) :
    Fits env (underHeader c) (pile 0 (.fork header input) deck)
      (pile 0 (.fork header output) deck) (84 * header.count + t + 11) := by
  have start := fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide)
    header env (pile 0 input deck)
  have finish := fits_move (i:=1) (u:=2) (j:=0) (by decide) (by decide)
    header env (pile 0 output deck)
  rw [pile_comm 1 _ deck 0 _ (by decide)] at start finish
  exact (fits_pair (start.join ((run _).join (finish.join (fits_pack _ _ _ _ _))))).mono (by omega)

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

private theorem build_map {A B : Type} (c : B → Cmd) (f : A → B) (xs : List A) :
    build c (xs.map f) = build (c ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,build,Function.comp_apply,ih]

theorem series_map {A B : Type} (c : B → Cmd) (f : A → B) (xs : List A) :
    seriesCommand c (xs.map f) = seriesCommand (c ∘ f) xs := by
  simp only [seriesCommand,← List.map_reverse,build_map]

private theorem forest_map {A B : Type} (out : B → Tree) (f : A → B) (xs : List A) :
    Task.forest out (xs.map f) = Task.forest (out ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,Task.forest_cons,Function.comp_apply,ih]

private theorem field {S D t : ℕ} (header : Tree) (xs : List Tree) (j : ℕ) (m : M)
    (y : Tree) (hj : j < xs.length) (moveRow : M → Cmd) (env : Env)
    (hc : ∀ r base, DeckCap base r →
      BoundedFits env (moveRow m) (pile 0 (.fork header (source xs j)) r) (pile 0 y r)
        t (base + S) D)
    (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    BoundedFits env (routePart moveRow (some (j,m))) (pile 0 (packet header xs) r) (pile 0 y r)
      (100 * ((packet header xs).count + 1) + t)
      (base + 101 * ((packet header xs).count + 1) + S) (101 * ((packet header xs).count + 1) + D) := by
  have hx : xs[j]? = some (source xs j) := by simp [source,hj]
  let v := packet header xs
  have select := underHeader_fits header (Task.forest id xs) (source xs j) _ _ env
    (cell_fits id xs j _ hx env) r
  have htime : 84 * header.count + 90 * (Task.forest id xs).count + 11 ≤ 99*(v.count+1) := by
    simp [v,packet,Tree.count]
    omega
  have hs := BoundedFits.of_fits (select.mono htime)
    (cap:=base+101*(v.count+1)+S) (depth:=99*(v.count+1))
    (fun i => by have := hr.pile 0 v i; change (letters (pile 0 v r) i).length + _ ≤ _; omega) le_rfl
  have arrive := (hc r base hr).mono le_rfl (by omega : base+S ≤ base+101*(v.count+1)+S)
    (show D ≤ 101*(v.count+1)+D from by omega)
  have := Tree.count_pos v
  exact (hs.join arrive (by omega)).mono (by change _ ≤ 100*(v.count+1)+t; omega) le_rfl le_rfl

private theorem route_sum {K : Type} (u : ℕ) (t : K → ℕ) (l : List K) :
    costSum (fun a => u + t a) l = u * l.length + costSum t l := by
  induction l with
  | nil => simp [costSum]
  | cons a l ih => simp only [costSum_cons,List.length_cons,Nat.mul_succ,ih]; omega

/-- Each supplied child clock occurs exactly once in the compiled bank clock.
The peak data volume uses the input, output, and the largest child allowance. -/
theorem route_bounded {K : Type} (header : Tree) (xs : List Tree) (steps : List K)
    (sel : K → ℕ × M) (moveRow : M → Cmd) (out : K → Tree)
    (t : K → ℕ) (S D : ℕ) (env : Env)
    (index : ∀ k, (sel k).1 < xs.length)
    (child : ∀ k r base, DeckCap base r →
      BoundedFits env (moveRow (sel k).2) (pile 0 (.fork header (source xs (sel k).1)) r)
        (pile 0 (out k) r) (t k) (base+S) D)
    (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let v := packet header xs
    let w := Tree.fork header (Task.forest out steps)
    BoundedFits env (routeCommand moveRow (steps.map sel)) (pile 0 v r) (pile 0 w r)
      ((steps.length + 2) * (160 * (v.count + 1)) + costSum t steps)
      (base + 170 * (v.count+1) + w.count + S) (170 * (v.count+1) + D) := by
  let v := packet header xs
  let w := Tree.fork header (Task.forest out steps)
  let l := none :: steps.map some
  let part := routePart moveRow ∘ Option.map sel
  let q : Option K → Tree := Option.elim' header out
  let time : Option K → ℕ := fun a => 100*(v.count+1) + a.elim 0 t
  have run : ∀ a dr b, DeckCap b dr → BoundedFits env (part a) (pile 0 v dr)
      (pile 0 (q a) dr) (time a) (b+(101*(v.count+1)+S)) (101*(v.count+1)+D) := by
    rintro (_ | a) dr b hb
    · have h := cell_fits id (header::xs) 0 header rfl env dr
      change Fits env _ (pile 0 v _) (pile 0 header _) (90*v.count) at h
      apply (BoundedFits.of_fits h (cap:=b+(101*(v.count+1)+S)) (depth:=101*(v.count+1)+D)
        (fun i => by have := hb.pile 0 v i; omega) (by omega)).mono _ le_rfl le_rfl
      change 90*v.count ≤ 100*(v.count+1)+0
      omega
    · simpa only [part,q,time,Function.comp_apply,Option.map_some,Option.elim_some,
        Option.elim'_some,Nat.add_assoc] using
        field header xs (sel a).1 (sel a).2 (out a) (index a) moveRow env (child a) dr b hb
  have compiled := series_bounded_at part v q time _ _ env run l r base hr
  have hl : (none :: (steps.map sel).map some) = l.map (Option.map sel) := by
    simp [l,List.map_map,Function.comp_def]
  have main : routeCommand moveRow (steps.map sel) = seriesCommand part l := by
    rw [routeCommand,hl,series_map]
  have outcome : Task.forest q l = w := by
    simp only [l,Task.forest_cons,forest_map]
    rfl
  have clock : seriesClock v.count time l =
      (45*v.count+100*(v.count+1)+7)*(steps.length+1) + costSum t steps + 60*v.count+10 := by
    change (45*v.count+(100*(v.count+1)+0)+7) + costSum _ (steps.map some) + _ + _ = _
    simp only [costSum,List.map_map,time,Function.comp_def,Option.elim_some]
    have eq := route_sum (45*v.count+100*(v.count+1)+7) t steps
    simp only [costSum] at eq
    simp_rw [show ∀ a : K, 45*v.count+(100*(v.count+1)+t a)+7 =
      (45*v.count+100*(v.count+1)+7)+t a by intro; omega]
    rw [eq]
    ring
  rw [outcome,clock,← main] at compiled
  apply compiled.mono _ (by change _ ≤ base+170*(v.count+1)+w.count+S; omega)
    (by change _ ≤ 170*(v.count+1)+D; omega)
  change _ ≤ (steps.length+2)*(160*(v.count+1))+costSum t steps
  have mult := Nat.mul_le_mul_right (steps.length+1)
    (show 45*v.count+100*(v.count+1)+7 ≤ 160*(v.count+1) by omega)
  rw [show (steps.length+2)*(160*(v.count+1)) =
    (160*(v.count+1))*(steps.length+1)+160*(v.count+1) by ring]
  omega

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralRequest
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The recursive request of a spectral coordinate pass

A view of the two chosen fields exposes the ordinary two-field input to the
recursive interchange. Its prefix, gap and suffix are computed from the parent
header, while the view preserves the byte order of the original row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpectralRequest

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom InterchangeAddress

variable {I J : Type} [DecidableEq J] {b n : ℕ}
    (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f : I → ℕ) (j : J)

/-- The child's answer is already in the physical record order of the parent. -/
theorem reply (l : I → ℕ)
    (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree) :
    (Request.job b).reply ∘ child ord P G B f j l v =
      stackRun (layoutRows ord P G B f) fun i x => v i (swapAt j x) := by
  funext i
  change stripe _ _ = stripe _ _
  dsimp only [child, Request.rows]
  rw [(axis (b:=b) ord P G B f j i).view.packet]
  apply congrArg (stripe _)
  funext x
  apply congrArg (v i)
  let ax := axis (b:=b) ord P G B f j i
  change ax.bridge x ((ax.pair x).2,(ax.pair x).1) = _
  have use := two_use ord (false,j) (true,j) (Or.inl ⟨rfl,rfl⟩) x (ask x (true,j)) (ask x (false,j))
  rw [show ax.pair x = (ask x (false,j),ask x (true,j)) from use.1]
  exact use.2

/-- Issuing the child reuses the complete physical row in its existing order. -/
theorem child_issue (l : I → ℕ) (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree) :
    (Request.job b).issue ∘ child ord P G B f j l v =
      together (fun i => (child ord P G B f j l v i).header) (stackRun (layoutRows ord P G B f) v) := by
  funext i
  apply congrArg (Tree.fork _)
  change stripe _ _ = stripe _ _
  dsimp only [child, Request.rows]
  rw [(axis (b:=b) ord P G B f j i).view.packet]
  exact congrArg (stripe _) (funext fun z => congrArg (v i) ((axis ord P G B f j i).view.cast.symm_apply_apply z))

end InterchangeSpectralRequest

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed-register datapath for one selected-field spectral pass

The single recursive field mover receives one copy of the data row. A second
copy supplies the ordinary coefficients, and a third supplies payload lengths
for broadcasting the separately generated comparison marks. Each component
runs on the same shape header and leaves the background deck intact.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters InterchangeROM GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

theorem run_join {env : Env} {c d : Cmd} {x y z : Tree} {a b : Allowance}
    (hc : Run env c x y a) (hd : Run env d y z b) : Run env (c.join d) x z (joinCost a b) := by
  intro r base hr
  have left := (hc r base hr).mono le_rfl (Nat.add_le_add_left (le_max_left a.cap b.cap) base) le_rfl
  have right := (hd r base hr).mono le_rfl (Nat.add_le_add_left (le_max_right a.cap b.cap) base)
    (le_max_right (a.depth+1) b.depth)
  exact left.join right (le_max_left ..)

private theorem of_fits {x y : Tree} {env : Env} {c : Cmd} {t : ℕ}
    (f : ∀ r, Fits env c (pile 0 x r) (pile 0 y r) t) : Run env c x y (scanCost x t) := by
  intro r base hr
  exact BoundedFits.of_fits (f r) (fun i => by
    have := hr.pile 0 x i
    change (letters (pile 0 x r) i).length + t ≤ base+(x.count+t)
    omega) le_rfl

theorem run_head (h u : Tree) (env : Env) : Run env (cellCommand 0) (.fork h u) h (projectCost (.fork h u)) := by
  apply of_fits
  intro r
  have a := fits_move (i:=0) (u:=2) (j:=1) (by decide) (by decide) h env (pile 0 u r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at a
  have b := fits_discard 0 u env (pile 1 h r)
  have c := fits_move (i:=1) (u:=2) (j:=0) (by decide) (by decide) h env r
  apply (fits_pair (a.join (b.join c))).mono
  simp only [Tree.count]; omega

theorem run_tail (h u : Tree) (env : Env) : Run env tail (.fork h u) u (projectCost (.fork h u)) := by
  apply of_fits
  intro r
  apply (fits_pair (fits_discard 0 h env (pile 0 u r))).mono
  simp only [Tree.count]; omega

theorem run_collect2 {env : Env} {c d : Cmd} {x y z : Tree} {a b : Allowance}
    (hc : Run env c x y a) (hd : Run env d x z b) :
    Run env (collect2 c d) x (Task.forest id [y,z]) (cost2 x y z a b) := by
  intro r base hr
  have h := series_bounded_at (two c d) x (two y z) (two a.time b.time)
    (max a.cap b.cap) (max a.depth b.depth) env (by
      rintro (_|_) q n hn
      · exact (hc q n hn).mono le_rfl (Nat.add_le_add_left (le_max_left ..) _) (le_max_left ..)
      · exact (hd q n hn).mono le_rfl (Nat.add_le_add_left (le_max_right ..) _) (le_max_right ..))
    [false,true] r base hr
  rw [show Task.forest (two y z) [false,true] = Task.forest id [y,z] by rfl] at h
  simpa only [collect2,cost2,Nat.add_assoc] using h

theorem run_collect3 {env : Env} {c d e : Cmd} {x y z w : Tree} {a b s : Allowance}
    (hc : Run env c x y a) (hd : Run env d x z b) (he : Run env e x w s) :
    Run env (collect3 c d e) x (Task.forest id [y,z,w]) (cost3 x y z w a b s) := by
  intro r base hr
  have h := series_bounded_at (three c d e) x (three y z w) (three a.time b.time s.time)
    (max a.cap (max b.cap s.cap)) (max a.depth (max b.depth s.depth)) env (by
      rintro (_|(_|_)) q n hn
      · exact (he q n hn).mono le_rfl (Nat.add_le_add_left ((le_max_right ..).trans (le_max_right ..)) _)
          ((le_max_right ..).trans (le_max_right ..))
      · exact (hc q n hn).mono le_rfl (Nat.add_le_add_left (le_max_left ..) _) (le_max_left ..)
      · exact (hd q n hn).mono le_rfl (Nat.add_le_add_left ((le_max_left ..).trans (le_max_right ..)) _)
          ((le_max_left ..).trans (le_max_right ..)))
    [some false,some true,none] r base hr
  rw [show Task.forest (three y z w) [some false,some true,none] = Task.forest id [y,z,w] by rfl] at h
  simpa only [collect3,cost3,Nat.add_assoc] using h

theorem run_one {env : Env} {mask broadcast pivot lookup : Cmd} {h u v mark tags out : Tree}
    {am ab ap al : Allowance} (hm : Run env mask h mark am)
    (hb : Run env broadcast (Task.forest id [mark,u]) tags ab)
    (hp : Run env pivot (.fork h u) v ap)
    (hl : Run env lookup (Task.forest id [tags,u,v]) (Task.forest id [out]) al) :
    Run env (one mask broadcast pivot lookup) (.fork h u) out (oneCost h u v mark tags out am ab ap al) :=
  run_join (run_collect3 (run_join (run_collect2 (run_join (run_head h u env) hm)
    (run_tail h u env)) hb) (run_tail h u env) hp)
    (run_join hl (run_head out (.atom false) env))

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

end InterchangeROMRepair.Sweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the action of a spectral pass on every check lane

The numeric source positions are traversed once in the bank's physical order.
The row operation reads the shared header, and the compiler restores the
header and every lane position even when the bank is empty.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters InterchangeROM GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

private theorem le_peak {A : Type} (f : A → ℕ) (a : A) (l : List A) (h : a ∈ l) :
    f a ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hs
    · exact le_max_left ..
    · exact (ih hs).trans (le_max_right ..)

theorem bank_bounded {A : Type} (s : Series A) (h : Tree) (x y : A → Tree)
    (oneRow : Cmd) (charge : A → Allowance) (env : Env)
    (hc : ∀ a, Run env oneRow (.fork h (x a)) (y a) (charge a)) :
    Run env (bank s.count oneRow) (packet h (s.tab x)) (packet h (s.tab y))
      (packetCost h (s.tab x) (s.tab y) (s.tab charge)) := by
  let sel (a : A) : ℕ × Unit := ((s.index a).val,())
  have eqsel : s.explore.map sel = selection s.count := by
    apply List.ext_getElem (by simp [selection,Series.count])
    intro j hj hk
    have hj' : j < s.count := by simpa [selection] using hk
    simp only [selection,List.getElem_map,List.getElem_range]
    change ((s.index (s.follow ⟨j,hj'⟩)).val,()) = (j,())
    rw [s.index_follow]
  have src (a : A) : source (s.tab x) (sel a).1 = x a := by
    have hit : (s.index a).val < (s.tab x).length := by simp
    rw [source, List.getElem?_eq_getElem hit, Option.getD_some,s.get x (s.index a) hit]
    simp
  let S := (s.tab (fun a => (charge a).cap)).foldr max 0
  let D := (s.tab (fun a => (charge a).depth)).foldr max 0
  have bounded (a : A) (r : Deck) (b : ℕ) (hr : DeckCap b r) :
      BoundedFits env oneRow (pile 0 (.fork h (source (s.tab x) (sel a).1)) r)
        (pile 0 (y a) r) (charge a).time (b+S) D := by
    rw [src]
    exact (hc a r b hr).mono le_rfl
      (Nat.add_le_add_left (le_peak (fun k => (charge k).cap) a s.explore (s.complete a)) b)
      (le_peak (fun k => (charge k).depth) a s.explore (s.complete a))
  intro r b hr
  have z := route_bounded h (s.tab x) s.explore sel (fun _ : Unit => oneRow) y (fun a => (charge a).time)
    S D env (fun a => by simp [sel]) bounded r b hr
  rw [eqsel] at z
  simpa only [bank,packetCost,Series.tab,List.length_map,List.map_map,Function.comp_def,costSum,
    packet,Task.forest_map,id_eq,S,D, Nat.add_assoc] using z

end InterchangeROMRepair.SweepBank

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
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem romPayload_bounded {n m : ℕ} {A : Type} {P : A → Type} (k : Fin n)
    (rows : Series A) (payload : (a : A) → Series (P a)) (width : ℕ) (hw : ∀ a, (payload a).count ≤ width)
    (v : (a : A) → P a → Fin n → Tree) (w : (a : A) → P a → Fin m → Tree) (tab : List (Tree × Tree))
    (ht : ∀ a j, RegisterLookup.read tab (stripe (Series.natural n) (v a j)) = stripe (Series.natural m) (w a j) ∧
      (stripe (Series.natural n) (v a j), stripe (Series.natural m) (w a j)) ∈ tab)
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let bytes := spelledTable tab
    let D := romPayloadFactor n m bytes * (rows.count * (width + 1) + 1)
    BoundedFits env (romPayload k.val m bytes)
      (pile 0 (stripe (Series.natural n) (fun z => stripe rows fun a => stripe (payload a) (fun j => v a j z))) r)
      (pile 0 (stripe (Series.natural m) (fun z => stripe rows fun a => stripe (payload a) (fun j => w a j z))) r)
      D (base + D) D := by
  have h := romLayout_bounded (Series.natural n) (Series.natural m) k rows payload width hw v w tab ht env r base hr
  have idx : (Series.natural n).explore.idxOf k = k.val := List.idxOf_finRange k
  simpa only [Series.count_natural, idx] using h

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankFields
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concatenating the field passes of a packed transform -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  CommonRegisters Space LoomRegisters InterchangeROM GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

variable {J A : Type} {D : A → Type}

theorem eval_at (op : J → (a : A) → D a → D a) (js : List J) (x : (a : A) → D a) (a : A) :
    eval op js x a = js.foldl (fun d j => op j a d) (x a) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => exact ih (fun b => op j b (x b))

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBroadcast
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Copying a comparison mark across its contiguous record payload

One fixed P192 command reads the two aligned streams. It takes the length of
each payload from its own list of values and emits that many copies of the
corresponding mark. The clock counts both the input and the output trees.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Broadcast

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

/-- Every mark and payload is read as a self-delimiting tree. Empty rows and
empty payloads use the same command. The three bounds use one absolute factor. -/
theorem bounded {A : Type} {D : A → Type} (rows : Series A) (payload : (a : A) → Series (D a))
    (mark : A → Tree) (v : (a : A) → D a → Tree) (env : Env) (deck : Deck) (base : ℕ)
    (hd : DeckCap base deck) :
    let x := input rows payload mark v
    let y := output rows payload mark
    let B := factor * (x.count + y.count + 1)
    BoundedFits env command (pile 0 x deck) (pile 0 y deck) B (base+B) B := by
  dsimp only
  let l : List Row := rows.tab fun a => (mark a,(payload a).tab (v a))
  have hx : send (fields l) = input rows payload mark v := by
    simp only [l,fields,send_prod,input,Task.forest_cons,Task.forest_nil,id_eq,stripe_eq,Series.tab,
      List.map_map,Function.comp_def]
    congr 2
    rw [← Task.forest_send,Task.forest_map,← Task.forest_send,Task.forest_map]
    rfl
  have hy : send (answer l) = output rows payload mark := by
    simp only [answer,l,List.map_map,Function.comp_def,repeatRow,output,stripe_eq,Series.tab,
      List.length_map]
    rw [← Task.forest_send,Task.forest_map,← Task.forest_send,Task.forest_map]
    simp
    rfl
  let c := universal.choose_spec.choose
  let x := input rows payload mark v
  let y := output rows payload mark
  let N := x.count + y.count + 1
  have trace := universal.choose_spec.choose_spec l env deck
  change Fits env command (pile 0 (send (fields l)) deck) (pile 0 (send (answer l)) deck)
    (c*((send (fields l)).count + (send (answer l)).count + 1)) at trace
  rw [hx,hy] at trace
  change Fits env command (pile 0 x deck) (pile 0 y deck) (c*N) at trace
  change BoundedFits env command (pile 0 x deck) (pile 0 y deck)
    ((c+1)*N) (base+(c+1)*N) ((c+1)*N)
  rw [Nat.add_mul,Nat.one_mul]
  apply (BoundedFits.of_fits trace (depth:=c*N) (fun j => ?_) le_rfl).mono (by omega) le_rfl (by omega)
  have cap := hd.pile 0 x j
  change (letters (pile 0 x deck) j).length ≤ base + x.count at cap
  dsimp only [N]
  omega

end InterchangeROMRepair.Physical.Broadcast

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPivot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single compiled pivot on the occupied spectral field -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress InterchangeBatch InterchangeSpace
  GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

variable {I J : Type} [DecidableEq J] {b n : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ) (j : J)
  (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree) (u : I)

/-- The selected mover invokes the enclosing recursive command on precisely the
one canonical spectral request. Its time enters the clock with coefficient one. -/
theorem pivot_bounded (parent : Cmd) (env : Env) (a : Allowance)
    (childRun : Run (parent::env) parent ((Request.job b).issue (child ord P G B f l j v u))
      ((Request.job b).reply (child ord P G B f l j v u)) a) :
    let q := child ord P G B f l j v u
    let h := header (f u) (P u) (G u) (B u)
    let x := stripe (layoutRows ord P G B f u) (v u)
    let y := stripe (layoutRows ord P G B f u) (fun z => v u (InterchangeSpectralRequest.swapAt j z))
    Run (parent::env) (pivot b n (ord j)) (.fork (send h) x) y
      (pivotCost b n (ord j) h q.header x y a) := by
  intro q h x y
  have issue := congrFun (InterchangeSpectralRequest.child_issue ord P G B f j l v) u
  change Tree.fork q.header (Request.payload q) = .fork q.header x at issue
  have hx : Request.payload q = x := (Tree.fork.inj issue).2
  have hy : (Request.job b).reply q = y :=
    congrFun (InterchangeSpectralRequest.reply ord P G B f j l v) u
  let sp := numericSpec b n [((ord j).val,(ord j).val)]
  have ht : send (plan (sp,h)) = headers Request.header [q] := by
    change Tree.fork (send (InterchangeROMAddress.one _)) (.atom false) = Tree.fork q.header (.atom false)
    exact congrArg (fun z : Header => Tree.fork (send z) (.atom false))
      (one_header ord (P u) (G u) (B u) b (f u) j j)
  have chain : Chain Request.payload (Request.job b).reply x [q] y := by
    rw [← hx,← hy]
    exact .cons q (.nil _)
  intro deck base hd
  have call := InterchangeROMAddress.run exists_core.choose pivotK pivotDegree
    exists_core.choose_spec.choose_spec.choose_spec.choose_spec.2 sp h Request.header Request.payload
    (Request.job b).reply (fun _ => a.time) (fun _ => a.cap) (fun _ => a.depth)
    parent env (max x.count y.count) ht chain
    (by intro z hz; simp only [List.mem_singleton] at hz; subst z; rw [hx]; exact le_max_left ..)
    (le_max_right ..)
    (by intro z hz; simp only [List.mem_singleton] at hz; subst z; exact childRun)
    deck base hd
  simpa only [pivot,pivotCost,sp,childPeak,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.foldr_cons,List.foldr_nil,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero,
    Nat.zero_le,Nat.max_eq_left,headers,Task.forest_cons,Task.forest_nil,id_eq] using call

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

end InterchangeROMTable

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
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three-way finite table for a spectral sweep

The head of a table key is the address comparison. The remaining two
entries are the ordinary residue and its value at the interchanged address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepTable

open IntegerMultiplication IntegerMultiplication.Code InterchangeROMTable GeneratorSyntax
open _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable (comparisonMark_inj)

theorem residue_eq (p half : ℕ) (inverse : Bool) (tag : Ordering) (x y : ZMod (p+1)) :
    numerator p half inverse (comparisonCode tag) x.val y.val % (p+1) =
      (InterchangeSpectralStep.value inverse (half : ZMod (p+1)) tag x y).val := by
  have leq : x.val ≤ p+1 := (ZMod.val_lt _).le
  have modulus : ((p+1 : ℕ) : ZMod (p+1)) = 0 := ZMod.natCast_self _
  have negx : ((p+1 - x.val%(p+1) : ℕ) : ZMod (p+1)) = -x := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _),Nat.cast_sub leq,modulus,ZMod.natCast_zmod_val,zero_sub]
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  cases tag <;> cases inverse <;>
    simp [numerator,comparisonCode,InterchangeSpectralStep.value,negx] <;> ring

theorem correct (p half : ℕ) (inverse : Bool) (tag : Ordering) (x y : ZMod (p+1)) :
    let u := Tree.fork (comparisonMark (comparisonCode tag)) (numeralWord [x.val,y.val])
    let v := numeralWord [(InterchangeSpectralStep.value inverse (half : ZMod (p+1)) tag x y).val]
    RegisterLookup.read (table p half inverse) u = v ∧ (u,v) ∈ table p half inverse := by
  apply tagged_correct _ _ comparisonMark_inj _ (comparisonCode tag)
  · cases tag <;> decide
  · let f (w : List ℕ) := numeralWord
      [numerator p half inverse (comparisonCode tag) (w.getD 0 0) (w.getD 1 0) % (p+1)]
    have member (a : ℕ) (ha : a ∈ [x.val,y.val]) : a ∈ List.range (p+1) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> exact List.mem_range.mpr (ZMod.val_lt _)
    have h := literal_correct (List.range (p+1)) 2 numeral numeral_injective f [x.val,y.val] rfl member
    have e : f [x.val,y.val] = numeralWord [(InterchangeSpectralStep.value inverse
      (half : ZMod (p+1)) tag x y).val] := congrArg (fun z => numeralWord [z]) (residue_eq _ _ _ _ _ _)
    exact e ▸ h

end InterchangeROMRepair.SweepTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepTableLanes
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the three spectral inputs over packed variable-width records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMTable LoomRegisters CommonRegisters Space GeneratorSyntax

/-- Every tagged symbol is replicated across the payload of its outer record.
Empty outer and inner streams need no special branch in the command. -/
theorem lookup_bounded {A : Type} {P : A → Type} (p half : ℕ) (inv : Bool)
    (rows : Series A) (payload : (a : A) → Series (P a)) (width : ℕ)
    (hw : ∀ a, (payload a).count ≤ width)
    (tag : A → Ordering) (x y : (a : A) → P a → ZMod (p+1))
    (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
    let row (v : (a : A) → P a → Tree) := stripe rows fun a => stripe (payload a) (v a)
    let v₀ := row (fun a _ => mark (tag a))
    let v₁ := row (fun a i => numeral (x a i).val)
    let v₂ := row (fun a i => numeral (y a i).val)
    let result := row (fun a i => numeral (InterchangeSpectralStep.value inv
      (half : ZMod (p+1)) (tag a) (x a i) (y a i)).val)
    let cost := factor p half inv * (rows.count * (width+1) + 1)
    BoundedFits env (lookup p half inv) (pile 0 (Task.forest id [v₀,v₁,v₂]) r)
      (pile 0 (Task.forest id [result]) r) cost (base+cost) cost := by
  let v (a : A) (i : P a) : Fin 3 → Tree := ![mark (tag a),numeral (x a i).val,numeral (y a i).val]
  let w (a : A) (i : P a) (_ : Fin 1) :=
    numeral (InterchangeSpectralStep.value inv (half : ZMod (p+1)) (tag a) (x a i) (y a i)).val
  exact romPayload_bounded (0 : Fin 3) rows payload width hw v w (table p half inv)
    (fun a i => correct p half inv (tag a) (x a i) (y a i)) env r base hr

end InterchangeROMRepair.SweepTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepNative
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compiled one-field spectral operation on packed ground-ring records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)
open InterchangeROMTable (numeral)

variable {I J D : Type} [DecidableEq J] {b n : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ)
  (payload : I → Series D) (j : J) (p half : ℕ) (inv : Bool)
  (x : (i : I) → domain (J:=J) (b:=b) P G B f i → D → ZMod (p+1)) (i : I)

/-- Each scalar in each physical record computes the requested forward or inverse spectral step. -/
theorem packed_bounded (mask parent : Cmd) (env : Env) (am ac : Allowance)
    (hw : (payload i).count ≤ l i)
    (hm : Run (parent::env) mask (send (header (f i) (P i) (G i) (B i)))
      (stripe (layoutRows (b:=b) ord P G B f i) fun k => SweepTable.mark (direction P G B f j i k)) am)
    (hc : let q := request ord P G B f l payload j p x i
      Run (parent::env) parent ((Request.job b).issue q) ((Request.job b).reply q) ac) :
    let rows := layoutRows (b:=b) ord P G B f i
    let h := send (header (f i) (P i) (G i) (B i))
    Run (parent::env) (command mask b n (ord j) p half inv) (.fork h (row rows (payload i) (x i)))
      (row rows (payload i) fun k d =>
        InterchangeSpectralRequest.advance inv (half : ZMod (p+1)) j (fun k => x i k d) k)
      (packedCost ord P G B f l payload j p half inv x i am ac) := by
  apply run_one hm
  · exact Physical.Broadcast.bounded _ (fun _ => payload i) _ _
      (parent::env)
  · exact pivot_bounded ord P G B f l j (data P G B f payload p x) i parent env ac hc
  · exact SweepTable.lookup_bounded p half inv _ (fun _ => payload i) (l i) (fun _ => hw)
      (direction P G B f j i) (x i) (fun k => x i (InterchangeSpectralRequest.swapAt j k))
      (parent::env)

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem banks_count (l s : ℕ) : (banks l s).count = 2*(l*s) := by
  rw [banks,Series.count_cart,Series.count_natural]
  rfl

private theorem fields_map {A B : Type} (n : ℕ) (c : B → Cmd) (f : A → B) (xs : List A) :
    fields n c (xs.map f) = fields n (c ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (fun d => (bank n (c (f a))).join d) ih

variable {p l s a m b f : ℕ} {P G S : Dims.Tape} {D : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)
local notation "A" => Bool × Fin (l*s)

theorem tab_streams (rows : Series X) (pay : Series D) (x y : Bank R (Fin l) (X × D) (Fin s)) :
    (banks l s).tab (fun i => Sweep.row rows pay (streams x y i)) = packed rows pay x ++ packed rows pay y := by
  rw [banks,Series.grouped]
  simp only [bools,Series.tab,Series.fixed,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil]
  simp only [packed,Physical.LocalTable.Lift.bank,Physical.LocalTable.Lift.render,List.ofFn_eq_map]
  rfl

theorem slice (inv : Bool) (half : R) (js : List (Fin (a+m+a))) (x : X → D → R) (d : D) :
    (fun u => (js.foldl (fun g j => update inv half j g) x) u d) =
      js.foldl (fun g j => advance inv half j g) (fun u => x u d) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => exact ih (update inv half j x)

theorem native_eval [Fact (p+1).Prime] (inv : Bool) (half : R) (x y : Bank R (Fin l) (X × D) (Fin s)) :
    eval (fun j (_ : A) => update inv half j) (order a m inv) (streams x y) =
      streams (sweep (lift (directions inv half)) x) (sweep (lift (directions inv half)) y) := by
  funext i u d
  rw [eval_at]
  have e := congrFun (slice inv half (order a m inv) (streams x y i) d) u
  rw [e]
  rcases i with ⟨flag,i⟩
  cases flag <;> rfl

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepConcrete
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fully assembled numeric spectral leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)
open InterchangeROMTable (numeral)

variable {I J D : Type} [DecidableEq J] {b n : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ) (payload : I → Series D)
  (j : J) (p half : ℕ) (inv : Bool)
  (x : (i : I) → domain (J:=J) (b:=b) P G B f i → D → ZMod (p+1)) (i : I)

/-- On any occupied lane bank the machine reshapes each coordinate using the actual recursive
callee. The requested field is one numeric instruction and never appears in an oracle. -/
theorem native_bounded (parent : Cmd) (env : Env) (ac : Allowance)
    (hb : 2 ≤ b) (hp : solid (P i)) (hg : solid (G i)) (hs : solid (B i))
    (hw : (payload i).count ≤ l i)
    (hc : let q := request ord P G B f l payload j p x i
      Run (parent::env) parent ((Request.job b).issue q) ((Request.job b).reply q) ac) :
    let rows := layoutRows (b:=b) ord P G B f i
    let h := send (header (f i) (P i) (G i) (B i))
    Run (parent::env) (nativeCommand b n (ord j) p half inv) (.fork h (row rows (payload i) (x i)))
      (row rows (payload i) fun k d =>
        InterchangeSpectralRequest.advance inv (half : ZMod (p+1)) j (fun k => x i k d) k)
      (nativeCost ord P G B f l payload j p half inv x i ac) := by
  apply packed_bounded ord P G B f l payload j p half inv x i _ parent env _ ac hw _ hc
  exact Physical.Mask.command_bounded.choose_spec.choose_spec ord j (P i) (G i) (B i)
    hb hp hg hs (f i) (parent::env)

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankLedger
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The recursive-call ledger of the compiled auxiliary sweeps -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress InterchangeBatch LoomRegisters
open Physical (Positions Allowance Bank)

variable {J A : Type} {D : A → Type}

private theorem sum_plus (s : List A) (f g k : A → ℕ) (h : ∀ a, f a = g a + k a) :
    (s.map f).sum = (s.map g).sum + (s.map k).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [List.map_cons,List.sum_cons,h,ih]; omega

private theorem peak_plus (s : List A) (f g : A → ℕ) (k : ℕ) (h : ∀ a ∈ s, f a ≤ g a+k) :
    (s.map f).foldr max 0 ≤ (s.map g).foldr max 0 + k := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have u := h a (List.mem_cons_self ..)
    have v := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.foldr_cons]
    omega

theorem field_time (s : Series A) (h : Tree) (enc : (a : A) → D a → Tree) (op : J → (a : A) → D a → D a)
    (cost localCost : J → (a : A) → D a → Allowance) (t : J → (a : A) → D a → ℕ)
    (hc : ∀ j a v, (cost j a v).time = (localCost j a v).time + t j a v)
    (js : List J) (x : (a : A) → D a) :
    (fieldCost s h enc op cost js x).time = (fieldCost s h enc op localCost js x).time +
      ((calls s op js x).map (fun q => t q.1 q.2.1 q.2.2)).sum := by
  induction js generalizing x with
  | nil => simp [fieldCost,calls]
  | cons j js ih =>
    let y a := op j a (x a)
    have v := ih y
    dsimp only [y] at v
    have u := sum_plus s.explore (fun a => (cost j a (x a)).time)
      (fun a => (localCost j a (x a)).time) (fun a => t j a (x a)) (fun a => hc j a _)
    simp only [fieldCost,packetCost,calls,Series.tab,List.map_append,List.map_map,Function.comp_def,
      List.sum_append]
    omega

theorem field_space (s : Series A) (h : Tree) (enc : (a : A) → D a → Tree) (op : J → (a : A) → D a → D a)
    (cost localCost : J → (a : A) → D a → Allowance) (js : List J) (x : (a : A) → D a)
    (S D' : ℕ) (hc : ∀ q ∈ calls s op js x,
      (cost q.1 q.2.1 q.2.2).cap ≤ (localCost q.1 q.2.1 q.2.2).cap+S ∧
      (cost q.1 q.2.1 q.2.2).depth ≤ (localCost q.1 q.2.1 q.2.2).depth+D') :
    (fieldCost s h enc op cost js x).cap ≤ (fieldCost s h enc op localCost js x).cap + S ∧
    (fieldCost s h enc op cost js x).depth ≤ (fieldCost s h enc op localCost js x).depth + D' := by
  induction js generalizing x with
  | nil => simp [fieldCost]
  | cons j js ih =>
    let y a := op j a (x a)
    have v := ih y (fun q hq => hc q (List.mem_append_right _ hq))
    dsimp only [y] at v
    have hrow a := hc (j,⟨a,x a⟩) (List.mem_append_left _ (List.mem_map.mpr ⟨a,s.complete a,rfl⟩))
    have u := peak_plus s.explore (fun a => (cost j a (x a)).cap)
      (fun a => (localCost j a (x a)).cap) S (fun a _ => (hrow a).1)
    have w := peak_plus s.explore (fun a => (cost j a (x a)).depth)
      (fun a => (localCost j a (x a)).depth) D' (fun a _ => (hrow a).2)
    simp only [fieldCost,packetCost,Series.tab,List.map_map,Function.comp_def]
    constructor <;> omega

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {E : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)
local notation "F" => Fin (a+m+a)

private theorem split_join {a z d : Allowance} (b : Allowance) (h : Split a z d) :
    Split (Sweep.joinCost a b) (Sweep.joinCost z b) d := by
  rcases h with ⟨ht,hs,hd⟩
  simp only [Split,Sweep.joinCost]
  omega

private theorem split_three (x y z u : Tree) (i j : Allowance) {a a₀ d : Allowance} (h : Split a a₀ d) :
    Split (Sweep.cost3 x y z u i j a) (Sweep.cost3 x y z u i j a₀) d := by
  rcases h with ⟨ht,hs,hd⟩
  simp only [Split,Sweep.cost3,seriesClock,costSum,Sweep.three,Sweep.two,Option.elim',
    Bool.false_eq_true,ite_false, if_false,ite_true, if_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

private theorem split_pivot (b n j : ℕ) (h : Header) (hdr u v : Tree) (ac : Allowance) :
    Split (Sweep.pivotCost b n j h hdr u v ac) (Sweep.pivotCost b n j h hdr u v noneCost) ac := by
  simp only [Split,Sweep.pivotCost,dataSpace,returnSpace,noneCost]
  omega

private theorem row_split (w half : ℕ) (inv : Bool) (pay : Series E) (child : Request b → Allowance)
    (j : F) (g : X → E → R) :
    let z := rowCost w half inv pay (fun _ => noneCost) j g
    let c := rowCost w half inv pay child j g
    let d := child (request w pay j g)
    c.time = z.time + d.time ∧ c.cap ≤ z.cap + d.cap ∧ c.depth ≤ z.depth+d.depth := by
  apply split_join
  apply split_three
  apply split_pivot

/-- The recursive clocks add once for each concrete request. Register storage
and return depth add only the peak over the same ledger. -/
theorem charge_split (w half : ℕ) (inv : Bool) (pay : Series E) (child : Request b → Allowance)
    (x y : Bank R (Fin l) (X × E) (Fin s)) :
    let c := charge w half inv pay child x y
    let z := charge w half inv pay (fun _ => noneCost) x y
    let ledger := emitted w pay half inv x y
    c.time = z.time + (ledger.map fun q => (child q).time).sum ∧
    c.cap ≤ z.cap + (ledger.map fun q => (child q).cap).foldr max 0 ∧
    c.depth ≤ z.depth + (ledger.map fun q => (child q).depth).foldr max 0 := by
  dsimp only
  let v := calls (banks l s) (fun j _ => update inv (half:R) j) (order a m inv) (streams x y)
  let get := fun q : F × (i : Bool × Fin (l*s)) × (X → E → R) => child (request w pay q.1 q.2.2)
  simp only [emitted,List.map_map,Function.comp_def]
  refine ⟨field_time _ _ _ _ _ _ (fun j _ g => (child (request w pay j g)).time)
    (by intro j i g; exact (row_split w half inv pay child j g).1) _ _, ?_⟩
  apply field_space
  intro q hq
  have c := (row_split w half inv pay child q.1 q.2.2).2
  have mx {T : Type} (xs : List T) (f : T → ℕ) (t : T) (ht : t ∈ xs) : f t ≤ (xs.map f).foldr max 0 := by
    induction xs with
    | nil => cases ht
    | cons z zs ih => rcases List.mem_cons.mp ht with rfl | h <;> first
                      | exact le_max_left ..
                      | exact (ih h).trans (le_max_right ..)
  have sc := mx v (fun z => (get z).cap) q hq
  have sd := mx v (fun z => (get z).depth) q hq
  exact ⟨c.1.trans (Nat.add_le_add_left sc _),c.2.trans (Nat.add_le_add_left sd _)⟩

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPrice
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective scan factors for an entire packed spectral leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax LoomRegisters InterchangeBatch
open InterchangeROMRepair.Physical (Allowance)

theorem charge_eq (b n j p half : ℕ) (inv : Bool) (h : Header) (hdr : Tree) (rows width : ℕ) :
    localCharge b n j p half inv h hdr rows width =
      shapeCharge b n j h hdr rows + scanRate p half inv*(rows*(width+1)+1) := by
  dsimp only [localCharge,shapeCharge,scanRate]
  ring

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPriceHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable row support for the mask, pivot and saved headers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeROMAddress InterchangeAddress

theorem shapeCharge_le {I J : Type} [DecidableEq J] {b n : ℕ} (ord : J ≃ Fin n)
    (P G B : I → Tape) (f l : I → ℕ) (j : J)
    (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree) (u : I)
    (hb : 2 ≤ b) (ok : ∀ k ∈ P u ++ G u ++ B u, 2 ≤ k ∧ k ≤ b) :
    let q := child ord P G B f l j v u
    let h := header (f u) (P u) (G u) (B u)
    let N := countRows (b:=b) ord P G B f u
    shapeCharge b n (ord j) h q.header N ≤ headerPrice b n*N := by
  intro q h N
  let z : Descriptor := (Physical.Mask.parameter b n (ord j).val,h)
  have hc : q.header = send (InterchangeROMMaskCompile.desc z).2 := by
    rw [show InterchangeROMMaskCompile.desc z = _ from
      InterchangeROMMaskCompile.desc_numeric ord (P u) (G u) (B u) b (f u) j j]
    rfl
  have hp : (size z+1)^deg ≤ ((4*b+8*n+24)^deg*factor)*N :=
    (Physical.Mask.shape_power deg).choose_spec ord j (P u) (G u) (B u) hb ok (f u)
  have htotal := (polynomial.choose_spec.choose_spec z).trans (Nat.mul_le_mul_left coeff hp)
  have hexp : shapeCharge b n (ord j) h q.header N = maskK*N + overhead z := by
    rw [hc]
    change maskK*(N+((size z+1)^maskD)+1) + headerTime (singletonSpec z) h pivotK pivotDegree +
      110*(size (InterchangeROMMaskCompile.desc z).2+3) + 2001*size h + 2010 =
        maskK*N + overhead z
    simp only [overhead,show z.2 = h from rfl,Nat.mul_add]
    omega
  rw [hexp,headerPrice,Nat.add_mul]
  refine Nat.add_le_add_left (htotal.trans ?_) _
  simp only [Physical.Mask.linearPrice,Nat.mul_assoc,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (by omega)

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepLinear
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Template-computable linear time and peak space for a compiled spectral sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

variable {I J D : Type} [DecidableEq J] {b n : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ) (pay : I → Series D)
  (j : J) (p half : ℕ) (inv : Bool)
  (x : (i : I) → domain (J:=J) (b:=b) P G B f i → D → ZMod (p+1)) (i : I)

theorem native_linear_cost (ac : Allowance) (hb : 2 ≤ b)
    (ok : ∀ k ∈ P i ++ G i ++ B i, 2 ≤ k ∧ k ≤ b) (hw : (pay i).count ≤ l i) :
    let rows := layoutRows (b:=b) ord P G B f i
    let a := nativeCost ord P G B f l pay j p half inv x i ac
    let v := rate b n p half inv*(rows.count*(l i+1)+1)
    a.time ≤ ac.time+v ∧ a.cap ≤ ac.cap+v ∧ a.depth ≤ ac.depth+v := by
  let q := request ord P G B f l pay j p x i
  let rows := layoutRows (b:=b) ord P G B f i
  let a := nativeCost ord P G B f l pay j p half inv x i ac
  let T := shapeCharge b n (ord j) (header (f i) (P i) (G i) (B i)) q.header rows.count
  let V := rows.count*(l i+1)+1
  have H : T ≤ headerPrice b n*rows.count :=
    shapeCharge_le ord P G B f l j (data P G B f pay p x) i hb ok
  have hv : rows.count ≤ V := by dsimp [V]; rw [Nat.mul_add,Nat.mul_one]; omega
  have bound : T ≤ headerPrice b n*V := H.trans (Nat.mul_le_mul_left _ hv)
  have hh := native_cost_le_q684 ord P G B f l pay j p half inv x i hw ac
  dsimp only at hh
  rw [charge_eq] at hh
  change a.time ≤ ac.time+(T+scanRate p half inv*V) ∧ a.cap ≤ ac.cap+(T+scanRate p half inv*V) ∧
    a.depth ≤ ac.depth+(T+scanRate p half inv*V) at hh
  change a.time ≤ ac.time+rate b n p half inv*V ∧ a.cap ≤ ac.cap+rate b n p half inv*V ∧
    a.depth ≤ ac.depth+rate b n p half inv*V
  rw [rate,Nat.add_mul]
  omega

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankEstimate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform volume bounds for the two check-bank sweeps -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress InterchangeBatch
open Physical (Positions Allowance Bank)

variable {A J : Type} {D : A → Type}

private theorem list_limits (l : List A) (f : A → ℕ) (k : ℕ) (h : ∀ x ∈ l, f x ≤ k) :
    (l.map f).sum ≤ l.length*k ∧ (l.map f).foldr max 0 ≤ k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have u := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have v := h a (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,List.foldr_cons]
    omega

/-- Only the clock repeats its scan allowance at each field. The space of a
previous pass is available to the next one. -/
theorem field_limits (s : Series A) (h : Tree) (enc : (a : A) → D a → Tree)
    (op : J → (a : A) → D a → D a) (cost : J → (a : A) → D a → Allowance) (V K : ℕ)
    (volume : ∀ x : (a : A) → D a, (packet h (s.tab fun a => enc a (x a))).count+1 ≤ V)
    (price : ∀ j a d, (cost j a d).time ≤ K ∧ (cost j a d).cap ≤ K ∧ (cost j a d).depth ≤ K)
    (js : List J) (x : (a : A) → D a) :
    let z := fieldCost s h enc op cost js x
    z.time ≤ 1+js.length*((s.count+2)*(160*V)+s.count*K+2) ∧
    z.cap ≤ 172*V+K ∧ z.depth ≤ 172*V+K := by
  induction js generalizing x with
  | nil => have := volume x; simp only [fieldCost,List.length_nil,Nat.zero_mul,Nat.add_zero]; omega
  | cons j js ih =>
    let y a := op j a (x a)
    have rest := ih y
    dsimp only [y] at rest
    have vx := volume x
    have vy := volume y
    dsimp only [y] at vy
    have time := (list_limits s.explore (fun a => (cost j a (x a)).time) K
      (fun a _ => (price j a _).1)).1
    have cap := (list_limits s.explore (fun a => (cost j a (x a)).cap) K
      (fun a _ => (price j a _).2.1)).2
    have depth := (list_limits s.explore (fun a => (cost j a (x a)).depth) K
      (fun a _ => (price j a _).2.2)).2
    have v := Nat.mul_le_mul_left (s.count+2) (Nat.mul_le_mul_left 160 vx)
    simp only [fieldCost,packetCost,Series.tab,List.map_map,Function.comp_def,List.length_map,
      List.length_cons]
    rw [Nat.succ_mul js.length]
    dsimp only [Series.count,Series.tab] at rest v vx vy ⊢
    omega

private theorem forest_limit (s : Series A) (r : A → Tree) (Q : ℕ) (hr : ∀ a, (r a).count+1 ≤ Q) :
    (Task.forest id (s.tab r)).count ≤ s.count*Q+1 := by
  suffices g : ∀ xs : List A, (Task.forest id (xs.map r)).count ≤ xs.length*Q+1 from g s.explore
  intro xs
  induction xs with
  | nil => simp [Task.forest,Tree.count]
  | cons a xs ih =>
    have hb := hr a
    simp only [List.map_cons,Task.forest_cons,Tree.count,id_eq,List.length_cons,Nat.succ_mul]
    omega

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {E : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)
local notation "F" => Fin (a+m+a)

theorem local_limits (hb : 2 ≤ b) (ok : ∀ k ∈ P++G++S, 2 ≤ k ∧ k ≤ b) (H : ℕ)
    (hh : (send (header f P G S)).count ≤ H*((layout P G S a m b f).count*(w+1)+1))
    (pay : Series E) (hw : pay.count ≤ w) (half : ℕ) (inv : Bool) (x y : Bank R (Fin l) (X × E) (Fin s)) :
    let C := (layout P G S a m b f).count*(w+1)+1
    let n := 2*(l*s)
    let v := packetRate n p H
    let k := Sweep.rate b (a+m+a) p half inv
    let z := charge w half inv pay (fun _ => noneCost) x y
    z.time ≤ clockRate m n k v*C ∧ z.cap ≤ spaceRate k v*C ∧ z.depth ≤ spaceRate k v*C := by
  let rows := layout P G S a m b f
  let h := send (header f P G S)
  let C := rows.count*(w+1)+1
  let n := 2*(l*s)
  let v := packetRate n p H
  let k := Sweep.rate b (a+m+a) p half inv
  have pos : 1 ≤ C := by dsimp [C]; omega
  have bounded (x : Bool × Fin (l*s) → X → E → R) :
      (packet h ((banks l s).tab fun i => Sweep.row rows pay (x i))).count+1 ≤ v*C := by
    have hg (i) : (Sweep.row rows pay (x i)).count+1 ≤ (2*p+12)*C := by
      have hrow := (Sweep.packed_trees_q684 rows pay w p hw (fun _ => .eq) (x i)).2.2.2
      change _ ≤ (2*p+11)*C at hrow
      simpa only [show 2*p+12 = (2*p+11)+1 by omega,Nat.add_mul,Nat.one_mul] using Nat.add_le_add hrow pos
    have hf := forest_limit (banks l s) _ _ hg
    rw [banks_count] at hf
    change (Task.forest id _).count ≤ n*((2*p+12)*C)+1 at hf
    change h.count ≤ H*C at hh
    change (Tree.fork h _).count+1 ≤ (H+n*(2*p+12)+3)*C
    rw [show (H+n*(2*p+12)+3)*C = H*C + n*((2*p+12)*C) + 3*C by ring, Tree.count]
    omega
  have hcost (j : F) (_i : Bool × Fin (l*s)) (g : X → E → R) :
      let c := rowCost w half inv pay (fun _ => noneCost) j g
      c.time ≤ k*C ∧ c.cap ≤ k*C ∧ c.depth ≤ k*C := by
    simpa only [rowCost,C,k,rows,layout,noneCost,Nat.zero_add] using Sweep.native_linear_cost (Equiv.refl F) (fun _ : Unit => P) (fun _ => G) (fun _ => S)
      (fun _ => f) (fun _ => w) (fun _ => pay) j p half inv (fun _ => g) () noneCost hb ok hw
  have out := field_limits (banks l s) h (fun _ => Sweep.row rows pay) (fun j _ => update inv (half:R) j)
    (fun j _ => rowCost w half inv pay (fun _ => noneCost) j) (v*C) (k*C) bounded hcost
    (order a m inv) (streams x y)
  rw [banks_count,order_length] at out
  have clk : 1+m*((n+2)*(160*(v*C))+n*(k*C)+2) ≤ clockRate m n k v*C := by
    have m2 : 2 ≤ 2*C := by omega
    have v1 := Nat.add_le_add_left m2 ((n+2)*(160*(v*C))+n*(k*C))
    have v2 : (n+2)*(160*(v*C))+n*(k*C)+2*C = ((n+2)*(160*v)+n*k+2)*C := by ring
    calc
      _ ≤ C+m*(((n+2)*(160*v)+n*k+2)*C) := Nat.add_le_add pos (Nat.mul_le_mul_left _ (v1.trans_eq v2))
      _ = _ := by unfold clockRate; ring
  have sp : 172*(v*C)+k*C=spaceRate k v*C := by dsimp [spaceRate] <;> ring
  exact ⟨out.1.trans clk,out.2.1.trans_eq sp,out.2.2.trans_eq sp⟩

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankPrice
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable time and space coefficients for both compiled check banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress InterchangeBatch
open Physical (Positions Allowance Bank sweep directions)
open InterchangeSpectralFibre (lift)

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {E : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)
local notation "F" => Fin (a+m+a)

/-- The price bound uses the computed template coefficients and the actual
payload width. Additive time and peak occupancy range over the same ledger. -/
theorem charge_le (hm : 0 < m) (hb : 2 ≤ b) (ok : ∀ k ∈ P++G++S, 2 ≤ k ∧ k ≤ b)
    (pay : Series E) (hw : pay.count ≤ w) (half : ℕ) (inv : Bool) (child : Request b → Allowance)
    (x y : Bank R (Fin l) (X × E) (Fin s)) :
    let C := (layout P G S a m b f).count*(w+1)+1
    let k := price a m l s b p half inv
    let c := charge w half inv pay child x y
    let ledger := emitted w pay half inv x y
    c.time ≤ k.1*C + (ledger.map fun q => (child q).time).sum ∧
    c.cap ≤ k.2*C + (ledger.map fun q => (child q).cap).foldr max 0 ∧
    c.depth ≤ k.2*C + (ledger.map fun q => (child q).depth).foldr max 0 := by
  let hs := header f P G S
  let N := (layout P G S a m b f).count
  have ad := Sweep.shapeCharge_le (b:=b) (Equiv.refl F) (fun _ : Unit => P) (fun _ => G) (fun _ => S)
    (fun _ => f) (fun _ => w) (⟨0,by omega⟩ : F) (fun _ _ => .atom false) () hb ok
  have hd : (send hs).count ≤ Sweep.headerPrice b (a+m+a)*N := by
    apply le_trans _ ad
    dsimp only [Sweep.shapeCharge]
    change (send hs).count ≤ _ + _ + _ + 2001*(send hs).count + _
    omega
  have vw : N ≤ N*(w+1)+1 := by rw [Nat.mul_add,Nat.mul_one]; omega
  have v := hd.trans (Nat.mul_le_mul_left _ vw)
  have loc := local_limits hb ok _ v pay hw half inv x y
  have tot := charge_split w half inv pay child x y
  dsimp only at loc tot ⊢
  exact ⟨tot.1.trans_le (Nat.add_le_add_right loc.1 _),
    tot.2.1.trans (Nat.add_le_add_right loc.2.1 _),tot.2.2.trans (Nat.add_le_add_right loc.2.2 _)⟩

end InterchangeROMRepair.SweepBank

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Open execution on the exact recursive ledger of a spectral sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress InterchangeBatch
open Physical (Positions Allowance Bank sweep directions)
open InterchangeSpectralFibre (lift)

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank (fields_map)

/-- Each row callback is required only for the field, lane and current data that reach it. -/
theorem fields_bounded_on {A J : Type} {D : A → Type} (s : Series A) (h : Tree) (enc : (a : A) → D a → Tree)
    (op : J → (a : A) → D a → D a) (child : J → Cmd) (cost : J → (a : A) → D a → Allowance)
    (env : Env) (js : List J) (x : (a : A) → D a)
    (hc : ∀ q ∈ calls s op js x,
      Run env (child q.1) (.fork h (enc q.2.1 q.2.2)) (enc q.2.1 (op q.1 q.2.1 q.2.2))
        (cost q.1 q.2.1 q.2.2)) :
    Run env (fields s.count child js) (packet h (s.tab fun a => enc a (x a)))
      (packet h (s.tab fun a => enc a (eval op js x a))) (fieldCost s h enc op cost js x) := by
  induction js generalizing x with
  | nil => exact fun r base hr => BoundedFits.pass (hr.pile 0 _)
  | cons j js ih =>
    let y a := op j a (x a)
    have first := bank_bounded s h (fun a => enc a (x a)) (fun a => enc a (y a)) (child j)
      (fun a => cost j a (x a)) env (fun a => hc (j,⟨a,x a⟩)
        (List.mem_append_left _ (List.mem_map.mpr ⟨a,s.complete a,rfl⟩)))
    have rest := ih y (fun q hq => hc q (List.mem_append_right _ hq))
    exact Sweep.run_join first rest

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {E : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)
local notation "F" => Fin (a+m+a)

/-- The two physical check banks execute from the recursive answers on their emitted requests. -/
theorem command_bounded_on [Fact (p+1).Prime] (hb : 2 ≤ b) (hp : solid P) (hg : solid G) (hs : solid S)
    (pay : Series E) (hw : pay.count ≤ w) (parent : Cmd) (env : Env)
    (child : Request b → Allowance)
    (half : ℕ) (inv : Bool) (x y : Bank R (Fin l) (X × E) (Fin s))
    (hc : ∀ q ∈ emitted w pay half inv x y,
      Run (parent::env) parent ((Request.job b).issue q) ((Request.job b).reply q) (child q)) :
    let h := send (header f P G S)
    let rows := layout P G S a m b f
    Run (parent::env) (command a m l s b p half inv) (packet h (packed rows pay x ++ packed rows pay y))
      (packet h (packed rows pay (sweep (lift (directions inv (half:R))) x) ++
        packed rows pay (sweep (lift (directions inv (half:R))) y)))
      (fieldCost (banks l s) h (fun _ => Sweep.row rows pay) (fun j _ => update inv (half:R) j)
        (fun j _ => rowCost w half inv pay child j) (order a m inv) (streams x y)) := by
  let rows := layout P G S a m b f
  let h := send (header f P G S)
  let c j := Sweep.nativeCommand b (a+m+a) j p half inv
  have run := fields_bounded_on (banks l s) h (fun _ => Sweep.row rows pay)
    (fun j _ => update inv (half:R) j) (c ∘ Fin.val)
    (fun j _ => rowCost w half inv pay child j) (parent::env) (order a m inv) (streams x y) (by
      intro q hq
      exact Sweep.native_bounded (Equiv.refl F) (fun _ : Unit => P) (fun _ => G) (fun _ => S)
        (fun _ => f) (fun _ => w) (fun _ => pay) q.1 p half inv (fun _ => q.2.2) () parent env _
        hb hp hg hs hw (hc _ (List.mem_map.mpr ⟨q,hq,rfl⟩)))
  rw [←fields_map,slots_eq,banks_count,native_eval,tab_streams,tab_streams] at run
  exact run

/-- The price is charged over the same requests that supply the recursive executions. -/
theorem command_priced_on_q684_oai [Fact (p+1).Prime]
    (hm : 0 < m) (hb : 2 ≤ b) (ok : ∀ k ∈ P++G++S, 2 ≤ k ∧ k ≤ b)
    (pay : Series E) (hw : pay.count ≤ w) (parent : Cmd) (env : Env) (child : Request b → Allowance)
    (half : ℕ) (inv : Bool) (x y : Bank R (Fin l) (X × E) (Fin s))
    (hc : ∀ q ∈ emitted w pay half inv x y,
      Run (parent::env) parent ((Request.job b).issue q) ((Request.job b).reply q) (child q)) :
    let h := send (header f P G S)
    let rows := layout P G S a m b f
    let C := rows.count*(w+1)+1
    let k := price a m l s b p half inv
    let qs := emitted w pay half inv x y
    Run (parent::env) (command a m l s b p half inv) (packet h (packed rows pay x ++ packed rows pay y))
      (packet h (packed rows pay (sweep (lift (directions inv (half:R))) x) ++
        packed rows pay (sweep (lift (directions inv (half:R))) y)))
      ⟨k.1*C+(qs.map fun q => (child q).time).sum,
       k.2*C+(qs.map fun q => (child q).cap).foldr max 0,
       k.2*C+(qs.map fun q => (child q).depth).foldr max 0⟩ := by
  intro h rows C k qs r base hr
  have hp : solid P := fun z hz => (ok z (by simp [hz])).1
  have hg : solid G := fun z hz => (ok z (by simp [hz])).1
  have hs : solid S := fun z hz => (ok z (by simp [hz])).1
  have run := command_bounded_on hb hp hg hs pay hw parent env child half inv x y hc r base hr
  have ht := charge_le hm hb ok pay hw half inv child x y
  exact run.mono ht.1 (Nat.add_le_add_left ht.2.1 _) ht.2.2

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.command_priced_on_q684_oai := @OAI.Computability.NearSquareRoot.InterchangeROMRepair.SweepBank.command_priced_on_q684_oai
