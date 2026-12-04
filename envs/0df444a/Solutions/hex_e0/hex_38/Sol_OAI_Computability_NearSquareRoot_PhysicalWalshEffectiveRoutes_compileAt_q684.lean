-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.PhysicalWalshEffectiveRoutes.compileAt_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:03:22.427671+00:00
-- url     : https://prove2.me/submissions/1f6ac7f6-62ae-4a26-8be3-f2eef3ab4172

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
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
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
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
import Mathlib.Order.Interval.Finset.Fin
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
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedBranch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

end BoundedFits

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterConstructors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-register constructors for P192 commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code

namespace Easy
variable {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z] {R : ℕ}
variable {f : X → Y} {g : Y → Z}

theorem identity : Easy R (id (α := X)) :=
  (
      Exists.intro Prog.pass
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R Prog.pass),
          Exists.intro 1 fun (x : X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.pass (pile 0 (send x) r))
              (Eq.mpr (id (congrArg (fun (_a : ℕ) => 1 ≤ _a) (one_mul (size x + 1)))) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≤ size x + 1)))⟩)

theorem clone (hR : 3 ≤ R) : Easy R (fun x : X => (x,x)) :=
  (
      Exists.intro (Prog.join (Code.clone 0 1 2) (Prog.join (move 1 0 2) (pack 0)))
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join (Code.clone 0 1 2) (Prog.join (move 1 0 2) (pack 0)))),
          Exists.intro 100 fun (x : X) (env : Env) (r : Deck) =>
            have ha := fits_clone ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1)) (send x) env r;
            have hb := fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) (send x) env (pile 0 (send x) r);
            Fits.mono
              (Fits.join
                (Eq.mp
                  (congrArg (fun (_a : Deck) => Fits env (Code.clone 0 1 2) (pile 0 (send x) r) _a (45 * (send x).count))
                    (pile_comm 0 (send x) r 1 (send x) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                  ha)
                (Fits.join hb (fits_pack (send x) (send x) r 0 env)))
              (id ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 45 * (send x).count + (42 * (send x).count + 1 + 2) + 2 ≤ 100 * ((send x).count + 1))))⟩)

end Easy

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable families of register-bounded linear tree commands

The command file depends effectively on its parameter. The running-time
constant may depend on that same parameter, and the occupied register
indices have a common bound across the entire family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P Q X Y Z : Type} [Primcodable P] [Primcodable Q] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem Runs.comp {c d : Cmd} {f : X → Y} {g : Y → Z} (hs : Runs c f) (ht : Runs d g) :
    Runs (c.join d) (fun x => g (f x)) := by
  have fe : Code.Easy f := ⟨c,hs⟩
  obtain ⟨k,hk⟩ := fe.length
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  refine ⟨u+v*(k+1)+2,fun x env r => ((hu x env r).join (hv (f x) env r)).mono ?_⟩
  have he : size (f x)+1 ≤ (k+1)*(size x+1) := by
    have h := hk x
    simp only [Nat.succ_mul, Nat.mul_succ] at *
    omega
  have hv' := Nat.mul_le_mul_left v he
  simpa only [Nat.add_mul, Nat.mul_assoc] using
    (show u*(size x+1) + v*(size (f x)+1)+2 ≤
      (u+v*(k+1)+2)*(size x+1) by
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
        omega)

namespace Family

theorem fixed {f : X → Y} (h : RegisterWitness.Easy R f) :
    Family R (fun _ : P => f) := by
  obtain ⟨c,hR,hc⟩ := h
  exact ⟨fun _ => c,effective_const ltr c,fun _ => ⟨hR,hc⟩⟩

theorem identity : Family R (fun _ : P => id (α := X)) := fixed RegisterWitness.Easy.identity

theorem comp {f : P → X → Y} {g : P → Y → Z} (hf : Family R f) (hg : Family R g) :
    Family R (fun p x => g p (f p x)) := by
  obtain ⟨c,ce,cs⟩ := hf
  obtain ⟨d,de,ds⟩ := hg
  refine ⟨fun p => .join (c p) (d p),ce.join de,fun p => ⟨⟨(cs p).1,(ds p).1⟩,?_⟩⟩
  exact Runs.comp (cs p).2 (ds p).2

end Family
end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product constructors for effective linear commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P X Y Z : Type} [Primcodable P] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem Runs.left {c : Cmd} {f : X → Y} (h : Runs c f) :
    Runs (leftCmd c) (fun x : X × Z => (f x.1,x.2)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C+7, fun x env r => ?_⟩
  apply (fits_pair ((hc x.1 env (pile 0 (send x.2) r)).join (fits_pack _ _ _ _ _))).mono
  rw [size_prod, Nat.add_mul]
  have hc' := Nat.mul_le_mul_left C (show size x.1+1 ≤ size x.1+size x.2+1+1 by omega)
  omega

theorem Runs.right {c : Cmd} {f : X → Y} (h : Runs c f) :
    Runs (rightCmd c) (fun x : Z × X => (x.1,f x.2)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨91+C,fun x env r => ?_⟩
  have h₁ := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) (send x.1) env (pile 0 (send x.2) r)
  have h₂ := hc x.2 env (pile 1 (send x.1) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₁
  have h₃ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) (send x.1) env (pile 0 (send (f x.2)) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₃
  refine (fits_pair (h₁.join (h₂.join (h₃.join (fits_pack _ _ _ _ _))))).mono ?_
  rw [size_prod, Nat.add_mul]
  have hc' := Nat.mul_le_mul_left C (show size x.2+1 ≤ size x.1+size x.2+1+1 by omega)
  have hsize : (send x.1).count = size x.1 := rfl
  rw [hsize]
  omega

namespace Family

theorem left {f : P → X → Y} (hR : 1 ≤ R) (h : Family R f) :
    Family R (fun p (x : X × Z) => (f p x.1,x.2)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨_,effective_left he,fun p => ⟨within_left hR (hc p).1, (hc p).2.left⟩⟩

theorem right {f : P → X → Y} (hR : 3 ≤ R) (h : Family R f) :
    Family R (fun p (x : Z × X) => (x.1,f p x.2)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨_,effective_right he,fun p => ⟨within_right hR (hc p).1, (hc p).2.right⟩⟩

theorem pair {f : P → X → Y} {g : P → X → Z} (hR : 3 ≤ R) (h : Family R f) (h' : Family R g) :
    Family R (fun p x => (f p x,g p x)) :=
  ((fixed (RegisterWitness.Easy.clone hR)).comp (left (by omega) h)).comp (right hR h')

end Family
end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling stream operations in the scope of a recursive Walsh call

The local scan constant can depend on the fixed instruction template. Each
execution of the recursive command is charged its supplied time exactly once.
The child arena has coefficient one even when several children are executed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space

variable {U X Y : Type*} {m : Meter U} {n n' : ℕ} {u : X → U} {q r v : X → Tree}

namespace ClosedRuns

variable {c : Cmd} {time space : X → ℕ}

theorem mono {time' space' : X → ℕ} (h : ClosedRuns c time space q r)
    (ht : ∀ x, time x ≤ time' x) (hs : ∀ x, space x ≤ space' x) : ClosedRuns c time' space' q r := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun x env p b hb => ?_⟩
  have t := Nat.mul_le_mul_left C (Nat.succ_le_succ (ht x))
  have s := Nat.mul_le_mul_left C (Nat.succ_le_succ (hs x))
  exact (h x env p b hb).mono t (Nat.add_le_add_left s b) s

end ClosedRuns

namespace Runs

theorem closed {c : Cmd} (h : ClosedRuns c (m.scan ∘ u) (m.arena ∘ u) q r) : Runs c m 0 u q r := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun x env t s _ p b hp => ?_⟩
  exact (h x env p b hp).mono (by simp) (by dsimp only [Function.comp_apply]; omega)
    (by dsimp only [Function.comp_apply]; omega)

end Runs

namespace Runs

theorem seq {c d : Cmd} (h : Runs c m n u q r) (g : Runs d m n' u r v) :
    Runs (c.join d) m (n+n') u q v := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g⟩ := g
  refine ⟨C+D+2,fun x env t s ok p b hp => ?_⟩
  have h₁ := h x env t s ok p b hp
  have h₂ := g x env t s ok p b hp
  let peak := (C+D+2)*(m.arena (u x)+1)+s
  have ec : C*(m.arena (u x)+1)+s+1 ≤ peak := by dsimp only [peak]; simp only [Nat.add_mul]; omega
  have ed : D*(m.arena (u x)+1)+s ≤ peak := by dsimp only [peak]; simp only [Nat.add_mul]; omega
  exact ((h₁.mono le_rfl (Nat.add_le_add_left (by omega : _ ≤ peak) b) le_rfl).join
    (h₂.mono le_rfl (Nat.add_le_add_left ed b) ed) ec).mono
    (by simp only [Nat.add_mul]; omega) le_rfl le_rfl

/-- The left input field is at the stack head. A sibling bank remains parked
beneath it throughout a child invocation, costing only its resident volume. -/
theorem left {c : Cmd} (h : Runs c m n u q r) (spect : X → Tree) (D : ℕ)
    (hs : ∀ x, (spect x).count ≤ D*(m.arena (u x)+1)) :
    Runs (splitRoot 0 (fun _ => .pass) (c.join (pack 0))) m n u
      (fun x => .fork (q x) (spect x)) (fun x => .fork (r x) (spect x)) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C+D+8, fun x env t s ok p b hp => ?_⟩
  let cap := b + ((C+D+8)*(m.arena (u x)+1)+s)
  let dep := (C+D+8)*(m.arena (u x)+1)+s
  have sub := h x env t s ok (pile 0 (spect x) p) _ (hp.pile 0 _)
  have room : b+(spect x).count+(C*(m.arena (u x)+1)+s)+1 ≤ cap := by
    dsimp [cap]; simp only [Nat.add_mul]; have := hs x; omega
  have ret : C*(m.arena (u x)+1)+s+1 ≤ dep := by dsimp [dep]; simp only [Nat.add_mul]; omega
  have first := sub.mono le_rfl (by omega : _ ≤ cap) le_rfl
  obtain ⟨_,_,run⟩ := sub
  have fin := (show DeckCap _ (pile 0 (r x) (pile 0 (spect x) p)) from run.finish).coverFork.mono room
  have ini := (show DeckCap _ (pile 0 (q x) (pile 0 (spect x) p)) from run.start).coverFork.mono room
  have full := BoundedFits.pair (c := fun _ => .pass)
    (first.join (BoundedFits.pack _ _ _ _ env (depth := dep) fin) ret) ini (by omega)
  exact full.mono (by simp only [Nat.add_mul]; omega) le_rfl le_rfl

end Runs

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoom
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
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

theorem discard_within {R i : ℕ} (hi : i < R) : Within R (discard i) :=
  forward_within hi (by simp)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyTally
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting a parameter-dependent unary literal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily.Family

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

theorem tally {P X : Type} [Primcodable P] [Codec X] {R : ℕ} (hR : 1 ≤ R)
    (n : P → ℕ) (hn : Computable n) :
    Family R (fun p => fun _ : X => Code.tally (n p)) := by
  let ruler (p : P) := send (Code.tally (n p))
  refine ⟨fun p => (discard 0).join (Task.prepare 0 (ruler p)),
    (effective_const ltr _).join (PhysicalWalshCompile.effective_tally_prepare.comp hn),?_⟩
  intro p
  refine ⟨⟨LoomRegisters.discard_within hR, (RegisterWitness.prepare_within _).mpr hR⟩,
    20+5*(ruler p).count,fun x env r => ?_⟩
  change Fits env _ (pile 0 (send x) r) (pile 0 (ruler p) r) (_*((send x).count+1))
  apply ((fits_discard _ _ _ _).join (Task.fits_prepare 0 (ruler p) env r)).mono
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

end KernelEffectiveFamily.Family

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.joinColumns_single _root_.OAI.Computability.NearSquareRoot.RegisterTagCoded.columnUnrank_rank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the normalized scale pass to one physical row bank

Leading spectator positions repeat the whole table, and trailing positions
repeat each table entry. The records for different spectator positions are
independent. At each address a finite tag selects a fixed dyadic operation on
one complex record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleBank
open IntegerMultiplication Code KernelPass
open KernelScaleStream (singleColumns tag )
open KernelScaleSpectator (expand)

variable {a q : ℕ} {I F : Type} (L : Layout a I F)

theorem count_eq (i : I) : (L.rows i).length = L.prefixCount i *
    (2^(width L i) * L.suffixCount i) := by
  simpa [width, KernelSelector.addressColumns] using congrArg List.length (L.address_order i)

end KernelScaleBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshAgendaOps
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framing specified commands for a Walsh agenda -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.AgendaOps

open IntegerMultiplication Code Space EffectiveBoundedTask

variable {I : Type} {c d : Cmd} {t s t' s' : I → ℕ} {u v w : I → Tree}

theorem easy {X Y : Type} [Codec X] [Codec Y] {f : X→Y} (h : Easy f) (x : I → X) :
    EffectiveBoundedTask.Runs h.choose (fun i => size (x i)) (fun i => size (x i)+size (x i))
      (fun i => send (x i)) (fun i => send (f (x i))) := by
  apply EffectiveBoundedTask.Runs.of_time
  obtain ⟨C,hc⟩ := h.choose_spec
  exact ⟨C,fun i => hc (x i)⟩

end PhysicalWalsh.AgendaOps

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounded grid primitives on a shared row-bank header

The packet carries the address-count and record-width rulers for mixing and the
three shape rulers for producing the scale table. A fixed rearrangement places
the required header at the head of the work stack and restores the full header
with the result. Every primitive works on arbitrary admissible intermediate rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication Code Space PhysicalWalsh KernelPass

variable {a q i o : ℕ} {U X F : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

private theorem count_bounds (u : U) : L.prefixCount u ≤ (L.rows u).length ∧
    L.suffixCount u ≤ (L.rows u).length := by
  rw [KernelScaleBank.count_eq]
  have h := L.prefix_pos u
  have s := L.suffix_pos u
  have powpos : 0 < 2 ^ KernelScaleBank.width L u := pow_pos (by decide) _
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.mul_pos powpos s),
    (Nat.le_mul_of_pos_left _ powpos).trans (Nat.le_mul_of_pos_left _ h)⟩

theorem fitsLayout {m : Meter U} (hm : ∀ u, 20*(budget L w u+1) ≤ m.arena u) :
    FitsLayout m (layout L w) := by
  constructor
  · intro u
    apply le_trans _ (hm u)
    have hN : (L.rows u).length+1 ≤ budget L w u := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hw : KernelScaleBank.width L u+w u+1 ≤ budget L w u := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hp := (count_bounds L u).1
    have hs := (count_bounds L u).2
    simp only [layout, header, KernelScaleBank.header, size_prod, size_tally,tally_length]
    omega
  · intro u x
    apply le_trans _ (hm u)
    have bound (l : List F) : size (l.map fun z => Dusk.mark (x z)) ≤ l.length*(4*(w u+1)+4)+1 := by
      induction l with
      | nil => simp
      | cons z l ih =>
        simp only [List.map_cons, List.length_cons, size_cons, Dusk.volume]
        rw [Nat.succ_mul l.length]; omega
    have V : (L.rows u).length*(w u+1) ≤ budget L w u := by
      apply Nat.mul_le_mul (Nat.le_succ _) (by omega)
    have N : (L.rows u).length+1 ≤ budget L w u := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change size ((L.rows u).map _) ≤ _
    have h := bound (L.rows u)
    rw [Nat.mul_add, Nat.mul_left_comm _ 4] at h
    omega

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective geometry of a recursive Walsh piece

A compact descriptor stores the level, active bit count, and word width in
unary, and both spectator lengths in binary. From this descriptor one fixed
tape program computes the new descriptor for a given child slot. Unary layout
rulers used by a bank pass can be expanded separately at their encoded size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Header

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh

theorem scale_exact (A : ℕ) (s : Shape) :
    scale A s = 2*(s.level + grow A s.level + (s.w+1) + Nat.clog 2 (s.pref+1) + Nat.clog 2 (s.suff+1))+9 := by
  simp only [scale, wire, size_prod, size_tally, binary, Bits.size_word,tally_length, Bits.phrase_length] <;> ring

variable (A W : ℕ)

/-- The active size of the physical grid at a nonbase node is exactly the
number of address bits written in its compact descriptor. -/
theorem grid_width (a : ℕ) (s : Shape) (hs : 0 < s.level) :
    KernelScaleBank.width (coords a W) s = grow (a+1) s.level := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  change (a+1)*(2*(a+1)^(s.level-1)) = 2*(a+1)^s.level
  rw [hj,Nat.succ_sub_one, pow_succ]; ring

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSpec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A concrete recursive invocation on a flat stream of grid records

The semantic index carries divisibility and accumulator range proofs. The
machine sees only the compact descriptor and the list of marked complex grid
records. Its output is the recursively evaluated transform in the same order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code Space KernelPass PhysicalWalsh

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

theorem allowance_mono {A d e : ℕ} (h : d ≤ e) (s : Shape) : allowance A d s ≤ allowance A e s :=
  Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) h) _

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshContext
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the recursion descriptor across the fixed-grid plan

The header on the tape consists of the arithmetic shape rulers and the current
node's descriptor. An arithmetic instruction consumes the same rulers as before
and restores the descriptor. Address instructions receive the entire header so
that a child entry point can construct its new shape from physical data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshContext

open IntegerMultiplication Code KernelPass Space PhysicalWalsh
open PhysicalWalshGrid (Header Row mix scale)

variable {a i o : ℕ} {U F X D : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ) (desc : U → D)

variable (xor : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (child : Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (xorReady : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Prop)
  (childReady : Fin (a+1) → ∀ u, Row L w u → Prop)

variable [Codec D]

variable {m : Meter U} (hm : ∀ u, routeArena L w desc u ≤ m.arena u)
include hm

theorem fitsLayout : FitsLayout m (routeLayout L w desc) := by
  let base : Meter U := {
    scan := fun u => 20*(PhysicalWalshGrid.budget L w u+1)
    arena := fun u => 20*(PhysicalWalshGrid.budget L w u+1)
    arena_le := fun _ => le_rfl
    permit := m.permit }
  have sizes : FitsLayout base (PhysicalWalshGrid.layout L w) := PhysicalWalshGrid.fitsLayout L w (fun _ => le_rfl)
  constructor
  · intro u
    apply le_trans _ (hm u)
    have hh := sizes.header u
    change size (PhysicalWalshGrid.header L w u) ≤ 20*(PhysicalWalshGrid.budget L w u+1) at hh
    change size (PhysicalWalshGrid.header L w u, desc u) ≤ _
    rw [size_prod]
    exact Nat.add_le_add_right (Nat.add_le_add_right hh _) _
  · intro u x
    apply (sizes.row u x).trans
    apply le_trans _ (hm u)
    dsimp only [base,routeArena]; omega

end PhysicalWalshContext

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrameScan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Changing a serialized Walsh bank's shape header during a linear scan

The original descriptor is retained while a temporary field controls the
stream transform. A second expanded header accompanies the resulting bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space

variable {I H K G A B : Type} [Codec H] [Codec K] [Codec G] [Codec A] [Codec B]
  {V : I → ℕ} {q r : I → Tree}

private theorem toCarries (h : BoundedTask V V q r) : Carries (fun i => (V i:ℝ)+1) q r := by
  obtain ⟨C,cap⟩ := h.endpointSize
  refine ⟨Sized.natural h.forget,C,fun i => ?_⟩
  change ((q i).count : ℝ) ≤ C * ((V i : ℝ)+1)
  exact_mod_cast (le_max_left ..).trans (cap i)

private theorem ofCarries (h : Carries (fun i => (V i:ℝ)+1) q r) : BoundedTask V V q r := by
  obtain ⟨D,cap⟩ := h.small
  have c : Task (fun i => V i + 1) q r := by
    simpa only [← Nat.cast_add_one, Nat.ceil_natCast] using h.runs.release
  apply (BoundedTask.of_time c).bound 2 (D+2) <;> intro i
  · omega
  · have hc := cap i
    change ((q i).count : ℝ) ≤ D * ((V i : ℝ)+1) at hc
    have z : (q i).count ≤ D*(V i+1) := by exact_mod_cast hc
    rw [Nat.add_mul]; omega

variable (h : I → H) (k : I → K) (g : I → G) (a : I → A) (b : I → B)
  (cuts : BoundedTask V V (send ∘ h) (send ∘ k)) (grid : BoundedTask V V (send ∘ h) (send ∘ g))
  (transform : BoundedTask V V (fun i => send (k i,a i)) (fun i => send (k i,b i)))

include cuts grid transform

set_option maxHeartbeats 1200000 in
/-- Lift a header-preserving stream transform to a descriptor input. Both
physical header programs and the scan run on the same fixed machine. -/
theorem framePrepare : BoundedTask V V (fun i => send (h i,a i))
    (fun i => send ((g i,h i),b i)) := by
  let v i := (V i:ℝ)+1
  have ck := toCarries cuts
  have cg := toCarries grid
  have ct := toCarries transform
  have keep := Carries.idles cg.budget cg.small
  have keys := ck.twice (cg.twice keep)
  have av := (show Volume v (fun i => Tree.fork (send (k i)) (send (a i))) from ct.small).right
  have initial : Carries v (fun i => send (h i,a i)) (fun i => send ((k i,g i,h i),a i)) := keys.first av
  let prepare (z : (K × G × H) × A) := ((z.1.1,z.2),z.1.2)
  let finish (z : (K × B) × (G × H)) := (z.2,z.1.2)
  have ep : Easy prepare := ((Easy.fst.compose Easy.fst).pair Easy.snd).pair (Easy.fst.compose Easy.snd)
  have ef : Easy finish := Easy.snd.pair (Easy.fst.compose Easy.snd)
  have opening : Carries v (fun i => send (h i,a i)) (fun i => send ((k i,a i),g i,h i)) :=
    initial.chain (Carries.func initial.budget initial.out prepare ep)
  have run : Carries v (fun i => send (h i,a i)) (fun i => send ((k i,b i),g i,h i)) :=
    opening.chain (ct.first (cg.out.fork cg.small cg.budget))
  have close := run.chain (Carries.func run.budget run.out finish ef)
  exact ofCarries close

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeIO
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address-ordered tape input and output of a recursive Walsh template

A nonterminal has complete batches of `W` spectator blocks. The split and
merge tape programs preserve the two layout rulers. Their returned records
are those at the parent ordinals given by `lane` and `unlane`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code PhysicalWalsh PhysicalWalsh.ChildLanes Space

/-- The grid-template header enumerates exactly `groups * inner` scalar
addresses on each lane of a nonterminal node. -/
theorem coords_range (a W : ℕ) (s : Shape) (hs : 0 < s.level) :
    (coords a W).rows s = List.range (groups W s * inner (a+1) s) := by
  have w := Header.grid_width W a s hs
  change (a+1)*(2*(a+1)^(s.level-1)) = grow (a+1) s.level at w
  change List.range (groups W s * (2^((a+1)*(2*(a+1)^(s.level-1)))*s.suff)) = _
  rw [w]
  rfl

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One Walsh ruler generator over explicit routing parameters

Arity, batch width, both slot ordinals and reserve degree arrive on the tape
beside the node descriptor. Binary magnitudes use short words. Tally expansion
is charged separately at the size of its output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapRulers

open IntegerMultiplication Code Strip Staff Carry PhysicalWalsh PhysicalWalshNode Space

private theorem key : regime.Has input := regime.self
private theorem literals : regime.Has (fun t => (input t).1) := key.ez Easy.fst

theorem wire : regime.Has descriptor := key.ez Easy.snd
theorem arity : Realizes regime (fun t => t.a+1) := literals.ez Easy.fst
theorem batch : Realizes regime World.W := literals.ez (Easy.snd.compose Easy.fst)
theorem src : Realizes regime (fun t => t.src.val) := literals.ez ((Easy.snd.compose Easy.snd).compose Easy.fst)
theorem dst : Realizes regime (fun t => t.dst.val) :=
  literals.ez (((Easy.snd.compose Easy.snd).compose Easy.snd).compose Easy.fst)
theorem depth : Realizes regime World.depth :=
  literals.ez (((Easy.snd.compose Easy.snd).compose Easy.snd).compose Easy.snd)
theorem level : Realizes regime (fun t => t.shape.level) := wire.ez (Easy.fst.compose Easy.fst)
theorem active : Realizes regime (fun t => grow (t.a+1) t.shape.level) :=
  wire.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
theorem width : Realizes regime (fun t => t.shape.w+1) :=
  wire.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
theorem pref : Figure regime (fun t => t.shape.pref) :=
  ⟨_,wire.ez (Easy.snd.compose Easy.fst),fun t => Header.binary_value t.shape.pref⟩
theorem suff : Figure regime (fun t => t.shape.suff) :=
  ⟨_,wire.ez (Easy.snd.compose Easy.snd),fun t => Header.binary_value t.shape.suff⟩
theorem group : Figure regime (fun t => groups t.W t.shape) :=
  (Figure.natural 1).maximum (pref.quotients (Figure.of_spoken batch))

theorem slot : Realizes regime (fun t => ElementarySchedule.slotWidth (t.a+1) t.shape) := by
  have formula := (Figure.natural 2).multiplied ((Figure.of_spoken arity).repeated (level.minused (Realizes.fix 1)))
  have d : Dom regime.scale (fun t => size (tally (grow (t.a+1) t.shape.level))) := Regime.Small.extent active
  apply formula.pay (d.mono ?_)
  intro t
  have hb := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (n := t.a+1) (by omega) (Nat.sub_le t.shape.level 1))
  simp only [size_tally,tally_length, grow]; omega

theorem scale : Realizes regime (fun t => Header.scale (t.a+1) t.shape) := by
  have p := (pref.added (Figure.natural 1)).short_log
  have b := (suff.added (Figure.natural 1)).short_log
  convert ((Realizes.fix 2).times ((((level.plus active).plus width).plus p).plus b)).plus (.fix 9) using 1
  all_goals try with_reducible_and_instances rfl
  funext t; exact Header.scale_exact _ _

theorem reserve : Realizes regime (fun t => SlotSwap.reserve t.depth (t.a+1) t.shape) := by
  have wanted := depth.times (Figure.of_spoken (scale.plus (Realizes.fix 1))).short_log
  convert slot.minused (slot.minused wanted) using 1
  all_goals try with_reducible_and_instances rfl
  funext t; dsimp only [SlotSwap.reserve,Controlled.payloadBits]; omega

theorem minRealizes {u v : World → ℕ} (hu : Realizes regime u) (hv : Realizes regime v) :
    Realizes regime (fun t => min (u t) (v t)) := by
  convert hu.minused (hu.minused hv) using 1
  all_goals try with_reducible_and_instances rfl
  funext t; omega

theorem maxRealizes {u v : World → ℕ} (hu : Realizes regime u) (hv : Realizes regime v) :
    Realizes regime (fun t => max (u t) (v t)) := by
  convert (hu.minused hv).plus hv using 1
  all_goals try with_reducible_and_instances rfl
  funext t; omega

end PhysicalWalshCompileSwapRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal specialization of a joint Walsh ruler program

The source prelude_ writes five tally constants and preserves the input node
descriptor. A single body reads this pair, so its register cutoff and the
degree of its compact setup time are independent of all five constants.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapRulers

open IntegerMultiplication Code Strip PhysicalWalsh PhysicalWalshNode CommonRegisters GeneratorSyntax
open KernelEffectiveFamily Filter

variable {Z : Type} [Codec Z]

private theorem supply {R : ℕ} (hr : 3 ≤ R) :
    Family R (fun k : Control => fun w : Header.Wire =>
      (params k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2,w)) :=
  Family.pair hr (Family.pair hr (Family.tally (by omega) _ Computable.fst)
    (Family.pair hr (Family.tally (by omega) _ (Computable.fst.comp Computable.snd))
      (Family.pair hr (Family.tally (by omega) _ (Computable.fst.comp (Computable.snd.comp Computable.snd)))
        (Family.pair hr (Family.tally (by omega) _ (Computable.fst.comp
          (Computable.snd.comp (Computable.snd.comp Computable.snd))))
          (Family.tally (by omega) _ (Computable.snd.comp
            (Computable.snd.comp (Computable.snd.comp Computable.snd)))))))) Family.identity

private theorem specialize {f : World → Z} (t extra : World → ℕ) (small : Dom regime.scale t)
    (body : Task (fun u => t u+extra u) regime.header (send ∘ f)) :
    ∃ (R d : ℕ) (c : Control → Cmd), 1 ≤ d ∧ Effective ltr c ∧ (∀ k, Within R (c k)) ∧
      Configured f extra d c := by
  obtain ⟨clock,C,small⟩ := small
  obtain ⟨cmd,K,ok⟩ := body
  obtain ⟨R,hr,hreg⟩ := ((eventually_ge_atTop 3).and (RegisterSelect.within_eventually cmd)).exists
  obtain ⟨pre,eff,correct⟩ := supply hr
  refine ⟨R,clock+1,fun k => (pre k).join cmd,by omega,eff.join (effective_const ltr cmd),
    fun k => ⟨(correct k).1,hreg⟩,?_⟩
  intro a W i j D
  let k : Control := (a+1,W,i.val,j.val,D)
  let P := size (params (a+1) W i.val j.val D)+2
  let coeff := C*P^clock
  obtain ⟨B,hB⟩ := (correct k).2
  refine ⟨B+K*(coeff+1)+K+2,fun s env r => ?_⟩
  let u : World := ⟨a,W,i,j,D,s⟩
  let H := Header.scale (a+1) s+1
  let M := H^(clock+1)
  have hm : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hH : H ≤ M := by simpa only [pow_one] using
    Nat.pow_le_pow_right (n:=H) (by dsimp [H]; omega) (by omega : 1 ≤ clock+1)
  have inputSize : regime.scale u+1 ≤ P*H := by
    change size (params (a+1) W i.val j.val D)+Header.scale (a+1) s+1+1 ≤
      (size (params (a+1) W i.val j.val D)+2)*(Header.scale (a+1) s+1)
    rw [Nat.mul_succ,Nat.add_mul]; omega
  have baseCost : t u ≤ coeff*M := by
    have hb := (small u).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left inputSize clock))
    rw [mul_pow,← Nat.mul_assoc] at hb
    exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
  have bodyCost : K*(t u+extra u+1) ≤ K*(coeff+1)*M+K*extra u := by
    rw [Nat.mul_assoc K, Nat.add_mul coeff, Nat.one_mul, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    omega
  have prefixCost := Nat.mul_le_mul_left B hH
  apply ((hB (Header.wire (a+1) s) env r).join (ok u env r)).mono
  change B*H + K*(t u+extra u+1)+2 ≤ (B+K*(coeff+1)+K+2)*(M+extra u)
  calc
    _ ≤ B*M + (K*(coeff+1)*M+K*extra u)+2 := by omega
    _ ≤ _ := by
      generalize K*(coeff+1) = J
      simp only [Nat.add_mul,Nat.mul_add]
      omega

/-- Compact outputs carry no separate output-length charge. -/
theorem configured {f : World → Z} (h : regime.Has f) :
    ∃ (R d : ℕ) (c : Control → Cmd), 1 ≤ d ∧ Effective ltr c ∧ (∀ k, Within R (c k)) ∧
      Configured f (fun _ => 0) d c := by
  obtain ⟨t,small,body⟩ := h
  exact specialize t (fun _ => 0) small (by simpa using body)

/-- The degree for lengths of compact emitted descriptors also works for every
choice of the five template constants. -/
theorem compact_size {f : World → Z} (h : regime.Has f) : ∃ d : ℕ,
    ∀ (a W : ℕ) (i j : Fin (a+1)) (D : ℕ), ∃ C : ℕ, ∀ (s : Shape),
      let u : World := ⟨a,W,i,j,D,s⟩
      size (f u) ≤ C*(Header.scale (a+1) s+1)^d := by
  obtain ⟨d,K,hK⟩ := Regime.Small.extent h
  refine ⟨d,fun a W i j D => ?_⟩
  let P := size (params (a+1) W i.val j.val D)+2
  refine ⟨K*P^d,fun s => ?_⟩
  let u : World := ⟨a,W,i,j,D,s⟩
  have budget : regime.scale u+1 ≤ P*(Header.scale (a+1) s+1) := by
    change size (params (a+1) W i.val j.val D)+Header.scale (a+1) s+1+1 ≤
      (size (params (a+1) W i.val j.val D)+2)*(Header.scale (a+1) s+1)
    rw [Nat.mul_succ,Nat.add_mul]; omega
  change ((send ∘ f) u).count ≤ K*P^d*(Header.scale (a+1) s+1)^d
  simpa only [mul_pow,Nat.mul_assoc] using
    (hK u).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left budget d))

end PhysicalWalshCompileSwapRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryAgenda
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the actual elementary Walsh agenda from runtime parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryAgenda
open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers GeneratorSyntax CommonRegisters

private theorem liftFig (n : World → ℕ) (q : Realizes regime n) {f : World → ℕ} (h : Figure regime f) :
    Figure (signal n q) (fun z : Across n => f z.1) := by
  obtain ⟨v,hv,ok⟩ := h
  exact ⟨_,sendRoof n q _ hv,fun z => ok z.1⟩

/-- One fixed program handles all arities, batch sizes, cutoffs and source
and destination slots. The cutoff is selected independently of the data. -/
theorem generated (n : World → ℕ) (q : Realizes regime n) : regime.Has (agenda n) := by
  apply harvest n q
  let a := arity.minused (Realizes.fix 1)
  let lo := minRealizes (a.minused src) (a.minused dst)
  let hi := maxRealizes (a.minused src) (a.minused dst)
  let r := signal n q
  let b := landing n q _ slot
  let step := floor_ n q
  let l := ((landing n q _ lo).times b).plus step
  let h := ((landing n q _ hi).times b).plus step
  let rem := ((landing n q _ arity).times b).minused (h.plus (Realizes.fix 1))
  let gap := h.minused (l.plus (Realizes.fix 1))
  let pow (v : Across n → ℕ) (pr : Realizes r v) := (Figure.natural 2).repeated pr
  let p := (liftFig n q group).multiplied (pow _ rem)
  let g := pow _ gap
  let tail := (pow _ l).multiplied (liftFig n q suff)
  exact (Header.toBinary p).pair ((Header.toBinary g).pair (Header.toBinary tail))

theorem steps_realizes (trim : Bool) : Realizes regime (steps trim) := by
  cases trim
  · exact slot
  · exact reserve

theorem steps_le (trim : Bool) (u : World) : steps trim u ≤ ElementarySchedule.slotWidth (u.a+1) u.shape := by
  cases trim
  · exact le_rfl
  · exact min_le_left ..

end PhysicalWalshCompileElementaryAgenda

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSound
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the exact command emitted by the prefix compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh KernelPass KernelPass.ComputableSyntax

variable {X U H R : Type}
  {m : _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Meter U}
  [Codec H]
  [Codec R]
  {l : Layout U H R}
  {u : X → U}

private theorem Scans.atInput {S T : Type} [Codec S] [Codec T] {c : Cmd} {f : S → T}
    (h : Scans c f) (a : X → S) (D : ℕ) (hd : ∀ x, size (a x) ≤ D*(m.arena (u x)+1)) :
    Runs c m 0 u (fun x => send (a x)) (fun x => send (f (a x))) := by
  obtain ⟨C,h⟩ := h
  refine ⟨C*(D+1),fun x env t s _ p b hp => ?_⟩
  have hr : size (a x)+1 ≤ (D+1)*(m.arena (u x)+1) := by rw [Nat.succ_mul]; have := hd x; omega
  have hw := Nat.mul_le_mul_left C hr
  rw [← Nat.mul_assoc] at hw
  have ht := hw.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (m.arena_le _)))
  exact (h (a x) env p b hp).mono (by simpa using ht) (by omega) (by omega)

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshChildKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed selected addresses of a recursive Walsh child

A child transforms the two bits of its chosen lane in each column. All
other lanes are spectator coordinates shared by the input and output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshKernel

open Finset Matrix KernelPass KernelScaleLayout

/-- The bit order inside an MSF lane is reversed in the packed ordinal's
ordinary low-to-high bit numbering. -/
theorem slots_val (a h : ℕ) (j : Fin (a+1)) (t : Fin h) (b : Fin 2) :
    (slots a h (j,t,b)).val = (a+1)*(2*h)-1-(j.val*(2*h)+(2*t.val+b.val)) := by
  simp [slots, Fin.rev, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]
  omega

end FlatWalshKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeXorBits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address bits of an aligned column XOR

The active axis slots occupy consecutive equal-width windows in MSF order.
Their low-to-high offsets are independent of the two spectator ranges. A
column XOR consequently copies an entire masked integer window into another
by bitwise XOR and preserves all other positions, including prefix bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
namespace XorBits
open IntegerMultiplication KernelPass KernelScaleLayout FlatWalshKernel

theorem slots_offset {a h : ℕ} (j : Fin (a+1)) (t : Fin h) (b : Fin 2) :
    (slots a h (j,t,b)).val = offset (2*h) j + (little t b).val := by
  rw [slots_val, Nat.succ_mul]
  have hs : (a-j.val)*(2*h)+j.val*(2*h) = a*(2*h) := by
    rw [← Nat.add_mul, show a-j.val+j.val = a by omega]
  have lt : 2*t.val+b.val < 2*h := by omega
  dsimp only [little,offset]; omega

private theorem zadd (x y : ZMod 2) : decide (x+y=1) = Bool.xor (decide (x=1)) (decide (y=1)) := by
  fin_cases x <;> fin_cases y <;> decide

/-- Retrieve each bit from its physical source without unpacking the kernel
matrix or enumerating masks. -/
theorem rank_window {a h : ℕ} (g : Fin (a+1) × Fin (a+1)) (ne : g.1 ≠ g.2) (x : Addr (a+1) h) :
    (rank (xorColumn g ∘ x)).val = window (offset (2*h) g.2) (offset (2*h) g.1) (2*h) (rank x).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [window_bit]
  by_cases inside : i < (a+1)*(2*h)
  · obtain ⟨⟨j,t,b⟩,eq⟩ := (slots a h).surjective ⟨i,inside⟩
    have he : i = (slots a h (j,t,b)).val := (congrArg Fin.val eq).symm
    rw [he,testBit_rank,testBit_rank]
    have off := slots_offset j t b
    have small := (little t b).isLt
    by_cases target : j = g.1
    · subst j
      have trueSlot : offset (2*h) g.1 ≤ (slots a h (g.1,t,b)).val ∧
          (slots a h (g.1,t,b)).val < offset (2*h) g.1 + 2*h := by omega
      have select : (slots a h (g.1,t,b)).val - offset (2*h) g.1 + offset (2*h) g.2 = (slots a h (g.2,t,b)).val := by
        rw [off,slots_offset]; omega
      simp only [trueSlot,ite_true, if_true,select,testBit_rank,Function.comp_apply,xorColumn,ne,ne_eq,not_false_eq_true,true_and,ite_true,zadd]
    · have gaps := offset_apart target (2*h)
      have falseSlot : ¬(offset (2*h) g.1 ≤ (slots a h (j,t,b)).val ∧
          (slots a h (j,t,b)).val < offset (2*h) g.1 + 2*h) := by omega
      simp [falseSlot,Function.comp_apply,xorColumn,target]
  · have limit : offset (2*h) g.1+2*h ≤ (a+1)*(2*h) := by
      unfold offset; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have no : ¬(offset (2*h) g.1 ≤ i ∧ i < offset (2*h) g.1 + 2*h) := by omega
    rw [ite_eq_right no]
    have power := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt inside)
    rw [Nat.testBit_eq_false_of_lt ((rank _).isLt.trans_le power), Nat.testBit_eq_false_of_lt ((rank _).isLt.trans_le power)]

/-- Spectator bits above the active span are preserved even for a prefix range
whose size is not a power of two. -/
theorem window_mod {src dst L K : ℕ} (hsrc : src+L ≤ K) (hdst : dst+L ≤ K) (n : ℕ) :
    n/2^K*2^K + window src dst L (n%2^K) = window src dst L n := by
  have mask (v : ℕ) : (v/2^src)%2^L*2^dst < 2^K := by
    have h := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (v/2^src) (Nat.two_pow_pos L)) (Nat.two_pow_pos dst)
    rw [← pow_add] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have field : window src dst L (n%2^K) < 2^K :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (mask _)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.mul_comm (n/2^K), Nat.testBit_two_pow_mul_add _ field, window_bit]
  by_cases hi : i<K
  · rw [ite_eq_left hi,window_bit]
    by_cases active : dst ≤ i ∧ i < dst+L
    · have low : i-dst+src < K := by omega
      simp [active,Nat.testBit_mod_two_pow,hi,low]
    · simp [active,hi]
  · have inactive : ¬(dst ≤ i ∧ i < dst+L) := by omega
    simp [hi,inactive,window_bit,Nat.testBit_div_two_pow,Nat.sub_add_cancel (Nat.le_of_not_gt hi)]

/-- Full physical source ordinal. The leading range is retained inside the
quotient, and the possibly nonbinary suffix is restored by multiplication
and remainder after the packed bit operation. -/
theorem xorIndex_eq {a : ℕ} (g : Fin (a+1) × Fin (a+1)) (ne : g.1 ≠ g.2) (s : Shape) (n : ℕ) :
    let L := grow (a+1) (s.level-1)
    xorIndex a g s n = window (offset L g.2) (offset L g.1) L (n/s.suff)*s.suff+n%s.suff := by
  intro L
  let h := (a+1)^(s.level-1)
  let K := (a+1)*(2*h)
  let u := n/s.suff
  let r : Fin (2^K) := ⟨u%2^K,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have within (i : Fin (a+1)) : offset (2*h) i+2*h ≤ K := by
    unfold offset K;rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ (by omega)
  change (u/2^K*2^K+(rank (xorColumn g ∘ address a h r)).val)*s.suff+n%s.suff =
    window (offset (2*h) g.2) (offset (2*h) g.1) (2*h) u*s.suff+n%s.suff
  rw [rank_window g ne,rank_address]
  rw [show r.val=u%2^K from rfl, window_mod (within g.2) (within g.1)]

end XorBits
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeConjugate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing an arbitrary axis XOR through a fixed three-slot gate

Two whole-slot interchanges place the source and target at the prescribed
positions. Reversing the pair after the gate restores all spectator slots.
Each interchange acts on an entire equal-width window at once.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Route
open IntegerMultiplication Code Space PhysicalWalsh KernelPass KernelScaleLayout

/-- Split off the exact leading row and the suffix on both sides of a stage. -/
theorem key_comp {a : ℕ} (s : Shape) (f g : Active a s → Active a s) (n : ℕ) :
    key s f (key s g n) = key s (f ∘ g) n := by
  let h := (a+1)^(s.level-1)
  let M := 2^((a+1)*(2*h))
  let row := n/s.suff/M
  let u := g (coord a h s.suff n)
  have mn : 0<M := Nat.two_pow_pos _
  have low : (rank u).val<M := (rank u).isLt
  let p := (row*M+(rank u).val)*s.suff+n%s.suff
  have pv : p/s.suff = row*M+(rank u).val := by
    rw [show p=s.suff*(row*M+(rank u).val)+n%s.suff from by dsimp [p];ring, Nat.mul_add_div s.suff_pos,
      Nat.div_eq_of_lt (Nat.mod_lt n s.suff_pos),Nat.add_zero]
  have ps : p%s.suff = n%s.suff := by
    rw [show p=s.suff*(row*M+(rank u).val)+n%s.suff from by dsimp [p];ring,Nat.mul_add_mod,Nat.mod_mod]
  have hp : p/s.suff/M = row := by rw [pv,Nat.mul_comm row M,Nat.mul_add_div mn,Nat.div_eq_of_lt low,Nat.add_zero]
  have slot : coord a h s.suff p = u := by
    unfold coord
    change address a h (p/s.suff%M) = u
    rw [pv,Nat.mul_comm row M,Nat.mul_add_mod,Nat.mod_eq_of_lt low,address_rank]
  change (p/s.suff/M*M+(rank (f (coord a h s.suff p))).val)*s.suff+p%s.suff = (row*M+(rank (f u)).val)*s.suff+n%s.suff
  rw [hp,slot,ps]

private theorem conjugate {A h : ℕ} (π : Equiv.Perm (Fin (A+1))) (dst src : Fin (A+1))
    (u : Addr (A+1) h) :
    axes π (xorColumn (π dst,π src) ∘ axes π.symm u) = xorColumn (dst,src) ∘ u := by
  funext j k b
  simp only [axes,Function.comp_apply,xorColumn,π.injective.ne_iff,π.injective.eq_iff,
    Equiv.symm_apply_apply]

/-- Apply source swap, target swap, the fixed-position XOR, and the same
swaps in reverse order. This equality holds at every physical ordinal. -/
theorem swap_route {a : ℕ} (dst src target source : Fin (a+1)) (hds : dst ≠ src) (hts : target ≠ source)
    (s : Shape) (x : Data s) :
    let first := Equiv.swap src source
    let j := first dst
    axisSwap src source s (axisSwap j target s
      (xor a (target,source) s (axisSwap j target s (axisSwap src source s x)))) = xor a (dst,src) s x := by
  intro first j
  let second := Equiv.swap j target
  let π := first.trans second
  have hf : first src = source := Equiv.swap_apply_left ..
  have hn : j ≠ source := fun h => hds (first.injective (h.trans hf.symm))
  have hs : π src = source := by
    change second (first src) = source; rw [hf,Equiv.swap_apply_of_ne_of_ne hn.symm hts.symm]
  have hd : π dst = target := Equiv.swap_apply_left ..
  funext n
  change x (key s (axes first) (key s (axes second) (key s (fun z => xorColumn (target,source) ∘ z)
    (key s (axes second) (key s (axes first) n))))) = x (key s (fun z => xorColumn (dst,src) ∘ z) n)
  simp only [key_comp]
  apply congrArg x
  apply congrArg (fun f => key s f n)
  funext z
  change axes π (xorColumn (target,source) ∘ axes π.symm z) = _
  rw [← hd,← hs,conjugate π dst src]

end PhysicalWalshNode.Route

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named commands for composable flat Walsh routing passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode PhysicalWalshCompile
open CommonRegisters GeneratorSyntax Filter

theorem exists_kit : ∃ (K : Kit) (R : ℕ), Legal K R := by
  obtain ⟨c,hc⟩ := exists_scanner (show Easy retain from Easy.identity.pair Easy.fst)
  obtain ⟨d,hd⟩ := exists_scanner (Easy.exchange (X := List Dusk.Pair) (Y := Header.Wire))
  obtain ⟨e,he⟩ := exists_scanner (Easy.snd (X := Header.Wire) (Y := List Dusk.Pair))
  obtain ⟨R,hR,rc,rd,re⟩ := ((eventually_gt_atTop 0).and ((RegisterSelect.within_eventually c).and
    ((RegisterSelect.within_eventually d).and (RegisterSelect.within_eventually e)))).exists
  exact ⟨⟨c,d,e⟩,R,hR,rc,rd,re,hc,hd,he⟩

theorem Kit.effective_chain (K : Kit) {J : Type} [Primcodable J] {c d : J → Cmd}
    (hc : Effective ltr c) (hd : Effective ltr d) : Effective ltr (fun j => K.chain (c j) (d j)) :=
  (((effective_const ltr K.save).join (KernelEffectiveFamily.effective_left hc)).join (effective_const ltr K.swap)).join hd

variable {K : Kit} {R M : ℕ}

theorem Legal.within_erase (hk : Legal K R) (le : R ≤ M) : Within M K.erase :=
  RegisterSelect.within_mono le _ hk.eraseReg

theorem Legal.within_chain (hk : Legal K R) (le : R ≤ M) {c d : Cmd}
    (hc : Within M c) (hd : Within M d) : Within M (K.chain c d) :=
  ⟨⟨⟨RegisterSelect.within_mono le _ hk.saveReg,KernelEffectiveFamily.within_left (hk.positive.trans_le le) hc⟩,
    RegisterSelect.within_mono le _ hk.swapReg⟩,hd⟩

variable {a W : ℕ} {scan arena : Shape → ℕ}

private theorem finish {I : Type} {u : I → Shape} {q r : I → Tree} {c : Cmd} {cost : ∀ s, arena s ≤ scan s}
    (h : Runs c (meter cost) 0 u q r) : ClosedRuns c (scan ∘ u) (arena ∘ u) q r := by
  obtain ⟨C,hr⟩ := h
  exact ⟨C,fun i env park b hb => by simpa [meter] using hr i env 0 0 trivial park b hb⟩

private theorem extents (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords a W) Shape.w (Header.wire (a+1)) s ≤ arena s)
    (t : XorInput W) : size (Header.wire (a+1) t.shape) ≤ arena t.shape ∧
      ∀ v : Data t.shape, size (laneFlat (a+1) W t.shape v) ≤ arena t.shape := by
  have room := PhysicalWalshContext.fitsLayout (m := meter cost) (coords a W) Shape.w (Header.wire (a+1)) fit
  refine ⟨?_,fun v => ?_⟩
  · have h := room.header t.shape
    change size (PhysicalWalshGrid.header (coords a W) Shape.w t.shape) + size (Header.wire (a+1) t.shape)+1 ≤ arena t.shape at h
    omega
  · have h := room.row t.shape v
    change size (((coords a W).rows t.shape).map (Dusk.mark ∘ v)) ≤ arena t.shape at h
    rw [coords_range a W t.shape t.positive] at h
    exact h

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile (Scans.atInput)

/-- A zero-stage route drops the descriptor and returns the original row. -/
theorem Legal.runs_id (hk : Legal K R) (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords a W) Shape.w (Header.wire (a+1)) s ≤ arena s) :
    Flat (a:=a) (W:=W) scan arena (fun _ x => x) K.erase := by
  let u := @XorInput.shape W
  let q (t : XorInput W) := (Header.wire (a+1) t.shape, laneFlat (a+1) W t.shape t.row)
  apply finish (cost:=cost) (u:=u)
  apply Scans.atInput (m:=meter cost) (u:=u) hk.erases q 3
  intro t
  have ⟨hh,hr⟩ := extents cost fit t
  have := hr t.row
  change size (Header.wire (a+1) t.shape)+size (laneFlat (a+1) W t.shape t.row)+1 ≤ 3*(arena t.shape+1)
  omega

/-- The local clocks add. The same resident row arena serves both calls. -/
theorem Legal.runs_chain (hk : Legal K R) (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords a W) Shape.w (Header.wire (a+1)) s ≤ arena s)
    {F G : (s : Shape) → Data s → Data s} {c d : Cmd}
    (first : Flat (a:=a) (W:=W) scan arena F c) (second : Flat (a:=a) (W:=W) scan arena G d) :
    Flat (a:=a) (W:=W) scan arena (fun s x => G s (F s x)) (K.chain c d) := by
  let u := @XorInput.shape W
  let hdr (t : XorInput W) := Header.wire (a+1) t.shape
  let x (t : XorInput W) := laneFlat (a+1) W t.shape t.row
  let y (t : XorInput W) := laneFlat (a+1) W t.shape (F t.shape t.row)
  let z (t : XorInput W) := laneFlat (a+1) W t.shape (G t.shape (F t.shape t.row))
  let next (t : XorInput W) : XorInput W := {t with row := F t.shape t.row}
  let m := meter cost
  have hh (t) : size (hdr t) ≤ arena (u t) := (extents cost fit t).1
  have begin_ := Scans.atInput (m:=m) (u:=u) hk.saves (fun t => (hdr t,x t)) 3 (fun t => by
    have h := (extents cost fit t).2 t.row; have h' := hh t
    change size (x t) ≤ arena (u t) at h
    change size (hdr t)+size (x t)+1 ≤ 3*(arena (u t)+1)
    omega)
  have run1 : Runs c m 0 u (fun t => send (hdr t,x t)) (fun t => send (y t)) := Runs.closed first
  have keep := run1.left (fun t => send (hdr t)) 1 (fun t => by
    change size (hdr t) ≤ 1*(arena (u t)+1); have := hh t; omega)
  have exchange := Scans.atInput (m:=m) (u:=u) hk.swaps (fun t => (y t,hdr t)) 3 (fun t => by
    have h := (extents cost fit t).2 (F t.shape t.row); have h' := hh t
    change size (y t) ≤ arena (u t) at h
    change size (y t)+size (hdr t)+1 ≤ 3*(arena (u t)+1)
    omega)
  have run2 : Runs d m 0 u (fun t => send (hdr t,y t)) (fun t => send (z t)) := Runs.closed (second.on next)
  exact finish (((begin_.seq keep).seq exchange).seq run2)

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryGate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A four-lane gate on two physical address bits

With arbitrary prefix, gap and suffix spectators, two pairs of rectangular
cuts expose the four possible bit pairs. Each resulting list keeps the common
spectator order. A fixed finite rewiring followed by the inverse cuts performs
one gate with time and peak storage linear in the encoded rectangle.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ElementaryGate

open IntegerMultiplication Code
open ChildLanes (stream rows)

private theorem easy_side {R : Type} [Codec R] (j : Fin 2) : Easy (@side R j) :=
  (Easy.identity.pair (Easy.const (tally j.val))).compose (Iter.facile [])

private theorem expose_easy {R : Type} [Codec R] : Easy (@expose R) := by
  apply Toom.easy_ofFn
  intro h
  exact ((Easy.fst.compose Easy.snd).pair ((((Easy.fst.compose Easy.fst).pair Easy.snd).compose
    (ChildLanes.split_easy 2)).compose (easy_side h))).compose (ChildLanes.split_easy 2)

private theorem gather_easy {R : Type} [Codec R] : Easy (@gather R) := by
  apply Easy.compose _ (ChildLanes.merge_easy 2)
  apply (Easy.fst.compose Easy.fst).pair
  apply Toom.easy_ofFn
  intro h
  exact ((Easy.fst.compose Easy.snd).pair (Easy.snd.compose (easy_side h))).compose (ChildLanes.merge_easy 2)

private theorem rewire_easy {R : Type} [Codec R] (σ : Bits2 → Bits2) : Easy (@rewire R σ) := by
  apply Toom.easy_ofFn
  intro h
  apply Toom.easy_ofFn
  intro l
  exact (easy_side _).compose (easy_side _)

private theorem middle_easy {R : Type} [Codec R] (σ : Bits2 → Bits2) : Easy (@middle R σ) :=
  (Easy.fst.pair (expose_easy.compose (rewire_easy σ))).compose gather_easy

private theorem length_pg (P G : ℕ) : (pg P G).length = P*G := by
  simp [pg,List.length_flatMap,List.map_const']

private theorem stream_append {R S : Type} (u v : List S) (x : S → Fin 2 → List R) :
    stream (u++v) x = stream u x ++ stream v x := by simp [stream]

private theorem highRow {P G : ℕ} {R : Type} (x : Cell P G R) (h : Fin 2) :
    stream (pg P G) (fun z => x z.1 h z.2) =
      ((List.finRange P).map (fun p => stream (List.finRange G) (x p h))).flatten := by
  let u := List.finRange P
  change stream (u.flatMap _) _ = (u.map _).flatten
  induction u with
  | nil => rfl
  | cons p u ih => simp only [List.flatMap_cons,stream_append,List.map_cons,List.flatten_cons,ih]; simp [stream,List.map_map,Function.comp_def]

private theorem highLength {P G B : ℕ} {R : Type} (x : Cell P G R)
    (len : ∀ p h g l, (x p h g l).length = B) (p : Fin P) (h : Fin 2) :
    (stream (List.finRange G) (x p h)).length = G*2*B := by
  simp [stream,List.length_flatten,List.map_flatten,List.map_map,Function.comp_def,
    len,List.map_const',Nat.mul_assoc,two_mul]

private theorem expose_flat {P G B : ℕ} {R : Type} (x : Cell P G R)
    (len : ∀ p h g l, (x p h g l).length = B) :
    expose (cuts P G B,flat P G x) = quarters x := by
  have hi := ChildLanes.split_stream (List.finRange P) (fun p h => stream (List.finRange G) (x p h))
    (G*2*B) (fun p _ h => highLength x len p h)
  simp only [List.length_finRange] at hi
  unfold expose cuts flat
  simp only [hi,side,rows,MixBankLayout.bank,List.map_ofFn,Iter.entry]
  apply congrArg List.ofFn
  funext h
  dsimp only [Function.comp_apply]
  rw [← highRow]
  simpa only [length_pg] using ChildLanes.split_stream (pg P G) (fun z => x z.1 h z.2)
    B (fun g _ l => len _ _ _ _)

private theorem gather_quarters {P G B : ℕ} {R : Type} (x : Cell P G R)
    (len : ∀ p h g l, (x p h g l).length = B) :
    gather (cuts P G B,quarters x) = flat P G x := by
  have lo (h : Fin 2) := ChildLanes.merge_rows (pg P G) (fun z => x z.1 h z.2)
    B (fun g _ l => len _ _ _ _)
  simp only [length_pg,highRow] at lo
  have hi := ChildLanes.merge_rows (List.finRange P) (fun p h => stream (List.finRange G) (x p h))
    (G*2*B) (fun p _ h => highLength x len p h)
  unfold gather
  simp only [quarters,side,Iter.entry,cuts,lo]
  simpa only [rows,MixBankLayout.bank,List.map_ofFn,List.length_finRange,Function.comp_def,flat] using hi


private theorem middle_flat {P G B : ℕ} {R : Type} (σ : Bits2 → Bits2) (x : Cell P G R)
    (len : ∀ p h g l, (x p h g l).length = B) :
    middle σ (cuts P G B,flat P G x) = flat P G (move σ x) := by
  have perm : rewire σ (quarters x) = quarters (move σ x) := by
    simp only [rewire,quarters,side,rows,MixBankLayout.bank,move,List.map_ofFn,Iter.entry,Function.comp_def]
  simpa only [middle,expose_flat x len,perm] using gather_quarters (move σ x) (fun _ _ _ _ => len _ _ _ _)

private theorem copies_size {R : Type} [Codec R] (n : ℕ) (x : R) :
    size (List.replicate n x) = n*(size x+1)+1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,size_cons,ih,Nat.succ_mul]; omega

/-- The physical gate reads its two cut pairs and the input records. The
two cut pairs and transformed records are returned in the same format. -/
theorem bounded {I R : Type} [Codec R] (σ : Bits2 → Bits2) (P G B : I → ℕ)
    (x : (i : I) → Cell (P i) (G i) R) (lens : ∀ i p h g l, (x i p h g l).length = B i) :
    let src i := flat (P i) (G i) (x i)
    let dst i := flat (P i) (G i) (move σ (x i))
    let h i := header (P i) (G i) (B i)
    let v i := budget (P i) (G i) (B i) (size (src i))
    Space.BoundedTask v v (fun i => send (h i,src i)) (fun i => send (h i,dst i)) := by
  intro src dst h v
  let hi i := List.replicate (P i) (tally (G i*2*B i))
  let lo i := List.replicate (P i * G i) (tally (B i))
  have first := (generate (X := Tally)).on (fun i : I => (h i).1)
  have second := (generate (X := Tally)).on (fun i : I => (h i).2)
  simp only [h,header,tally_length] at first second
  have make := (first.left (fun i => send (h i).2)).compose (second.right (fun i => send (hi i)))
  have through := (make.left (fun i => send (src i))).compose
    ((middle_easy σ).on (fun i => (cuts (P i) (G i) (B i),src i)))
  have core : Task v (fun i => .fork (send (h i)) (send (src i))) (fun i => send (dst i)) := by
    simp only [src,middle_flat σ _ (lens _)] at through
    apply through.bound 30
    intro i
    change (P i+1)*size (tally (G i*2*B i)) + (size (hi i)+(P i*G i+1)*size (tally (B i))) +
      size (cuts (P i) (G i) (B i),src i) + 1 ≤ 30*(v i+1)
    simp only [cuts,hi,size_prod,copies_size,size_tally,tally_length,v,budget]
    ring_nf; omega
  have both := KernelPassMixBanks.preserveHeader (send ∘ h) _ _ _ core
  apply (Space.BoundedTask.of_time both).bound 20 41 <;> intro i
  · change size (h i)+v i+1 ≤ 20*(v i+1)
    simp only [h,header,size_prod,size_tally,tally_length,v,budget]
    ring_nf; omega
  · change size (h i,src i)+(size (h i)+v i)+1 ≤ 41*(v i+1)
    simp only [h,header,size_prod,size_tally,tally_length,v,budget]
    ring_nf; omega

end PhysicalWalsh.ElementaryGate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryOrdinal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical ordinal of a four-lane address-bit gate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ElementaryGate

open IntegerMultiplication Code Space

private theorem div_digit (n k j : ℕ) (hj : j < k) : (n*k+j)/k = n := by
  rw [Nat.mul_comm n k,Nat.mul_add_div (Nat.zero_lt_of_lt hj),Nat.div_eq_of_lt hj,Nat.add_zero]

private theorem mod_digit (n k j : ℕ) (hj : j < k) : (n*k+j)%k = j := by
  rw [Nat.mul_comm n k,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem natAction_rank {P G B : ℕ} (σ : Bits2 → Bits2) (p : Fin P) (h : Fin 2) (g : Fin G) (l : Fin 2) (b : Fin B) :
    natAction G B σ (rank G B p h g l b) = rank G B p (σ (h,l)).1 g (σ (h,l)).2 b := by
  simp only [natAction,rank,div_digit _ _ _ b.isLt,mod_digit _ _ _ b.isLt,div_digit _ _ _ l.isLt,
    mod_digit _ _ _ l.isLt,div_digit _ _ _ g.isLt,mod_digit _ _ _ g.isLt,
    div_digit _ _ _ h.isLt,mod_digit _ _ _ h.isLt]

theorem flat_cells {R : Type} (P G B : ℕ) (x : ℕ → R) :
    flat P G (cells P G B x) = (List.range (P*2*G*2*B)).map x := by
  change ChildLanes.stream (List.finRange P) (fun p h => ChildLanes.stream (List.finRange G)
    (fun g l => List.ofFn fun b : Fin B => x (rank G B p h g l b))) = _
  simp_rw [ChildLanes.stream_rect]
  apply List.ext_getElem
  · simp [Nat.mul_assoc]
  · intro t ht hs
    simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range]
    apply congrArg x
    let r := G*2*B
    change rank G B (t/r/2) (t/r%2) (t%r/B/2) (t%r/B%2) (t%r%B) = t
    have a := Nat.div_add_mod' (t/r) 2
    have b := Nat.div_add_mod' (t%r/B) 2
    unfold rank
    rw [a]
    calc
      _ = t/r*r + (((t%r/B/2)*2+t%r/B%2)*B+t%r%B) := by dsimp only [r] <;> ring
      _ = t := by rw [b,Nat.div_add_mod',Nat.div_add_mod']

theorem move_cells {R : Type} (P G B : ℕ) (σ : Bits2 → Bits2) (x : ℕ → R) :
    move σ (cells P G B x) = cells P G B (x ∘ natAction G B σ) := by
  funext p h g l
  apply congrArg List.ofFn
  funext b
  exact (congrArg x (natAction_rank σ p h g l b)).symm

/-- Run the two-bit rewiring on the single list used by the Walsh node. -/
theorem boundedOrdinal {I R : Type} [Codec R] (σ : Bits2 → Bits2) (P G B : I → ℕ) (x : I → ℕ → R) :
    let row i (f : ℕ → R) := (List.range (P i*2*G i*2*B i)).map f
    let h i := header (P i) (G i) (B i)
    let V i := budget (P i) (G i) (B i) (size (row i (x i)))
    BoundedTask V V (fun i => send (h i,row i (x i)))
      (fun i => send (h i,row i ((x i) ∘ natAction (G i) (B i) σ))) := by
  simpa only [move_cells,flat_cells] using
    bounded σ P G B (fun i => cells (P i) (G i) (B i) (x i)) (fun _ _ _ _ _ => List.length_ofFn)

end PhysicalWalsh.ElementaryGate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryStages
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partial aligned XOR on the physical lane during the elementary sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySweep

open PhysicalWalsh
open ElementarySchedule (slotWidth)

theorem slotWidth_le_scale (a : ℕ) (s : Shape) : slotWidth (a+1) s ≤ Header.scale (a+1) s := by
  have h := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (Nat.succ_pos a) (Nat.sub_le s.level 1))
  change slotWidth (a+1) s ≤ grow (a+1) s.level at h
  rw [Header.scale_exact]; omega

end PhysicalWalshNode.ElementarySweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSequence
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running consecutive variable-cost pieces on one ordered stream

The command tests the physical agenda for the empty-list constructor. At a
cons it calls the same header-driven piece program, retains the remaining
headers, and tail-calls its own dispatcher. The integral clock sums the
individual piece costs. One arena holds the stream and the outstanding agenda.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Sequence

open IntegerMultiplication Code Space

variable {I H D : Type} [Codec H] [Codec D]

theorem size_drop (l : List H) (j : ℕ) : size (l.drop j) ≤ size l := by
  have h := size_append_right (l.take j) (l.drop j)
  rw [List.take_append_drop] at h
  have hpos := size_pos (l.take j)
  omega

/-- Chronological transfer for a generated finite agenda. The entry state and
result at index `j` may satisfy arbitrary numeric guards at each actual call. -/
theorem walkWith {step : Cmd} (hs : I → List H) (v : I → ℕ → D) (cost : I → ℕ → ℕ) (arena : I → ℕ)
    (room : ∀ i j, j ≤ (hs i).length → size (v i j) ≤ arena i)
    (piece : EffectiveBoundedTask.Runs step (fun z : (i : I) × Fin (hs i).length => cost z.1 z.2)
      (fun z => arena z.1) (fun z => send ((hs z.1).get z.2,v z.1 z.2))
      (fun z => send ((hs z.1).get z.2,v z.1 (z.2.val+1)))) :
    let G i := size (hs i)+arena i
    EffectiveBoundedTask.Runs (walkCmd H D step) (fun i => (G i+1) + ∑ j ∈ Finset.range (hs i).length, (cost i j+G i+1)) G
      (fun i => send (hs i,v i 0)) (fun i => send (v i (hs i).length)) := by
  intro G
  let X := (i : I) × Fin (hs i).length
  let head (z : X) := (hs z.1).get z.2
  let tail (z : X) := (hs z.1).drop (z.2.val+1)
  let p (z : X) := ((head z,tail z),v z.1 z.2)
  let q (z : X) := ((head z,v z.1 (z.2.val+1)),tail z)
  have hop := AgendaOps.compose (AgendaOps.compose (AgendaOps.easy easy_prepare p)
    (AgendaOps.left piece (fun z => send (tail z)))) (AgendaOps.easy easy_finish q)
  have remainingSize (z : X) : size (head z)+size (tail z)+1 ≤ size (hs z.1) := by
    have h := size_drop (hs z.1) z.2
    rwa [List.drop_eq_getElem_cons z.2.isLt,size_cons] at h
  let c := frame H D step
  have core : EffectiveBoundedTask.Runs c (fun z : X => cost z.1 z.2+G z.1) (fun z => G z.1)
      (fun z => send (p z)) (fun z => send (tail z,v z.1 (z.2.val+1))) := by
    apply hop.bound 8 8 <;> intro z
    all_goals
      have pairSize := remainingSize z
      have v0 := room z.1 z.2 z.2.isLt.le
      have v1 := room z.1 (z.2.val+1) z.2.isLt
      have h0 : size (p z) ≤ G z.1 + 2 := by
        simp only [p,size_prod,G]; omega
      have h1 : size (q z) ≤ G z.1 + 2 := by
        simp only [q,size_prod,G]; omega
    · change size (p z)+cost z.1 z.2+size (q z)+1 ≤ _
      omega
    · change max (max (size (p z)+size (p z)) (arena z.1+size (tail z)))
          (size (q z)+size (q z))+1 ≤ _
      dsimp only [G] at h0 h1 ⊢
      omega
  obtain ⟨C,hc⟩ := core
  let B := C+32
  let dep i := B*(G i+1)
  let weight i j := cost i j+G i+1
  let clock i j := G i+1+∑ n ∈ Finset.Ico j (hs i).length, weight i n
  have aux (i : I) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
      ∀ j, j ≤ (hs i).length → BoundedFits (body c :: env) (body c)
        (pile 0 (send ((hs i).drop j,v i j)) r) (pile 0 (send (v i (hs i).length)) r)
        (B*clock i j) (base+dep i) (dep i) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      let n := (hs i).length
      have hG : size (v i n) ≤ G i := (room i n le_rfl).trans (Nat.le_add_left ..)
      have spare : G i+3 ≤ dep i := by dsimp only [dep,B]; rw [Nat.add_mul]; omega
      have hc0 : DeckCap (base+dep i) (pile 0 (send (([] : List H),v i n)) r) :=
        (hr.pile 0 _).mono (by change base+size (([] : List H), v i n) ≤ _; simp only [size_prod,size_nil]; omega)
      have hbit := BoundedFits.bit (env:=body c :: env) (c:=fun _ => .pass) (d:=(pack 0).join ((pack 0).join (c.join (.again 0))))
          (b:=false) (BoundedFits.pass (hr.pile 0 _ |>.mono (show base+size (v i n) ≤ base+dep i by omega)))
          hc0.exposeFork (by omega : 1 ≤ dep i)
      have hbase := BoundedFits.pair (c:=fun _ => .pass) hbit hc0 (by omega)
      simp only [List.drop_length,clock,Finset.Ico_self,Finset.sum_empty,Nat.add_zero]
      exact hbase.mono (by dsimp only [B]; rw [Nat.add_mul]; omega) le_rfl le_rfl
    | of_succ j hj ih =>
      let z : X := ⟨i,⟨j,hj⟩⟩
      have hcore := hc z (body c :: env) r base hr
      have reserve : C*(G i+1)+1 ≤ dep i := by dsimp only [dep,B]; rw [Nat.add_mul]; omega
      have hcore' := hcore.mono le_rfl (Nat.add_le_add_left (Nat.le_of_lt reserve) base) le_rfl
      have hjoin := hcore'.join ih.again0 reserve
      obtain ⟨_,_,run⟩ := hcore
      have H : DeckCap (base+dep i) (pile 0 (send (p z)) r) :=
        (show DeckCap _ _ from run.start).mono (Nat.add_le_add_left (Nat.le_of_lt reserve) base)
      have ret₁ := (BoundedFits.pack _ _ r 0 _ (depth:=0) H).join hjoin (by omega)
      have ret₂ := (BoundedFits.pack _ _ _ 0 _ (depth:=0) H.exposeFork).join ret₁ (by omega)
      have nested := BoundedFits.pair (c:=fun _ => .pass) ret₂ H.exposeFork (by omega)
      have res := BoundedFits.pair (c:=fun _ => .pass) nested H (by omega)
      have clockStep : clock i j = clock i (j+1)+weight i j := by
        simp only [clock,Finset.sum_eq_sum_Ico_succ_bot hj (weight i)]; omega
      rw [List.drop_eq_getElem_cons hj]
      apply res.mono _ le_rfl le_rfl
      change 1+(1+(C*(cost i j+G i+1)+(B*clock i (j+1)+1)+2)+2)+2+4+4 ≤ _
      rw [clockStep]
      conv_rhs => rw [Nat.mul_add]
      dsimp only [weight,B]
      rw [Nat.add_mul C 32 (cost i j+G i+1)]
      omega
  refine ⟨B,fun i env r b hb => ?_⟩
  have run := (aux i env r b hb 0 (Nat.zero_le _)).tie
  simp only [List.drop_zero,clock,Nat.Ico_zero_eq_range] at run
  exact run.mono (by dsimp only [weight,B]; conv_rhs => rw [Nat.mul_add,Nat.mul_one]
                     omega) le_rfl le_rfl

theorem walk (hs : I → List H) (v : I → ℕ → D) (cost : I → ℕ → ℕ) (arena : I → ℕ)
    (room : ∀ i j, j ≤ (hs i).length → size (v i j) ≤ arena i)
    (piece : BoundedTask (fun z : (i : I) × Fin (hs i).length => cost z.1 z.2)
      (fun z => arena z.1) (fun z => send ((hs z.1).get z.2,v z.1 z.2))
      (fun z => send ((hs z.1).get z.2,v z.1 (z.2.val+1)))) :
    let G i := size (hs i)+arena i
    BoundedTask (fun i => (G i+1) + ∑ j ∈ Finset.range (hs i).length, (cost i j+G i+1)) G
      (fun i => send (hs i,v i 0)) (fun i => send (v i (hs i).length)) := by
  obtain ⟨step,h⟩ := piece
  exact (walkWith (step:=step) hs v cost arena room h).task

open CommonRegisters GeneratorSyntax

end PhysicalWalsh.Sequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementarySweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Walking the bit-pair schedule on a single physical row

Only one cut pair is expanded at a time. The compact remaining agenda and
the current record row share the same arena throughout all passes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySweep

open IntegerMultiplication Code Space PhysicalWalsh Strip Staff Carry
open ElementarySchedule (slotWidth compact pref gap suff)
open ElementaryGate (natAction Bits2)

private theorem relabel {I H K X : Type} [Codec H] [Codec K] [Codec X] (v : I → ℕ)
    (h : I → H) (k : I → K) (x y : I → X)
    (prep : BoundedTask v v (send ∘ h) (send ∘ k))
    (stage : BoundedTask v v (fun i => send (k i,x i)) (fun i => send (k i,y i))) :
    BoundedTask v v (fun i => send (h i,x i)) (fun i => send (h i,y i)) := by
  have body := framePrepare h k k x y prep prep stage
  obtain ⟨C,hC⟩ := body.endpointSize
  let endPacket (z : (K × H) × X) := (z.1.2,z.2)
  have e : Easy endPacket := (Easy.fst.compose Easy.snd).pair Easy.snd
  have close := PhysicalWalshGrid.easyWithin v e (fun i => ((k i,h i),y i)) C
    (fun i => (Nat.le_max_right ..).trans (hC i))
  exact (body.compose close).bound 2 1 (fun _ => by omega) (fun _ => by simp)

variable {a W : ℕ} (src dst : Fin (a+1))

private theorem gate_area {P G B : ℕ} (hp : 0<P) (hg : 0<G) (hb : 0<B) :
    (P+1)*(G+1)*(B+1) ≤ 2*(P*2*G*2*B) := by
  calc
    _ ≤ (2*P)*(2*G)*(2*B) := by gcongr <;> omega
    _ = _ := by ring

end PhysicalWalshNode.ElementarySweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryPrefix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computably truncated aligned XOR

Any physical descriptor program returning a cut at most the slot width can
restrict the sweep to those low positions. Its cut-dependent clock and arena
are common to all source and destination pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySweep

open IntegerMultiplication Code Space Staff PhysicalWalsh
open ElementarySchedule (slotWidth)

private theorem charge_prefix (a e C : ℕ) (cut : Shape → ℕ) (s : Shape) (small : cut s ≤ slotWidth (a+1) s) :
    let A := a+1
    let k := Header.scale A s+1
    let L := cut s+1
    let V := (count A s+1)*(s.w+1)
    L*(C*k^e+V+1)+1 ≤ (C+3)*(allowance A (e+1) s+L*V+1) := by
  intro A k L V
  have le : L ≤ k := Nat.succ_le_succ (small.trans (slotWidth_le_scale a s))
  have hk : 1 ≤ k := Nat.succ_pos _
  have top : k ≤ k^(e+1) := by simpa only [pow_one] using (Nat.pow_le_pow_right hk (show 1 ≤ e+1 by omega))
  have cap : k^(e+1) ≤ allowance A (e+1) s := Nat.le_add_left ..
  have hpow : L*(C*k^e) ≤ C*k^(e+1) := calc
    _ ≤ k*(C*k^e) := Nat.mul_le_mul_right _ le
    _ = _ := by rw [pow_succ]; ring
  have hC := Nat.mul_le_mul_left C cap
  have enough := Nat.mul_le_mul_left C (show allowance A (e+1) s ≤ allowance A (e+1) s + L*V+1 by omega)
  rw [Nat.mul_add L _ 1, Nat.mul_add L _ V, Nat.mul_one, Nat.add_mul C 3]
  omega

end PhysicalWalshNode.ElementarySweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSwapWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exchanging two complete bit fields of a binary ordinal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapWord

private theorem join_bit (w p b i : ℕ) (h : b<2^w) :
    (join w p b).testBit i = if i<w then b.testBit i else p.testBit (i-w) := by
  unfold join; rw [Nat.mul_comm,Nat.testBit_two_pow_mul_add _ h]

private theorem field_lt (p w n : ℕ) : field p w n < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem field_bit (p w n i : ℕ) (h : i < w) : (field p w n).testBit i = n.testBit (i+p) := by
  simp [field,Nat.testBit_div_two_pow,h]

/-- Little-endian source ordinal for every bit of the five-field reassembly. -/
theorem run_bit (lo hi w n : ℕ) (apart : lo+w ≤ hi) (i : ℕ) :
    (run lo hi w n).testBit i = n.testBit (pos lo hi w i) := by
  unfold run
  rw [join_bit _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  by_cases low : i<lo
  · simp [low,pos,show ¬lo ≤ i by omega,show ¬hi ≤ i by omega]
  rw [ite_eq_right low, join_bit _ _ _ _ (field_lt ..)]
  by_cases bottom : i-lo < w
  · rw [ite_eq_left bottom,field_bit _ _ _ _ bottom]
    simp [pos,show lo ≤ i ∧ i < lo+w by omega]
  rw [ite_eq_right bottom,join_bit _ _ _ _ (field_lt ..)]
  by_cases gap : i-lo-w < hi-(lo+w)
  · rw [ite_eq_left gap,field_bit _ _ _ _ gap]
    simp only [pos,show ¬(lo ≤ i ∧ i<lo+w) by omega,show ¬(hi ≤ i ∧ i<hi+w) by omega,ite_false, if_false]
    apply congrArg (Nat.testBit n); omega
  rw [ite_eq_right gap,join_bit _ _ _ _ (field_lt ..)]
  by_cases top : i-lo-w-(hi-(lo+w)) < w
  · rw [ite_eq_left top,field_bit _ _ _ _ top]
    simp only [pos,show ¬(lo ≤ i ∧ i<lo+w) by omega,show hi ≤ i ∧ i<hi+w by omega,and_self,ite_true, if_true,ite_false, if_false]
    apply congrArg (Nat.testBit n); omega
  rw [ite_eq_right top,Nat.testBit_div_two_pow]
  simp only [pos,show ¬(lo ≤ i ∧ i<lo+w) by omega,show ¬(hi ≤ i ∧ i<hi+w) by omega,ite_false, if_false]
  apply congrArg (Nat.testBit n); omega

/-- The low `g` bits can be swapped before the wide rectangular interchange.
This leaves a complete trailing payload of at least `2^g` while that
interchange handles the two remaining `w-g` bit fields. -/
theorem split (lo hi w g n : ℕ) (apart : lo+w ≤ hi) (cut : g ≤ w) :
    run lo hi g (run (lo+g) (hi+g) (w-g) n) = run lo hi w n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [run_bit _ _ _ _ (by omega),run_bit _ _ _ _ (by omega),run_bit _ _ _ _ apart]
  apply congrArg (Nat.testBit n)
  simp only [pos]
  split_ifs <;> omega

end PhysicalWalshNode.SwapWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSwapBits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Whole-slot interchanges on the physical record ordinal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
open KernelPass KernelScaleLayout

namespace SwapWord
open XorBits

/-- Three aligned CNOTs interchange the entire field, including an arbitrary
short lower slice of the full Walsh slot. -/
theorem three_xor (lo hi w n : ℕ) (apart : lo+w ≤ hi) :
    window lo hi w (window hi lo w (window lo hi w n)) = run lo hi w n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [run_bit _ _ _ _ apart]
  by_cases low : lo ≤ i ∧ i < lo+w
  · have outside : ¬(hi ≤ i ∧ i < hi+w) := by omega
    have pair : hi ≤ i-lo+hi ∧ i-lo+hi < hi+w := by omega
    simp only [window_bit,pos,ite_eq_right outside,ite_eq_left low,ite_eq_left pair,show i-lo+hi-hi+lo = i by omega]
    cases n.testBit i <;> cases n.testBit (i-lo+hi) <;> rfl
  by_cases high : hi ≤ i ∧ i < hi+w
  · have pair : lo ≤ i-hi+lo ∧ i-hi+lo < lo+w := by omega
    have outside : ¬(hi ≤ i-hi+lo ∧ i-hi+lo < hi+w) := by omega
    simp only [window_bit,pos,ite_eq_right low,ite_eq_left high,ite_eq_left pair,ite_eq_right outside,show i-hi+lo-lo+hi = i by omega]
    cases n.testBit i <;> cases n.testBit (i-hi+lo) <;> rfl
  simp only [window_bit,pos,ite_eq_right low,ite_eq_right high]

theorem stride_comp (s : Shape) (f g : ℕ → ℕ) (n : ℕ) :
    stride s f (stride s g n) = stride s (f ∘ g) n := by
  simp only [stride,Function.comp_apply,Nat.mul_comm (g _),Nat.mul_add_div s.suff_pos,
    Nat.div_eq_of_lt (Nat.mod_lt n s.suff_pos),Nat.add_zero,Nat.mul_add_mod,Nat.mod_mod]

end SwapWord

namespace Route
open XorBits SwapWord

private theorem axis_as_xors {a h : ℕ} (i j : Fin (a+1)) (ne : i ≠ j) (x : Addr (a+1) h) :
    axes (Equiv.swap i j) x = xorColumn (j,i) ∘ xorColumn (i,j) ∘ xorColumn (j,i) ∘ x := by
  funext t k b
  by_cases hi : k=i
  · subst k
    simp [axes,Function.comp_apply,xorColumn,ne,ne.symm]
    generalize x t i b = u,x t j b = v
    fin_cases u <;> fin_cases v <;> rfl
  by_cases hj : k=j
  · subst k
    simp [axes,Function.comp_apply,xorColumn,ne,ne.symm]
    generalize x t i b = u,x t j b = v
    fin_cases u <;> fin_cases v <;> rfl
  simp [axes,Equiv.swap_apply_of_ne_of_ne hi hj,Function.comp_apply,xorColumn,hi,hj]

/-- The physical descriptor leaves the prefix and low spectator fixed. For
ordered slot offsets its action is exactly the five-field floor/mod formula. -/
theorem key_swap {a : ℕ} (i j : Fin (a+1)) (ne : i ≠ j) (s : Shape) (n : ℕ)
    (apart : offset (grow (a+1) (s.level-1)) i + grow (a+1) (s.level-1) ≤ offset (grow (a+1) (s.level-1)) j) :
    let L := grow (a+1) (s.level-1)
    key s (axes (Equiv.swap i j)) n = stride s (SwapWord.run (offset L i) (offset L j) L) n := by
  intro L
  let xorKey := fun g : Fin (a+1) × Fin (a+1) => fun u : Active a s => xorColumn g ∘ u
  have split : key s (axes (Equiv.swap i j)) n = key s (xorKey (j,i))
      (key s (xorKey (i,j)) (key s (xorKey (j,i)) n)) := by
    simp only [key_comp]
    apply congrArg (fun f => key s f n)
    funext u
    exact axis_as_xors i j ne u
  rw [split]
  change xorIndex a (j,i) s (xorIndex a (i,j) s (xorIndex a (j,i) s n)) = _
  simp only [xorIndex_eq (j,i) ne.symm,xorIndex_eq (i,j) ne]
  change stride s (window (offset L i) (offset L j) L) (stride s (window (offset L j) (offset L i) L)
    (stride s (window (offset L i) (offset L j) L) n)) = _
  rw [stride_comp,stride_comp]
  exact congrArg (fun f => stride s f n) (funext fun q => three_xor _ _ _ q apart)

end Route
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSwapRouter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling physical interchanges of whole Walsh slots -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Route
open IntegerMultiplication Code Space PhysicalWalsh KernelScaleLayout XorBits SwapWord Staff

/-- Axis ordering does not depend on the recursive width of a slot. -/
theorem apart_of_gt {a : ℕ} {i j : Fin (a+1)} (h : j < i) (L : ℕ) : offset L i + L ≤ offset L j := by
  unfold offset
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by change j.val < i.val at h; omega)

/-- Combining the short lower swap and one packed upper swap exchanges the
complete slots at every physical ordinal. -/
theorem lower_upper {a : ℕ} (cut : Shape → ℕ) (cap : ∀ s,cut s ≤ grow (a+1) (s.level-1))
    (i j : Fin (a+1)) (ji : j < i) (s : Shape) (x : Data s) :
    upperSwap cut i j s (lowerSwap cut i j s x) = axisSwap i j s x := by
  funext n
  let L := grow (a+1) (s.level-1)
  let lo := offset L i
  let hi := offset L j
  change x (stride s (SwapWord.run lo hi (cut s)) (stride s (SwapWord.run (lo+cut s) (hi+cut s) (L-cut s)) n)) = x (key s (axes _) n)
  rw [stride_comp,key_swap i j (ne_of_gt ji) s n (apart_of_gt ji L)]
  apply congrArg x
  exact congrArg (fun f => stride s f n) (funext fun q => SwapWord.split lo hi L (cut s) q (apart_of_gt ji L) (cap s))

theorem axisSwap_self {a : ℕ} (i : Fin (a+1)) (s : Shape) (x : Data s) : axisSwap i i s x = x := by
  funext n
  rw [axisSwap,Equiv.swap_self]
  let h := (a+1)^(s.level-1)
  let M := 2^((a+1)*(2*h))
  let r : Fin M := ⟨n/s.suff%M,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  change x ((n/s.suff/M*M+(rank (address a h r)).val)*s.suff+n%s.suff) = x n
  rw [rank_address]
  change x ((n/s.suff/M*M+n/s.suff%M)*s.suff+n%s.suff) = x n
  rw [Nat.div_add_mod',Nat.div_add_mod']

end PhysicalWalshNode.Route

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorSwap
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a whole-slot swap from its low and high fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorSwap

open IntegerMultiplication Code PhysicalWalshNode PhysicalWalshCompileXorRoute
open KernelPass.ComputableSyntax (Raw)
open CommonRegisters GeneratorSyntax

private theorem three {a : ℕ} (cut : Shape → ℕ) (cap : ∀ s, cut s ≤ grow (a+1) (s.level-1))
    (i j : Fin (a+1)) (ji : j < i) (s : Shape) (x : Data s) :
    slice cut i j s (slice cut j i s (slice cut i j s x)) = Route.lowerSwap cut i j s x := by
  funext n
  let L := grow (a+1) (s.level-1)
  let lo := XorBits.offset L i
  let hi := XorBits.offset L j
  change x (SwapWord.stride s (XorBits.window lo hi (cut s)) (SwapWord.stride s (XorBits.window hi lo (cut s))
    (SwapWord.stride s (XorBits.window lo hi (cut s)) n))) = _
  rw [SwapWord.stride_comp,SwapWord.stride_comp]
  apply congrArg x
  exact congrArg (fun f => SwapWord.stride s f n) (funext fun q =>
    SwapWord.three_xor lo hi _ q ((Nat.add_le_add_left (cap s) lo).trans (Route.apart_of_gt ji L)))

/-- The same emitted command acts correctly on every admitted node, and all
four passes use a common resident arena. -/
theorem runs_command {K : Kit} {R a W : ℕ} (hk : Legal K R) {low high : Params → Cmd} (raw : Raw)
    (cut scan arena : Shape → ℕ) (cap : ∀ s, cut s ≤ grow (a+1) (s.level-1))
    (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords a W) Shape.w (Header.wire (a+1)) s ≤ arena s)
    (hl : ∀ i j : Fin (a+1), i ≠ j →
      Flat (a:=a) (W:=W) scan arena (slice cut i j) (low (raw,i.val,j.val)))
    (hh : ∀ i j : Fin (a+1), j < i →
      Flat (a:=a) (W:=W) scan arena (Route.upperSwap cut i j) (high (raw,i.val,j.val)))
    (i j : Fin (a+1)) :
    Flat (a:=a) (W:=W) scan arena (Route.axisSwap i j) (command K low high (raw,i.val,j.val)) := by
  have decreasing (u v : Fin (a+1)) (lt : v < u) :
      Flat (a:=a) (W:=W) scan arena (Route.axisSwap u v) (ordered K low high (raw,u.val,v.val)) := by
    have h₁ := hl u v (ne_of_gt lt)
    have h₂ := hl v u (ne_of_lt lt)
    have chain := hk.runs_chain cost fit (hk.runs_chain cost fit (hk.runs_chain cost fit h₁ h₂) h₁) (hh u v lt)
    simpa only [ordered,reverseKey,three cut cap u v lt,Route.lower_upper cut cap u v lt] using chain
  rcases lt_trichotomy j i with ji|eq|ij
  · rw [command,ite_eq_left (show j.val < i.val from ji)]
    exact decreasing i j ji
  · subst j
    simp only [command,lt_irrefl,ite_false, if_false]
    simpa only [Flat,Route.axisSwap_self] using hk.runs_id cost fit
  · rw [command,ite_eq_right (show ¬j.val < i.val from not_lt_of_gt ij),ite_eq_left (show i.val < j.val from ij)]
    have h : Route.axisSwap j i = Route.axisSwap i j := by unfold Route.axisSwap; rw [Equiv.swap_comm j i]
    rw [← h]
    exact decreasing j i ij

end PhysicalWalshCompileXorSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryCharge
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging a named compact-agenda prelude_ and its elementary bit passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode

theorem area_le (a d : ℕ) (s : Shape) : area (a+1) s ≤ allowance (a+1) d s :=
  (Nat.mul_le_mul_left _ (show s.w+1 ≤ grow (a+1) s.level+s.w+1 by omega)).trans (Nat.le_add_right ..)

theorem power_le (a d : ℕ) (s : Shape) : (Header.scale (a+1) s+1)^d ≤ allowance (a+1) d s :=
  Nat.le_add_left ..

theorem laneSize (a W : ℕ) (s : Shape) (x : Data s) : size (laneFlat (a+1) W s x) ≤ 9*area (a+1) s := by
  rw [laneFlat, ← List.map_map,Padding.marks_size,List.length_map,List.length_range]
  have h := Nat.mul_le_mul_right (PhysicalWalshNode.inner (a+1) s) (max_le s.pref_pos (Nat.div_le_self s.pref W))
  change groups W s*PhysicalWalshNode.inner (a+1) s ≤ count (a+1) s at h
  calc
    _ ≤ count (a+1) s*(4*(s.w+1)+4)+1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
    _ ≤ _ := by unfold area; ring_nf; omega

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep (charge_prefix)

/-- The polynomial ticket setup is shared across the row. Scanning the row
once for each selected bit contributes exactly the elementary prefix charge. -/
theorem walker_charge {a d e f C J N m S : ℕ} (s : Shape) (cut : Shape → ℕ)
    (hc : cut s ≤ ElementarySchedule.slotWidth (a+1) s)
    (ht : m ≤ J*(Header.scale (a+1) s+1)^f) (rows : N ≤ count (a+1) s)
    (work : S = C*(m+1)^e + (N+1)*(s.w+1)) (hd : f*e+1 ≤ d) :
    let K := C*(J+1)^e
    (cut s+1)*(S+1)+1 ≤ (K+3)*(allowance (a+1) d s+ElementarySweep.prefixExtra (a+1) cut s+1) ∧
    S+1 ≤ (K+2)*(allowance (a+1) d s+1) := by
  intro K
  let H := Header.scale (a+1) s+1
  have pos : 1 ≤ H^f := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have mBound : m+1 ≤ (J+1)*H^f := by rw [Nat.succ_mul]; change m ≤ J*H^f at ht; omega
  have poly := Nat.mul_le_mul_left C (Nat.pow_le_pow_left mBound e)
  rw [mul_pow,← pow_mul,← Nat.mul_assoc] at poly
  have vol := Nat.mul_le_mul_right (s.w+1) (Nat.succ_le_succ rows)
  have bound : S ≤ K*H^(f*e) + area (a+1) s := work.le.trans (Nat.add_le_add poly vol)
  have smaller := allowance_mono (A:=a+1) hd s
  have powfit : H^(f*e) ≤ allowance (a+1) d s :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (show f*e ≤ d by omega)).trans (power_le a d s)
  have fits := Nat.mul_le_mul_left K (powfit.trans (Nat.le_succ _))
  change K*H^(f*e) ≤ K*(allowance (a+1) d s+1) at fits
  have ar := area_le a d s
  constructor
  · calc
      _ ≤ (cut s+1)*(K*H^(f*e)+area (a+1) s+1)+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ bound)) _
      _ ≤ (K+3)*(allowance (a+1) (f*e+1) s+ElementarySweep.prefixExtra (a+1) cut s+1) :=
        charge_prefix a (f*e) K cut s hc
      _ ≤ _ := by gcongr
  · rw [Nat.add_mul]; omega

/-- Compile only the current header while the input row remains parked. -/
theorem prepare {a W d e : ℕ} (hd : 1 ≤ d) (de : d ≤ e) (cmd : Cmd)
    (tickets : Shape → List ElementarySchedule.Words)
    (compact : ∃ C : ℕ, ∀ s env p, Fits env cmd (pile 0 (send (Header.wire (a+1) s)) p)
      (pile 0 (send (tickets s)) p) (C*(Header.scale (a+1) s+1)^d)) :
    let A := fun t : XorInput W => allowance (a+1) e t.shape
    EffectiveBoundedTask.Runs (KernelEffectiveFamily.leftCmd cmd) A A
      (fun t => send (Header.wire (a+1) t.shape,laneFlat (a+1) W t.shape t.row))
      (fun t => send (tickets t.shape,laneFlat (a+1) W t.shape t.row)) := by
  intro A
  let p (t : XorInput W) := (Header.scale (a+1) t.shape+1)^d
  let query (t : XorInput W) := send (Header.wire (a+1) t.shape)
  let reply (t : XorInput W) := send (tickets t.shape)
  obtain ⟨C,hc⟩ := compact
  have first : EffectiveBoundedTask.Runs cmd p (fun t => (query t).count + p t) query reply := by
    apply EffectiveBoundedTask.Runs.of_time
    exact ⟨C,fun t env park => (hc t.shape env park).mono (Nat.mul_le_mul_left C (Nat.le_succ _))⟩
  have paired := AgendaOps.left first (fun t => send (laneFlat (a+1) W t.shape t.row))
  apply paired.bound 1 11
  all_goals intro t
  all_goals have px : p t ≤ A t := (power_le a d t.shape).trans (allowance_mono de t.shape)
  · omega
  · have h : Header.scale (a+1) t.shape+1 ≤ p t := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.succ_pos (Header.scale (a+1) t.shape)) hd)
    have row := (laneSize a W t.shape t.row).trans (Nat.mul_le_mul_left 9 (area_le a e t.shape))
    change size (laneFlat (a+1) W t.shape t.row) ≤ 9*A t at row
    change Header.scale (a+1) t.shape + p t + size (laneFlat (a+1) W t.shape t.row) + 1 ≤ 11*(A t+1)
    omega

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileLowWalk
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical elementary walker for all arities and ticket streams -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileLowWalk
open IntegerMultiplication Code Strip Staff Carry Space PhysicalWalsh PhysicalWalshNode
open ElementaryGate (Bits2 natAction)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep (relabel)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep (gate_area)

/-- Creating unary cut rulers reads only one binary ticket. Its elapsed time
includes the output size, independently of the enclosing Walsh descriptor. -/
private theorem cuts : ∃ d C : ℕ,
    let b (t : Triple) := C*(size (compact t)+1)^d+size (ElementaryGate.header t.1 t.2.1 t.2.2)
    BoundedTask b b (send ∘ compact) (fun t => send (ElementaryGate.header t.1 t.2.1 t.2.2)) := by
  let r : Regime Triple := ⟨size ∘ compact,send ∘ compact,Dom.base _⟩
  have read : r.Has compact := r.self
  have p : Figure r (fun t => t.1) := ⟨_,read.ez Easy.fst,fun t => Header.binary_value _⟩
  have g : Figure r (fun t => t.2.1) := ⟨_,read.ez (Easy.snd.compose Easy.fst),fun t => Header.binary_value _⟩
  have b : Figure r (fun t => t.2.2) := ⟨_,read.ez (Easy.snd.compose Easy.snd),fun t => Header.binary_value _⟩
  have mint := ((Mint.tally p).pair (Mint.tally ((g.multiplied (Figure.natural 2)).multiplied b))).pair
    ((Mint.tally (p.multiplied g)).pair (Mint.tally b))
  exact mint.bounded

variable {σ : Bits2 → Bits2}

private theorem recordSize (t : World σ) (j : ℕ) : size (rows t j) ≤ 9*volume t := by
  rw [rows,← List.map_map,PhysicalWalsh.Padding.marks_size,List.length_map,List.length_range]
  unfold volume;ring_nf;omega

private theorem rulerSize {p g b : ℕ} (hp : 0<p) (hg : 0<g) (hb : 0<b) :
    size (ElementaryGate.header p g b) ≤ 8*(p*2*g*2*b)+7 := by
  have a : p ≤ p*2*g*2*b := by rw [show p*2*g*2*b = p*(2*g*2*b) by ring];exact Nat.le_mul_of_pos_right _ (by positivity)
  have h : g*2*b ≤ p*2*g*2*b := by rw [show p*2*g*2*b = (p*2)*(g*2*b) by ring]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have z : p*g ≤ p*2*g*2*b := by rw [show p*2*g*2*b = (p*g)*(2*2*b) by ring];exact Nat.le_mul_of_pos_right _ (by positivity)
  have r : b ≤ p*2*g*2*b := Nat.le_mul_of_pos_left _ (by positivity)
  unfold ElementaryGate.header
  simp only [size_prod,size_tally,tally_length];omega

/-- A single closed command (for the chosen two-bit lookup) processes every
stream. The outer parameter never selects an implementation by choice. -/
theorem universal (σ : Bits2 → Bits2) : ∃ d C : ℕ,
    let S (t : World σ) := C*(size (tickets t)+1)^d + volume t
    BoundedTask (fun t : World σ => (t.steps+1)*(S t+1)) S
      (fun t => send (tickets t,rows t 0)) (fun t => send (rows t t.steps)) := by
  obtain ⟨e,K,mint⟩ := cuts
  let d := e+1
  let C := K+1
  let S (t : World σ) := C*(size (tickets t)+1)^d+volume t
  let X := (t : World σ) × Fin (tickets t).length
  let j (z : X) : Fin z.1.steps := ⟨z.2,by simpa only [tickets,List.length_ofFn] using z.2.isLt⟩
  let P (z : X) := z.1.P (j z)
  let G (z : X) := z.1.G (j z)
  let B (z : X) := z.1.B (j z)
  let tag (z : X) : Triple := (P z,G z,B z)
  let v (z : X) := S z.1
  let top (z : X) := (tickets z.1).get z.2
  let head (z : X) := ElementaryGate.header (P z) (G z) (B z)
  let read (z : X) := Dusk.mark ∘ z.1.row z.2
  let input (z : X) := rows z.1 z.2
  let output (z : X) := rows z.1 (z.2.val+1)
  have hTicket (z : X) : top z = compact (tag z) := by simp only [top,tickets,List.get_eq_getElem,List.getElem_ofFn];rfl
  have hPart (z : X) : size (compact (tag z)) ≤ size (tickets z.1) := by
    have h := Sequence.size_drop (tickets z.1) z.2
    rw [List.drop_eq_getElem_cons z.2.isLt,size_cons] at h
    change size (top z) + _ + 1 ≤ size (tickets z.1) at h
    rw [← hTicket];omega
  have full (t : World σ) : t.count + 1 ≤ volume t := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have V (t : World σ) : volume t ≤ S t := Nat.le_add_left ..
  have Cap (t : World σ) : size (tickets t)+1 ≤ S t := by
    have h := Nat.pow_le_pow_right (Nat.succ_pos (size (tickets t))) (show 1 ≤ d by dsimp [d];omega)
    rw [pow_one] at h
    exact (h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_right ..)
  have fit (z : X) : K*(size (compact (tag z))+1)^e ≤ v z := by
    apply le_trans _ (Nat.le_add_right ..)
    exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (Nat.succ_le_succ (hPart z)) e).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
  have dims (z : X) : P z*2*G z*2*B z=z.1.count := z.1.dims _
  have cuts (z : X) : size (head z) ≤ 8*v z+7 := by
    have h := rulerSize (z.1.pPos (j z)) (z.1.gPos (j z)) (z.1.bPos (j z))
    change size (head z) ≤ 8*(P z*2*G z*2*B z)+7 at h
    rw [dims] at h
    have n := (full z.1).trans (V z.1); change z.1.count+1 ≤ v z at n;omega
  have start : BoundedTask v v (send ∘ top) (send ∘ head) := by
    have run := (mint.on tag).bound (time':=v) (space':=v) 10 10
      (fun z => by have h := fit z;have g := cuts z;change _ + size (head z)+1 ≤ 10*(v z+1);omega)
      (fun z => by have h := fit z;have g := cuts z;change _ + size (head z)+1 ≤ 10*(v z+1);omega)
    exact run.conform (fun _ => rfl) (fun _ => rfl) (fun z => congrArg send (hTicket z).symm) (fun _ => rfl)
  have inEq (z : X) : (List.range (P z*2*G z*2*B z)).map (read z) = input z := by rw [dims];rfl
  have outEq (z : X) : (List.range (P z*2*G z*2*B z)).map (read z ∘ natAction (G z) (B z) σ) = output z := by
    rw [dims];apply List.map_congr_left;intro n _;exact congrArg Dusk.mark (z.1.next (j z) n).symm
  have budget (z : X) : ElementaryGate.budget (P z) (G z) (B z)
      (size ((List.range (P z*2*G z*2*B z)).map (read z)))+1 ≤ 12*(v z+1) := by
    rw [inEq]
    have h := (recordSize z.1 z.2).trans (Nat.mul_le_mul_left 9 (V z.1))
    have g := gate_area (z.1.pPos (j z)) (z.1.gPos (j z)) (z.1.bPos (j z))
    change (P z+1)*(G z+1)*(B z+1) ≤ 2*(P z*2*G z*2*B z) at g
    rw [dims] at g
    have u := (full z.1).trans (V z.1)
    change size (input z) ≤ 9*v z at h;change z.1.count+1 ≤ v z at u
    unfold ElementaryGate.budget;omega
  have gate := (ElementaryGate.boundedOrdinal σ P G B read).bound 12 12 budget budget
  have op : BoundedTask v v (fun z=>send (head z,input z)) (fun z=>send (head z,output z)) :=
    gate.conform (fun _ => rfl) (fun _ => rfl) (fun z=>congrArg (fun q => send (head z,q)) (inEq z))
      (fun z=>congrArg (fun q => send (head z,q)) (outEq z))
  have step := relabel v top head input output start op
  have walk := Sequence.walk tickets rows (fun t _ => S t) (fun t => 9*S t)
    (fun t k _ => (recordSize t k).trans (Nat.mul_le_mul_left 9 (V t)))
    (step.mono (fun _ => le_rfl) (fun z => Nat.le_mul_of_pos_left (v z) (by decide : 0 < 9)))
  refine ⟨d,C,?_⟩
  apply (walk.bound (time':=fun t=> (t.steps+1)*(S t+1)) (space':=S) 15 11 ?_ ?_).conform
    (fun _ => rfl) (fun _ => rfl) (fun _=>rfl) (fun t => congrArg (fun k => send (rows t k)) (List.length_ofFn (f:=fun j : Fin t.steps => (Header.binary (t.P j),Header.binary (t.G j),Header.binary (t.B j)))))
  · intro t
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have len : (tickets t).length = t.steps := List.length_ofFn
    rw [len]
    change size (tickets t)+9*S t+1+t.steps*(S t+(size (tickets t)+9*S t)+1)+1 ≤ 15*((t.steps+1)*(S t+1)+1)
    have a := Cap t
    have b := Nat.mul_le_mul_left t.steps a
    ring_nf at b ⊢;omega
  · intro t;have := Cap t;omega

end PhysicalWalshCompileLowWalk

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective physical prefix-XOR commands for varying Walsh templates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open CommonRegisters GeneratorSyntax Filter
open PhysicalWalshCompileSwapRulers (Control World regime)
open PhysicalWalshCompileElementaryAgenda (steps agenda)
open ElementaryGate (Bits2)

private theorem fixedWalk (b : Bool) : ∃ d C cmd, Walks b d C cmd := by
  obtain ⟨d,C,c,h⟩ := PhysicalWalshCompileLowWalk.universal (direction b)
  exact ⟨d,C,c,h⟩

/-- A run on the normalized local clock, for the actual slot and orientation. -/
private theorem release {a W D d e f E C J : ℕ} (stepsOf : World → ℕ)
    (bound : ∀ u, stepsOf u ≤ ElementarySchedule.slotWidth (u.a+1) u.shape) (i j : Fin (a+1)) (ne : i ≠ j)
    (header walk : Cmd) (hd : 1 ≤ d) (de : d ≤ E) (fe : f*e+1 ≤ E)
    (hc : ∃ B : ℕ, ∀ s env park,
      Fits env header (pile 0 (send (Header.wire (a+1) s)) park)
        (pile 0 (send (agenda stepsOf (world W i j D s))) park) (B*(Header.scale (a+1) s+1)^d))
    (hs : ∀ s, size (agenda stepsOf (world W i j D s)) ≤ J*(Header.scale (a+1) s+1)^f)
    (hw : Walks (decide (i.val<j.val)) e C walk) :
    let c s := stepsOf (world W i j D s)
    PhysicalWalshCompileXorRoute.Flat (a:=a) (W:=W) (nodeScan a W E (ElementarySweep.prefixExtra (a+1) c))
      (nodeArena a W E) (PhysicalWalshCompileXorSwap.slice c i j) ((KernelEffectiveFamily.leftCmd header).join walk) := by
  intro c
  let tWorld := instanceOf (W:=W) stepsOf bound i j ne D
  let T (t : XorInput W) := nodeScan a W E (ElementarySweep.prefixExtra (a+1) c) t.shape
  let S (t : XorInput W) := nodeArena a W E t.shape
  let N (t : XorInput W) := groups W t.shape*PhysicalWalshNode.inner (a+1) t.shape
  let V (t : XorInput W) := C*(size (agenda stepsOf (world W i j D t.shape))+1)^e+(N t+1)*(t.shape.w+1)
  have dominates (s : Shape) : allowance (a+1) E s ≤ nodeArena a W E s := le_max_left ..
  have prelude_ := prepare (W:=W) hd de header (fun s => agenda stepsOf (world W i j D s)) hc
  have pre := prelude_.mono (t':=T) (s':=S) (fun t => (dominates t.shape).trans (Nat.le_add_right ..))
    (fun t => dominates t.shape)
  have walkRun := EffectiveBoundedTask.Runs.on hw tWorld
  let K := C*(J+1)^e
  have charges (t : XorInput W) : (c t.shape+1)*(V t+1)+1 ≤ (K+3)*(T t+1) ∧ V t+1 ≤ (K+2)*(S t+1) := by
    have rows : N t ≤ count (a+1) t.shape := Nat.mul_le_mul_right _
      (max_le t.shape.pref_pos (Nat.div_le_self ..))
    have ⟨rt,rs⟩ := walker_charge (d:=E) (e:=e) (C:=C) (N:=N t) (S:=V t) t.shape c
      (bound (world W i j D t.shape)) (hs _) rows rfl fe
    exact ⟨rt.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add_right (dominates t.shape) _))),
      rs.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (dominates t.shape)))⟩
  have post := walkRun.bound (t':=T) (s':=S) (K+3) (K+2) (fun t => (charges t).1) (fun t => (charges t).2)
  have stages : EffectiveBoundedTask.Runs walk T S
      (fun t => send (agenda stepsOf (world W i j D t.shape), laneFlat (a+1) W t.shape t.row))
      (fun t => send (laneFlat (a+1) W t.shape (PhysicalWalshCompileXorSwap.slice c i j t.shape t.row))) := by
    apply AgendaOps.conform post (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl)
    intro t
    change send (agenda stepsOf (world W i j D t.shape),
      laneFlat (a+1) W t.shape (t.row ∘ ElementarySweep.address i j t.shape 0)) = _
    rw [show t.row ∘ ElementarySweep.address i j t.shape 0 = t.row from funext fun n => congrArg t.row (ElementarySweep.address_zero i j t.shape n)]
  exact pre.sequence stages

private theorem effective_emitter (header : Control → Cmd) (w : Bool → Cmd) (h : Effective ltr header) :
    Effective ltr (emitter header w) := by
  apply (KernelEffectiveFamily.effective_left h).join
  have pred : PrimrecPred (fun k : Control => k.2.2.1 < k.2.2.2.1) :=
    Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact (Computable.cond pred.decide.to_comp (Computable.const (file ltr (w true))) (Computable.const (file ltr (w false)))).of_eq
    (fun k => by by_cases lt : k.2.2.1 < k.2.2.2.1 <;> simp [lt])

/-- The raw compiler emits one header generator followed by one of two fixed
ticket walkers. One polynomial degree and register bound suffice for every
slot, reserve degree, recursive width, and row. -/
theorem compiledFor (stepsOf : World → ℕ) (known : IntegerMultiplication.Staff.Realizes regime stepsOf)
    (bound : ∀ u, stepsOf u ≤ ElementarySchedule.slotWidth (u.a+1) u.shape) : ∃ (R E : ℕ) (c : Control → Cmd),
    Effective ltr c ∧ (∀ k, Within R (c k)) ∧
    ∀ a W (i j : Fin (a+1)), i ≠ j → ∀ D d, E ≤ d →
      PhysicalWalshCompileXorRoute.Flat (a:=a) (W:=W) (nodeScan a W d (ElementarySweep.prefixExtra (a+1) (fun s => stepsOf (world W i j D s))))
        (nodeArena a W d) (PhysicalWalshCompileXorSwap.slice (fun s => stepsOf (world W i j D s)) i j) (c (a+1,W,i.val,j.val,D)) := by
  have generated := PhysicalWalshCompileElementaryAgenda.generated stepsOf known
  obtain ⟨N,d,header,hd,he,hr,hc⟩ := PhysicalWalshCompileSwapRulers.configured generated
  obtain ⟨f,hs⟩ := PhysicalWalshCompileSwapRulers.compact_size generated
  choose exp coef walk hw using fixedWalk
  let E := max d (f*(max (exp false) (exp true))+1)
  obtain ⟨R,rR,hN,hF,hT⟩ := ((eventually_gt_atTop (0:ℕ)).and ((eventually_ge_atTop N).and
    ((RegisterSelect.within_eventually (walk false)).and (RegisterSelect.within_eventually (walk true))))).exists
  refine ⟨R,E,emitter header walk,effective_emitter header walk he,fun k => ?_,?_⟩
  · refine ⟨KernelEffectiveFamily.within_left rR (RegisterSelect.within_mono hN _ (hr k)),?_⟩
    split <;> assumption
  intro a W i j ne D n hn
  obtain ⟨B,hB⟩ := hc a W i j D
  obtain ⟨J,hJ⟩ := hs a W i j D
  let b := decide (i.val<j.val)
  have eqn : (if i.val < j.val then walk true else walk false) = walk b := by by_cases lt : i.val < j.val <;> simp [b,lt]
  have e : exp b ≤ max (exp false) (exp true) := by cases b <;> first | exact le_max_left .. | exact le_max_right ..
  have h₁ : d ≤ n := (le_max_left ..).trans hn
  have h₂ : f*exp b+1 ≤ n := (Nat.succ_le_succ (Nat.mul_le_mul_left f e)).trans ((le_max_right ..).trans hn)
  unfold emitter
  simp only [eqn]
  apply release stepsOf bound i j ne _ _ hd h₁ h₂ _ hJ (hw b)
  refine ⟨B,fun s env park => ?_⟩
  simpa only [Nat.add_zero,world,PhysicalWalshCompileSwapRulers.control,PhysicalWalshCompileSwapRulers.descriptor] using hB s env park

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryRaw
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Raw-template addressing of the named elementary XOR sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code PhysicalWalshNode
open PhysicalWalshCompileSwapRulers (World regime)
open KernelPass.ComputableSyntax KernelPass.ComputableSyntax.Packed CommonRegisters GeneratorSyntax

theorem primrec_rawKey : Primrec rawKey := by
  let T := ℕ × PhysicalWalshCompileXorSwap.Params
  have raw : Primrec (fun p : T => p.2.1) := Primrec.fst.comp Primrec.snd
  have arg : Primrec (fun p : T => p.2.2) := Primrec.snd.comp Primrec.snd
  have A := Primrec.fst.comp raw
  have parse := KernelPass.ComputableSyntax.Shape.primrec_algebra.comp A (Primrec.snd.comp raw)
  exact A.pair (((Primrec.fst.comp Primrec.fst).comp parse).pair
    ((Primrec.fst.comp arg).pair ((Primrec.snd.comp arg).pair Primrec.fst)))

/-- The caller can choose the low reserve degree after receiving the rectangle
degree. Its joint natural parameter remains part of the computable emitter. -/
theorem compileFor (stepsOf : World → ℕ) (known : IntegerMultiplication.Staff.Realizes regime stepsOf)
    (bound : ∀ u, stepsOf u ≤ ElementarySchedule.slotWidth (u.a+1) u.shape) : ∃ (R E : ℕ) (c : ℕ × PhysicalWalshCompileXorSwap.Params → Cmd),
    Effective ltr c ∧ (∀ k, Within R (c k)) ∧
    ∀ a W (ops : List Op), (Packed.decode (a+1) ops).i = W → ∀ (i j : Fin (a+1)), i ≠ j → ∀ D d, E ≤ d →
      PhysicalWalshCompileXorRoute.Flat (a:=a) (W:=W) (nodeScan a W d (ElementarySweep.prefixExtra (a+1) (fun s => stepsOf (world W i j D s))))
        (nodeArena a W d) (PhysicalWalshCompileXorSwap.slice (fun s => stepsOf (world W i j D s)) i j) (c (D,(a+1,ops),i.val,j.val)) := by
  obtain ⟨R,E,c,h,hr,run⟩ := compiledFor stepsOf known bound
  refine ⟨R,E,c ∘ rawKey,h.comp primrec_rawKey.to_comp,fun _ => hr _,?_⟩
  intro a W ops eqW i j ne D d hD
  dsimp only [rawKey,Function.comp_apply]
  rw [← Packed.decode_shape,show (Packed.decode (a+1) ops).shape.1.1 = W from eqW]
  exact run a W i j ne D d hD

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileGrade
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing a Walsh reserve degree from the runtime descriptor

A logarithmic degree gives a squared-logarithm reserve. Its value can be
supplied to the same universal header code as any literal degree, while the
physical caller retains one program for all shapes of its kernel template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileGrade
open IntegerMultiplication Code Strip Staff Carry PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers CommonRegisters GeneratorSyntax

theorem live_realizes : Realizes regime live := (Figure.of_spoken (scale.plus (Realizes.fix 1))).short_log

theorem regrade_input : regime.Has (input ∘ regrade) :=
  (arity.pair (batch.pair (src.pair (dst.pair live_realizes)))).pair wire

/-- Regenerating the compact configuration, including its unary log, is a
polynomial-size transformation even with all four geometric literals varied. -/
theorem has {Z : Type} [Codec Z] {f : World → Z} (h : regime.Has f) : regime.Has (f ∘ regrade) :=
  regrade_input.chain ((Task.BT.map h regrade).mono regrade_input.extent)

end PhysicalWalshCompileGrade

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryGraded
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective prefix XOR at a descriptor-dependent squared-logarithm reserve -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code Staff PhysicalWalshNode KernelPass.ComputableSyntax
open CommonRegisters GeneratorSyntax
open PhysicalWalshCompileSwapRulers (World regime)

/-- The reserve is read from each node descriptor. No reserve depth is
needed in the outer opcode generating the physical program. -/
theorem compileGraded : ∃ (R E : ℕ) (low : PhysicalWalshCompileXorSwap.Params → Cmd),
    Effective ltr low ∧ (∀ k, Within R (low k)) ∧
    ∀ a W (ops : List Op), (Packed.decode (a+1) ops).i = W →
    ∀ (src dst : Fin (a+1)), src ≠ dst → ∀ d, E ≤ d →
      PhysicalWalshCompileXorRoute.Flat (a:=a) (W:=W)
        (nodeScan a W d (ElementarySweep.prefixExtra (a+1) (gradedCut (a+1))))
        (nodeArena a W d) (PhysicalWalshCompileXorSwap.slice (gradedCut (a+1)) src dst)
        (low ((a+1,ops),src.val,dst.val)) := by
  let n (u : World) := PhysicalWalshCompileElementaryAgenda.steps true (PhysicalWalshCompileGrade.regrade u)
  have h : Realizes regime n :=
    PhysicalWalshCompileGrade.has (PhysicalWalshCompileElementaryAgenda.steps_realizes true)
  have bound (u : World) : n u ≤ ElementarySchedule.slotWidth (u.a+1) u.shape :=
    PhysicalWalshCompileElementaryAgenda.steps_le true (PhysicalWalshCompileGrade.regrade u)
  obtain ⟨R,E,c,hc,rc,ok⟩ := compileFor n h bound
  exact ⟨R,E,fun k => c (0,k),hc.comp ((Computable.const 0).pair Computable.id),
    fun k => rc (0,k),fun a W ops eq src dst ne d hd => ok a W ops eq src dst ne 0 d hd⟩

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorSelect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective choice of the five physical passes for a directed column XOR -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute

open IntegerMultiplication Code KernelPass.ComputableSyntax CommonRegisters GeneratorSyntax

private theorem effective_if {X : Type} [Primcodable X] {f g : X → Cmd} {p : X → Prop}
    [DecidablePred p] (hp : PrimrecPred p) (hf : Effective ltr f) (hg : Effective ltr g) :
    Effective ltr (fun x => if p x then f x else g x) :=
  (Computable.cond hp.decide.to_comp hf hg).of_eq (fun x => by by_cases h : p x <;> simp [h])

theorem within_ordered {R : ℕ} {skip : Cmd} {swap : SwapArgs → Cmd}
    (hz : Within R skip) (hs : ∀ e, Within R (swap e)) (e : SwapArgs) :
    Within R (ordered skip swap e) := by unfold ordered; split_ifs <;> first | assumption | apply hs

private theorem effective_exchange {X : Type} [Primcodable X] {f g h : X → ℕ}
    (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable (fun x => exchange (f x) (g x) (h x)) := by
  have eq (a b : X → ℕ) (ha : Computable a) (hb : Computable b) :
      Computable (fun x => decide (a x = b x)) := Primrec.eq.decide.to_comp.comp ha hb
  exact (Computable.cond (eq h f hh hf) hg (Computable.cond (eq h g hh hg) hf hh)).of_eq
    (fun x => by simp only [exchange, Bool.cond_decide])

theorem exchange_fin {A : ℕ} (src newSrc dst : Fin A) :
    exchange src newSrc dst = (Equiv.swap src newSrc dst).val := by
  simp only [Equiv.swap_apply_def,exchange,Fin.val_inj]
  split_ifs <;> rfl

theorem within_emit {R : ℕ} {link : Cmd → Cmd → Cmd} {skip : Cmd} {swap : SwapArgs → Cmd}
    {front : Raw → Cmd} {target source : Raw → ℕ}
    (hl : ∀ c d, Within R c → Within R d → Within R (link c d))
    (hz : Within R skip) (hs : ∀ e, Within R (swap e)) (hf : ∀ r, Within R (front r))
    (raw : Raw) (op : Op) : Within R (emit link skip swap front target source raw op) := by
  simp only [emit]
  split
  · exact hz
  · exact hl _ _ (hl _ _ (hl _ _ (hl _ _ (within_ordered hz hs _) (within_ordered hz hs _))
      (hf _)) (within_ordered hz hs _)) (within_ordered hz hs _)

theorem primrec_canonicalTarget : Primrec canonicalTarget :=
  Primrec.ite (Primrec.nat_lt.comp (.const 2) Primrec.id) (.const 2)
    (Primrec.nat_sub.comp Primrec.id (.const 1))

theorem primrec_canonicalSource : Primrec canonicalSource :=
  Primrec.ite (Primrec.nat_lt.comp (.const 2) Primrec.id) (.const 1) (.const 0)

theorem canonical_apart {a : ℕ} (ha : 0<a) : canonicalTarget (a+1) ≠ canonicalSource (a+1) := by
  unfold canonicalTarget canonicalSource; split <;> omega

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorConjugate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical correctness of the emitted five-pass Walsh column route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute

open IntegerMultiplication Code KernelPass.ComputableSyntax PhysicalWalshNode PhysicalWalshContext
open GeneratorSyntax CommonRegisters PhysicalWalshNode.Route

variable {K : Kit} {R a W : ℕ} {scan arena : PhysicalWalshNode.Shape → ℕ}

private theorem same_action {F G : (s : PhysicalWalshNode.Shape) → Data s → Data s} {cmd : Cmd}
    (h : Flat (a:=a) (W:=W) scan arena F cmd) (eq : ∀ s x, F s x = G s x) :
    Flat (a:=a) (W:=W) scan arena G cmd := by
  have e : F = G := funext fun s => funext (eq s)
  rwa [← e]

/-- A full interchange on any pair uses one ordered rectangle or the
descriptor-erasing identity on coincident axes. -/
theorem runs_ordered (hk : Legal K R) (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1)) s ≤ arena s)
    (swap : SwapArgs → Cmd) (raw : Raw)
    (swaps : ∀ i j : Fin (a+1), j < i → Flat (a:=a) (W:=W) scan arena
      (axisSwap i j) (swap (raw,i.val,j.val))) (i j : Fin (a+1)) :
    Flat (a:=a) (W:=W) scan arena (axisSwap i j) (ordered K.erase swap (raw,i.val,j.val)) := by
  by_cases eqn : i = j
  · subst j
    simpa only [ordered,ite_true, if_true] using
      same_action (hk.runs_id cost fit) (fun s x => (axisSwap_self i s x).symm)
  have diff : i.val ≠ j.val := fun h => eqn (Fin.ext h)
  by_cases ji : j.val < i.val
  · simpa only [ordered,ite_eq_right diff,ite_eq_left ji] using swaps i j ji
  · have ij : i < j := show i.val < j.val by omega
    have h := same_action (swaps j i ij) (G:=axisSwap i j) (fun s x => by
      rw [axisSwap,axisSwap,Equiv.swap_comm j i])
    simpa only [ordered,ite_eq_right diff,ite_eq_right ji] using h

/-- Both mathematical compositions and the named stack command contain the
same four slot transpositions and canonical XOR. -/
theorem runs_emit (hk : Legal K R) (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1)) s ≤ arena s)
    {swap : SwapArgs → Cmd} {front : Raw → Cmd} (to_ from_ : Raw → ℕ)
    (raw : Raw) (op : Op) (dst src target source : Fin (a+1))
    (hd : arg op 0 = dst.val) (hs : arg op 1 = src.val)
    (ht : to_ raw = target.val) (hu : from_ raw = source.val)
    (apart : dst ≠ src → target ≠ source)
    (swaps : ∀ i j : Fin (a+1), j < i → Flat (a:=a) (W:=W) scan arena
      (axisSwap i j) (swap (raw,i.val,j.val)))
    (gate : dst ≠ src → Flat (a:=a) (W:=W) scan arena (PhysicalWalshNode.xor a (target,source)) (front raw)) :
    PhysicalWalshCompileXorPacket.FlatRuns (W:=W) scan arena (dst,src)
      (emit K.chain K.erase swap front to_ from_ raw op) := by
  change Flat (a:=a) (W:=W) scan arena (PhysicalWalshNode.xor a (dst,src)) _
  by_cases eqn : dst = src
  · subst src
    simp only [emit,hd,hs,ite_true, if_true]
    apply same_action (hk.runs_id cost fit)
    intro s x
    funext n
    simp [PhysicalWalshNode.xor]
  have diff : dst.val ≠ src.val := fun h => eqn (Fin.ext h)
  let j := Equiv.swap src source dst
  have first := runs_ordered hk cost fit swap raw swaps src source
  have next := runs_ordered hk cost fit swap raw swaps j target
  have h := hk.runs_chain cost fit (hk.runs_chain cost fit (hk.runs_chain cost fit
    (hk.runs_chain cost fit first next) (gate eqn)) next) first
  have full := same_action h (G:=PhysicalWalshNode.xor a (dst,src)) (swap_route dst src target source eqn (apart eqn))
  simpa only [emit,hd,hs,ht,hu,ite_eq_right diff,exchange_fin,j] using full

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorRouteParam
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Directed Walsh routing with an external arithmetic calibration -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute
open IntegerMultiplication Code KernelPass.ComputableSyntax PhysicalWalshNode PhysicalWalshContext
open GeneratorSyntax CommonRegisters PhysicalWalshNode.Route
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileXorRoute (effective_if)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileXorRoute (effective_exchange)

variable {Z : Type} [Primcodable Z]

private theorem orderedWith (skip : Cmd) {swap : Z × SwapArgs → Cmd} (hs : Effective ltr swap) :
    Effective ltr (fun t : Z × SwapArgs => ordered skip (fun k => swap (t.1,k)) t.2) := by
  let x (t : Z × SwapArgs) := t.2.2.1
  let y (t : Z × SwapArgs) := t.2.2.2
  have hx : Primrec x := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hy : Primrec y := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have raw : Primrec (fun t : Z × SwapArgs => t.2.1) := Primrec.fst.comp Primrec.snd
  exact effective_if (Primrec.eq.comp hx hy) (effective_const _ _)
    (effective_if (Primrec.nat_lt.comp hy hx) hs (hs.comp (Primrec.fst.pair (raw.pair (hy.pair hx))).to_comp))

private theorem effectiveEmitWith (K : Kit) {swap : Z × SwapArgs → Cmd} {front : Z × Raw → Cmd}
    (hs : Effective ltr swap) (hf : Effective ltr front) :
    Effective ltr (Function.uncurry (emitWith K swap front)) := by
  let X := (Z × Raw) × Op
  have par : Computable (fun e : X => e.1.1) := Computable.fst.comp Computable.fst
  have raw : Computable (fun e : X => e.1.2) := Computable.snd.comp Computable.fst
  have src : Primrec (fun e : X => arg e.2 1) := primrec_arg.comp Primrec.snd (.const 1)
  have dst : Primrec (fun e : X => arg e.2 0) := primrec_arg.comp Primrec.snd (.const 0)
  have a := Computable.fst.comp raw
  have u := primrec_canonicalSource.to_comp.comp a
  have t := primrec_canonicalTarget.to_comp.comp a
  have s := orderedWith K.erase hs
  have f := s.comp (par.pair (raw.pair (src.to_comp.pair u)))
  have g := s.comp (par.pair (raw.pair ((effective_exchange src.to_comp u dst.to_comp).pair t)))
  exact effective_if (Primrec.eq.comp dst src) (effective_const _ _)
    (K.effective_chain (K.effective_chain (K.effective_chain (K.effective_chain f g) (hf.comp Computable.fst)) g) f)

/-- The external calibration is available when emitting every one of the five
tables. The execution keeps the same node packet, clock and parked-data bound as the
uncalibrated conjugation. -/
theorem compileWith (swap : Z × SwapArgs → Cmd) (front : Z × Raw → Cmd)
    (hs : Effective ltr swap) (hg : Effective ltr front) (N : ℕ)
    (rs : ∀ k, Within N (swap k)) (rg : ∀ k, Within N (front k)) :
    ∃ (route : Z × Raw → Op → Cmd) (M : ℕ), Effective ltr (Function.uncurry route) ∧
      (∀ k op, Within M (route k op)) ∧
      ∀ (z : Z) (a W : ℕ) (ops : List Op) (scan arena : PhysicalWalshNode.Shape → ℕ),
        (∀ s, arena s ≤ scan s) →
        (∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1)) s ≤ arena s) →
        (∀ i j : Fin (a+1), j < i → Flat (a:=a) (W:=W) scan arena (axisSwap i j)
          (swap (z,(a+1,ops),i.val,j.val))) →
        (0 < a → Flat (a:=a) (W:=W) scan arena (PhysicalWalshNode.xor a (targetAxis a,sourceAxis a))
          (front (z,a+1,ops))) →
        ∀ (op : Op) (hd : arg op 0 < a+1) (hs : arg op 1 < a+1),
          PhysicalWalshCompileXorPacket.FlatRuns (W:=W) scan arena (⟨_,hd⟩,⟨_,hs⟩) (route (z,a+1,ops) op) := by
  obtain ⟨K,R,hK⟩ := exists_kit
  let M := max R N
  have r : R ≤ M := le_max_left ..
  have n : N ≤ M := le_max_right ..
  let target := canonicalTarget ∘ (Prod.fst : Raw → ℕ)
  let source := canonicalSource ∘ (Prod.fst : Raw → ℕ)
  refine ⟨emitWith K swap front,M,effectiveEmitWith K hs hg,?_,?_⟩
  · intro k op
    exact within_emit (fun _ _ => hK.within_chain r) (hK.within_erase r)
      (fun p => RegisterSelect.within_mono n _ (rs (k.1,p))) (fun raw => RegisterSelect.within_mono n _ (rg (k.1,raw)))
      k.2 op
  · intro z a W ops scan arena cost fit sw gate op hd hsrc
    let dst : Fin (a+1) := ⟨arg op 0,hd⟩
    let src : Fin (a+1) := ⟨arg op 1,hsrc⟩
    have pos (h : dst ≠ src) : 0 < a := by
      by_contra! ha
      have hi := dst.isLt
      have hj := src.isLt
      exact h (Fin.ext (by omega))
    apply runs_emit hK cost fit target source (a+1,ops) op dst src (targetAxis a) (sourceAxis a)
      rfl rfl rfl rfl _ sw (fun h => gate (pos h))
    exact fun h eqn => canonical_apart (pos h) (congrArg Fin.val eqn)

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshEffectiveRoutes
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named XOR routes at the square-logarithmic cutoff -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshEffectiveRoutes
open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode PhysicalWalshNode.FrontDispatch
open CommonRegisters GeneratorSyntax KernelPass.ComputableSyntax
open PhysicalWalshCompileXorRoute (Flat SwapArgs)
open PhysicalWalshCompileElementaryRelease (gradedCut)
open PhysicalWalshCompile (Dispatch.XorRuns)

variable {Z : Type} [Primcodable Z]

/-- Three generated low-field XOR passes and a generated high rectangle
perform one whole-slot transposition. The five-pass compiler requests
strictly ordered axes. -/
private theorem swaps (high : Z × SwapArgs → Cmd) (eh : Effective ltr high) (H : ℕ)
    (rh : ∀ k, Within H (high k)) :
    ∃ (swap : Z × SwapArgs → Cmd) (N E : ℕ), Effective ltr swap ∧ (∀ k, Within N (swap k)) ∧
      ∀ z a W ops d, E ≤ d → (Packed.decode (a+1) ops).i = W → ∀ scan arena,
        (∀ s, nodeArena a W d s ≤ arena s) → (∀ s, arena s ≤ scan s) →
        (∀ s, nodeScan a W d (ElementarySweep.prefixExtra (a+1) (gradedCut (a+1))) s ≤ scan s) →
        UpperAt high z a W ops scan arena → ∀ i j : Fin (a+1), j < i → _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileXorRoute.Flat (a:=a) (W:=W) scan arena
          (Route.axisSwap i j) (swap (z,(a+1,ops),i.val,j.val)) := by
  obtain ⟨L,E,low,el,rl,lr⟩ := PhysicalWalshCompileElementaryRelease.compileGraded
  obtain ⟨K,R,hk⟩ := PhysicalWalshCompileXorRoute.exists_kit
  let M := max (max L H) R
  have uL : L ≤ M := (le_max_left ..).trans (le_max_left ..)
  have uH : H ≤ M := (le_max_right ..).trans (le_max_left ..)
  have uR : R ≤ M := le_max_right ..
  let cmd (p : Z × SwapArgs) := PhysicalWalshCompileXorSwap.ordered K low (fun k => high (p.1,k)) p.2
  have lo : Effective ltr (fun p : Z × SwapArgs => low p.2) := el.comp Computable.snd
  have rev : Computable (fun p : Z × SwapArgs => PhysicalWalshCompileXorSwap.reverseKey p.2) :=
    (Computable.fst.comp Computable.snd).pair (((Computable.snd.comp Computable.snd).comp Computable.snd).pair
      ((Computable.fst.comp Computable.snd).comp Computable.snd))
  have l (k) := RegisterSelect.within_mono uL _ (rl k)
  refine ⟨cmd,M,E,K.effective_chain (K.effective_chain (K.effective_chain lo (el.comp rev)) lo) eh,
    fun k => hk.within_chain uR (hk.within_chain uR (hk.within_chain uR (l _) (l _)) (l _))
      (RegisterSelect.within_mono uH _ (rh k)),?_⟩
  intro z a W ops d ed width scan arena space time elem hr i j ji
  have sw := PhysicalWalshCompileXorSwap.runs_command hk (raw:=(a+1,ops))
    (low:=low) (high:=fun k => high (z,k)) (gradedCut (a+1)) scan arena
    (fun _ => min_le_left ..) time (fun s => (le_max_right ..).trans (space s))
    (fun u v uv => (lr a W ops width u v uv d ed).mono (fun t => elem t.shape) (fun t => space t.shape))
    hr i j
  unfold PhysicalWalshCompileXorSwap.command at sw
  dsimp only at sw
  rw [ite_eq_left (show j.val < i.val from ji)] at sw
  exact sw

/-- A single emitter accepts an arbitrary calibration, template and opcode.
Its clock and space apply to all off-diagonal gates of the decoded template. -/
theorem compileAt_q684_oai (high : Z × SwapArgs → Cmd) (front : Z × Raw → Cmd) (eh : Effective ltr high)
    (ef : Effective ltr front) (H F : ℕ) (rh : ∀ k, Within H (high k)) (rf : ∀ k, Within F (front k)) :
    ∃ (route : Z × Raw → Op → Cmd) (N E : ℕ), Effective ltr (Function.uncurry route) ∧
      (∀ k op, Within N (route k op)) ∧ ∀ z a W ops d (arity : 4 ≤ a), E ≤ d →
        (Packed.decode (a+1) ops).i = W → ∀ scan arena, (∀ s, nodeArena a W d s ≤ arena s) →
        (∀ s, arena s ≤ scan s) →
        (∀ s, nodeScan a W d (ElementarySweep.prefixExtra (a+1) (gradedCut (a+1))) s ≤ scan s) →
        UpperAt high z a W ops scan arena → FrontAt front z a W ops scan arena arity →
        PhysicalWalshCompile.Dispatch.XorRuns (fun raw => route (z,raw)) a W ops scan arena := by
  obtain ⟨swap,S,E,es,rs,runSwap⟩ := swaps high eh H rh
  obtain ⟨route,N,eff,reg,conjugate⟩ := PhysicalWalshCompileXorRoute.compileWith swap front es ef (max S F)
    (fun k => RegisterSelect.within_mono (le_max_left ..) _ (rs k))
    (fun k => RegisterSelect.within_mono (le_max_right ..) _ (rf k))
  refine ⟨route,N,E,eff,reg,?_⟩
  intro z a W ops d arity de width scan arena space time elem hi gate op _ hd hs _
  apply conjugate z a W ops scan arena time (fun s => (le_max_right ..).trans (space s))
    (runSwap z a W ops d de width scan arena space time elem hi) _ op hd hs
  intro _
  have axes : Interior.axes a arity =
      (PhysicalWalshCompileXorRoute.targetAxis a,PhysicalWalshCompileXorRoute.sourceAxis a) := by
    apply Prod.ext <;> apply Fin.ext <;>
      simp [Interior.axes,PhysicalWalshCompileXorRoute.targetAxis,PhysicalWalshCompileXorRoute.sourceAxis,
        PhysicalWalshCompileXorRoute.canonicalTarget,PhysicalWalshCompileXorRoute.canonicalSource,
        show 2<a+1 by omega]
  unfold FrontAt at gate
  rw [axes] at gate
  exact gate

end PhysicalWalshEffectiveRoutes

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.PhysicalWalshEffectiveRoutes.compileAt_q684_oai := @OAI.Computability.NearSquareRoot.PhysicalWalshEffectiveRoutes.compileAt_q684_oai
