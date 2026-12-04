-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.InterchangeROMFamily.exists_native_family_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:26.501666+00:00
-- url     : https://prove2.me/submissions/ce78fa84-1da5-417e-b63f-12ace1f92d2e

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.List.Basic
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
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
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
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Star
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
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
import Mathlib.LinearAlgebra.UnitaryGroup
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
import Theorems.hex_13.hex_bd.Thm_OAI_Computability_NearSquareRoot_GeneratorSyntax_effective_foldr_join_q684
import Theorems.hex_ba.hex_91.Thm_OAI_Computability_NearSquareRoot_InterchangeROMFamily_NativeFamily_ofComponents_q684
import Theorems.hex_7c.hex_e3.Thm_OAI_Computability_NearSquareRoot_InterchangeROMOuter_native_components_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_CartesianSize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Encoded volumes of Cartesian-product rows

Replicating the right input and then storing all pairs costs one copy of
each encoded entry for every choice in the other input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Cartesian

open IntegerMultiplication.Code

variable {X Y : Type*} [Codec X] [Codec Y]

/-- Encoded size of all pairs in a row with fixed first entry. -/
theorem size_pair_row (x : X) (r : List Y) :
    size (r.map fun y => (x, y)) = size r + r.length * (size x + 1) := by
  induction r with
  | nil => simp
  | cons y r ih => simp [ih, Nat.add_mul]; omega

/-- The intermediate rows, their individual processing budgets, and the list
of output rows fit within three times the Cartesian traversal budget. -/
theorem cartesian_row_budget (l : List X) (r : List Y) :
    size (l.map fun x => (x, r)) +
      costSum (fun z : X × List Y => (z.2.length + 1) * size z.1 + size z.2)
        (l.map fun x => (x, r)) +
      size (l.map fun x => r.map fun y => (x, y)) ≤
      3 * (size l * (r.length + 1) + size r * (l.length + 1) + 1) := by
  induction l with
  | nil => simp; omega
  | cons x l ih =>
    simp only [List.map_cons, costSum_cons, size_cons, size_prod, size_pair_row,
      List.length_cons]
    nlinarith

end Cartesian

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting a variable-width interchange address into equal recursive fields

A leading group and trailing remainder fit around the ordered recursive
fields on each wing. All views tabulate the same bytes. In particular the
spectators in the gap may have arbitrary dimensions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeFrame

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom IntegerMultiplication.Spindle

variable {J : Type} {n : ℕ} (ord : J ≃ Fin n) (b h f t : ℕ)

variable (P G B : Dims.Tape)

private theorem wings_swapped {X Y : Type} {x : Series X} {y : Series Y} {D E : Dims.Tape}
    (side : Slot x D y E) (z : SpanKey P G B X) :
    (wings P G B side).view.cast
      (z.1,side.alter z.2.1 (side.read z.2.2.2.1),z.2.2.1,
        side.alter z.2.2.2.1 (side.read z.2.1),z.2.2.2.2) =
      swapper _ _ _ ((wings P G B side).view.cast z) := by
  let a := wings P G B side
  have e := a.changed z ((a.pair z).2,(a.pair z).1)
  change _ = swapper _ _ _ (a.view.cast z)
  rw [← show a.bridge z ((a.pair z).2,(a.pair z).1) =
      (z.1,side.alter z.2.1 (side.read z.2.2.2.1),z.2.2.1,
        side.alter z.2.2.2.1 (side.read z.2.1),z.2.2.2.2) by
    rcases z with ⟨u, v, g, w, k⟩
    simp [a,wings]]
  exact e

theorem leading_cast (z : address (J:=J) b h f t P G B) :
    (leadingAxis ord b h f t P G B).view.cast (leading b h f t P G B z) =
      swapper _ _ _ ((leadingAxis ord b h f t P G B).view.cast z) := by
  rcases z with ⟨p, ⟨lh, lc, lt⟩, g, ⟨rh, rc, rt⟩, s⟩
  simpa [leadingAxis,firstSlot,leading] using wings_swapped P G B (firstSlot ord b h f t)
    (p,(lh,lc,lt),g,(rh,rc,rt),s)

theorem trailing_cast (z : address (J:=J) b h f t P G B) :
    (trailingAxis ord b h f t P G B).view.cast (trailing b h f t P G B z) =
      swapper _ _ _ ((trailingAxis ord b h f t P G B).view.cast z) := by
  rcases z with ⟨p, ⟨lh, lc, lt⟩, g, ⟨rh, rc, rt⟩, s⟩
  simpa [trailingAxis,lastSlot,trailing] using wings_swapped P G B (lastSlot ord b h f t)
    (p,(lh,lc,lt),g,(rh,rc,rt),s)

theorem center_cast (z : address (J:=J) b h f t P G B) :
    (axis ord b h f t P G B).view.cast (center b h f t P G B z) =
      swapper _ _ _ ((axis ord b h f t P G B).view.cast z) := rfl

theorem parent_cast (z : address (J:=J) b h f t P G B) :
    (parent ord b h f t P G B).cast
      (leading b h f t P G B (center b h f t P G B (trailing b h f t P G B z))) =
      swapper P G B ((parent ord b h f t P G B).cast z) := rfl

end InterchangeFrame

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

theorem clone_within {R i j u : ℕ} (hi : i < R) (hj : j < R) (hu : u < R) :
    Within R (clone i j u) := by
  refine ⟨forward_within hi (by simpa using hu), forward_within hu ?_⟩
  simpa using And.intro hi hj

theorem cell_within (n : ℕ) : Within 3 (cellCommand n) := by
  induction n with
  | zero =>
    exact split_within (by decide) (fun _ => trivial)
      ⟨move_within (by decide) (by decide) (by decide),
       discard_within (by decide), move_within (by decide) (by decide) (by decide)⟩
  | succ n ih =>
    exact split_within (by decide) (fun _ => trivial) ⟨discard_within (by decide), ih⟩

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomSeries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

private theorem build_within {R : ℕ} (hR : 3 ≤ R) (op : K → Cmd) (l : List K)
    (ho : ∀ a, Within R (op a)) : Within R (build op l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨⟨clone_within (by omega) (by omega) (by omega), ho a, (by omega : 0 < R)⟩, ih⟩

theorem series_within {R : ℕ} (hR : 3 ≤ R) (op : K → Cmd) (l : List K)
    (ho : ∀ a, Within R (op a)) : Within R (seriesCommand op l) :=
  ⟨move_within (by omega) (by omega) (by omega), (by omega : 0 < R),
   build_within hR op _ ho, discard_within (by omega)⟩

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

theorem underHeader_within {R : ℕ} (hR : 3 ≤ R) {op : Cmd} (h : Within R op) :
    Within R (underHeader op) :=
  split_within (by omega) (fun _ => trivial)
    ⟨move_within (by omega) (by omega) (by omega),h,
     move_within (by omega) (by omega) (by omega),(by omega : 0 < R)⟩

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntax
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric syntax and compiler sites for structured P192 programs

A look instruction stores its complete finite branch table. A site stores the
codes for the enclosing ties as well as the code for the current instruction.
The constructor rules below build these data directly from a program family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication

variable {A : Type} [Fintype A] (letter : A ↪ ℕ)

theorem file_pop (i : ℕ) : file letter (.pop i) = root [2,i] [] := by
  rw [file, Prog.sites.eq_def]; rfl

variable {X : Type} [Primcodable X]

theorem effective_pop {i : X → ℕ} (hi : Computable i) :
    Effective letter (fun x => .pop (i x)) := by
  simp only [Effective, file_pop]
  exact primrec_root.to_comp.comp (Computable.list_cons.comp (Computable.const 2)
    (Computable.list_cons.comp hi (Computable.const []))) (Computable.const [])

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMEffectiveCell
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable source-row selection and compilation of a literal movement bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM
open IntegerMultiplication IntegerMultiplication.Code LoomRegisters GeneratorSyntax

variable {X M K : Type} [Primcodable X] [Primcodable M] [Primcodable K]

theorem nodeFile_file (c : Cmd) :
    nodeFile (file ltr c) = file ltr (splitRoot 0 (fun _ => .pass) c) := by
  rw [splitRoot,← lookFile_file]
  change lookFile 0 _ = lookFile 0 _
  congr 1
  apply List.map_congr_left
  rintro (_ | (b | _ | _)) _
  all_goals simp [joinFile_file]

theorem computable_nodeFile : Computable nodeFile := by
  apply primrec_lookFile.to_comp.comp (Computable.const 0)
  apply computable_options_map Prog.options
  intro a _
  by_cases h : a = some Ltr.node
  · simp only [ite_eq_left h]
    exact primrec_joinFile.to_comp.comp
      (Computable.const (file ltr (.pop 0))) (Computable.id (α:=File))
  · simp only [ite_eq_right h]
    exact Computable.const _

theorem effective_cell {n : X → ℕ} (hn : Computable n) :
    Effective ltr (fun x => cellCommand (n x)) := by
  let step (xs : ℕ × File) := nodeFile (joinFile (file ltr (discard 0)) xs.2)
  have hs : Computable step := computable_nodeFile.comp
    (primrec_joinFile.to_comp.comp (Computable.const _) Computable.snd)
  have run := Computable.nat_rec hn (Computable.const (file ltr (cellCommand 0)))
    (hs.comp (Computable.snd (α:=X))).to₂
  apply run.of_eq
  intro x
  change Nat.rec _ (fun j acc => step (j,acc)) (n x) = file ltr (cellCommand (n x))
  induction n x with
  | zero => rfl
  | succ i ih =>
    simp only [step,ih,joinFile_file,nodeFile_file]
    rfl

theorem effective_underHeader {c : X → Cmd} (hc : Effective ltr c) :
    Effective ltr (fun x => underHeader (c x)) :=
  (computable_nodeFile.comp ((effective_const ltr (move 0 1 2)).join
    (hc.join (effective_const ltr ((move 1 0 2).join (pack 0)))))).of_eq
      (fun _ => nodeFile_file _)

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMEffectiveSeries
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective bank routing -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM
open IntegerMultiplication IntegerMultiplication.Code LoomRegisters GeneratorSyntax

variable {X M K : Type} [Primcodable X] [Primcodable M] [Primcodable K]

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

omit [Primcodable K] in
private theorem build_fold (p : K → Cmd) (l : List K) :
    build p l = l.foldr (fun a rest => ((clone 1 0 2).join ((p a).join (pack 0))).join rest) .pass := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [build,List.foldr_cons,ih]

theorem effective_series {p : X → K → Cmd} {l : X → List K}
    (hp : Effective ltr (fun v : X × K => p v.1 v.2)) (hl : Computable l) :
    Effective ltr (fun x => seriesCommand (p x) (l x)) := by
  let field := fun x k => (clone 1 0 2).join ((p x k).join (pack 0))
  have gen := effective_foldr_join_q684 ltr (l:=fun x => (l x).reverse) (p:=field)
    (z:=fun _ => .pass) (Primrec.list_reverse.to_comp.comp hl)
    ((effective_const ltr (clone 1 0 2)).join (hp.join (effective_const ltr (pack 0))))
    (effective_const ltr .pass)
  have b : Effective ltr (fun x => build (p x) (l x).reverse) :=
    gen.of_eq (fun x => congrArg (file ltr) (build_fold _ _).symm)
  exact (effective_const ltr (move 0 1 2)).join
    ((effective_const ltr (give 0 false)).join (b.join (effective_const ltr (discard 1))))

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomMap
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem map_within {R : ℕ} (hR : 3 ≤ R) {op : Cmd} (hop : Within R op) :
    Within R (mapCommand op) :=
  split_within (by omega) (fun _ => (by omega : 0 < R))
    ⟨hop, move_within (by omega) (by omega) (by omega), trivial,
      move_within (by omega) (by omega) (by omega), (by omega : 0 < R)⟩

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomZip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem zip_within : Within 4 zipCommand := by
  apply split_within (by decide)
  · exact fun _ => trivial
  refine ⟨move_within (by decide) (by decide) (by decide), ?_⟩
  apply split_within (by decide)
  · exact fun _ => split_within (by decide) (fun _ => (by decide : 0 < 4)) trivial
  · apply split_within (by decide)
    · exact fun _ => trivial
    exact ⟨move_within (by decide) (by decide) (by decide), (by decide : 0 < 4),
      move_within (by decide) (by decide) (by decide), trivial,
      move_within (by decide) (by decide) (by decide), (by decide : 0 < 4)⟩

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomBlend
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem blend_within : Within 4 blendCommand :=
  split_within (by decide) (fun _ => trivial) (split_within (by decide) (fun _ => trivial)
    ⟨move_within (by decide) (by decide) (by decide), (by decide : 0 < 4), trivial,
     move_within (by decide) (by decide) (by decide), (by decide : 0 < 4), zip_within⟩)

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

theorem scaffold_within (rank : ℕ) : Within 4 (scaffold rank) :=
  ⟨clone_within (by decide) (by decide) (by decide),
   RegisterSelect.within_mono (by decide : 3 ≤ 4) _ (cell_within _),
   map_within (by decide : 3 ≤ 4) ⟨discard_within (by decide), (by decide : 0 < 4)⟩,
   move_within (by decide) (by decide) (by decide), (by decide : 0 < 4)⟩

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (rowForest)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (blendInput)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (colForest)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (emptyRows)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomSyntax
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- A split quotes exactly the two leaf cases, the node case and the default branch. -/
theorem effective_split {i : X → ℕ} {leaf : X → Bool → Cmd} {node : X → Cmd}
    (hi : Computable i) (hl : ∀ b, Effective ltr (fun x => leaf x b)) (hn : Effective ltr node) :
    Effective ltr (fun x => splitRoot (i x) (leaf x) (node x)) := by
  unfold splitRoot
  apply effective_look ltr hi
  intro top
  apply (effective_pop ltr hi).join
  cases top with
  | none => exact effective_const ltr .pass
  | some t =>
    cases t with
    | node => exact hn
    | bit b => exact hl b
    | sep => exact effective_const ltr .pass

theorem effective_map {op : X → Cmd} (ho : Effective ltr op) :
    Effective ltr (fun x => mapCommand (op x)) :=
  (effective_split (Computable.const 0) (fun b => effective_const ltr (give 0 b))
    (ho.join (effective_const ltr ((move 0 1 2).join ((Prog.again 0).join ((move 1 0 2).join (pack 0))))))).tie

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (scaffold)
open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (eraseCell)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankReindex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective numeric row selections on occupied center blocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.LoomRegisters NearSquareRoot.CommonRegisters NearSquareRoot.Space
  NearSquareRoot.GeneratorSyntax

theorem effective_pad : Effective ltr (fun x : ℕ × ℕ => pad x.1 x.2) := by
  apply InterchangeROM.effective_series
  · apply effective_map
    apply InterchangeROM.effective_series
    · apply InterchangeROM.effective_cell
      exact (Primrec.nat_mod.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp .snd ((Primrec.snd.comp .fst).comp .fst)) (Primrec.snd.comp .fst))
        ((Primrec.fst.comp .fst).comp .fst)).to_comp
    · have hg : Primrec (fun x : (ℕ × ℕ) × ℕ => BatchRows.groups x.1.1 x.1.2) := by
        simpa only [BatchRows.groups,Nat.ceilDiv_eq_add_pred_div] using
          Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp
            (Primrec.fst.comp (.fst (α := ℕ × ℕ) (β := ℕ))) (Primrec.snd.comp .fst))
            (.const 1)) (Primrec.snd.comp .fst)
      exact (Primrec.list_range.comp hg).to_comp
  · exact (Primrec.list_range.comp Primrec.snd).to_comp

theorem pad_within (b W : ℕ) : Within 3 (pad b W) :=
  series_within (le_refl 3) _ _ fun _ => map_within (le_refl 3)
    (series_within (le_refl 3) _ _ fun _ => cell_within _)

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankOpen
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Opening a bank of flat center rows

Each numeric selector preserves the three shared rulers during its scan, then
carves the selected row. The first carved row supplies the prefix scaffold used
to discard padding during the inverse bank permutation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication Code Strip
open CommonRegisters GeneratorSyntax LoomRegisters Space InterchangeROMBankCarve

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (scaffold)

theorem effective_openBank : Effective ltr openBank := by
  apply Effective.join _ (effective_const _ _)
  apply InterchangeROM.effective_series
  · exact (InterchangeROM.effective_underHeader (InterchangeROM.effective_cell Computable.snd)).join
      (effective_const _ _)
  · exact Primrec.list_range.to_comp

theorem openBank_within : ∃ R, 4 ≤ R ∧ ∀ W, Within R (openBank W) := by
  obtain ⟨R,hR,hc⟩ := ((Filter.eventually_ge_atTop 4).and
    (RegisterSelect.within_eventually carveCommand)).exists
  refine ⟨R,hR,fun W => ⟨series_within (by omega) _ _ (fun i =>
    ⟨InterchangeROM.underHeader_within (by omega) (RegisterSelect.within_mono (by omega : 3 ≤ R)
      _ (cell_within i)),hc⟩), RegisterSelect.within_mono hR _ (scaffold_within 0)⟩⟩

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankPack
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Banking the raw center stream in physical register order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space
  GeneratorSyntax CommonRegisters LoomRegisters InterchangeROMBankCarve

theorem effective_bank : Effective ltr (fun x : ℕ × ℕ => bank x.1 x.2) :=
  ((effective_const ltr carveCommand).join effective_pad).join (effective_const ltr _)

theorem bank_within : ∃ R, 4 ≤ R ∧ ∀ b W, Within R (bank b W) := by
  obtain ⟨R,hR,hc,hf⟩ := ((Filter.eventually_ge_atTop 4).and
    ((RegisterSelect.within_eventually carveCommand).and
     (RegisterSelect.within_eventually flattenCommand))).exists
  exact ⟨R,hR,fun b W => ⟨⟨hc, RegisterSelect.within_mono (by omega : 3 ≤ R) _ (pad_within b W)⟩,
    map_within (by omega) hf⟩⟩

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankUnpad
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extracting the genuine digits from a padded bank

The supplied blank row scaffold transposes the bank to prefix-major order.
At each prefix the quotient and remainder select one cell for each genuine
digit, omitting all padding in the final group. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.LoomRegisters NearSquareRoot.CommonRegisters NearSquareRoot.Space NearSquareRoot.GeneratorSyntax

theorem unpadRow_within (b W : ℕ) : Within 3 (unpadRow b W) :=
  series_within (le_refl 3) _ _ (fun _ => ⟨cell_within _, cell_within _⟩)

theorem unpad_within (b W : ℕ) : Within 4 (unpad b W) :=
  ⟨blend_within, map_within (by decide)
    (RegisterSelect.within_mono (by decide : 3 ≤ 4) _ (unpadRow_within b W))⟩

theorem effective_unpad : Effective ltr (fun x : ℕ × ℕ => unpad x.1 x.2) := by
  apply (effective_const ltr blendCommand).join
  apply effective_map
  apply InterchangeROM.effective_series
  · exact (InterchangeROM.effective_cell (Primrec.nat_mod.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to_comp).join
      (InterchangeROM.effective_cell (Primrec.nat_div.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to_comp)
  · exact (Primrec.list_range.comp Primrec.fst).to_comp

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankWires
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The inverse bank and the effective time coefficients for both adapters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip Space
  GeneratorSyntax CommonRegisters LoomRegisters InterchangeROMBankCarve

theorem effective_unbank : Effective ltr (fun x : ℕ × ℕ => unbank x.1 x.2) := by
  have opened : Effective ltr (fun x : ℕ × ℕ => openBank x.2) := effective_openBank.comp Computable.snd
  exact (opened.join effective_unpad).join (effective_const ltr _)

theorem unbank_within : ∃ R, 4 ≤ R ∧ ∀ b W, Within R (unbank b W) := by
  obtain ⟨D,hD,hopen⟩ := openBank_within
  obtain ⟨R,hR,hf⟩ := ((Filter.eventually_ge_atTop D).and
    (RegisterSelect.within_eventually flattenCommand)).exists
  exact ⟨R,hD.trans hR,fun b W => ⟨⟨RegisterSelect.within_mono hR _ (hopen W),
    RegisterSelect.within_mono (hD.trans hR) _ (unpad_within b W)⟩,hf⟩⟩

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMColorBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_work _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed physical command for all finite color partitions

The routing input consists of Boolean source/destination mask pairs followed by
one copy of the source payload stream. The natural class numbers and the
expected destination occur only in the specification.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMColors

open IntegerMultiplication.Code Space

private theorem masks_count (r : Rows) (ks : List ℕ) :
    (Task.forest (send ∘ r.masks) ks).count ≤ 10 * (ks.length * r.volume) + 1 := by
  induction ks with
  | nil => simp [Task.forest, Tree.count]
  | cons k ks ih =>
    have h := mask_count r k
    simp only [Task.forest_cons, Function.comp_apply, Tree.count, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

/-- The mask bank and the live data/return stacks fit the same uniform bound
as the total scan time. -/
theorem batch_program : BoundedTask Batch.work Batch.work Batch.query (fun x => send x.answer) := by
  apply (BoundedTask.of_time batch_task).bound 1 15
  · simp
  · intro x
    have eq := (Task.forest_map send x.masks x.colors).symm.trans (Task.forest_send _)
    have bank := masks_count x.toRows x.colors
    change Task.forest (send ∘ x.masks) x.colors = _ at eq
    rw [eq] at bank
    simp only [Batch.query, Tree.count, Batch.work, Nat.add_mul, Nat.one_mul]
    have h : (send x.values).count ≤ x.volume := by change size x.values ≤ size x.values + size x.answer + 1; omega
    omega

end InterchangeROMColors

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRequestHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading and bounding the recursive interchange descriptor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom IntegerMultiplication.Staff

variable {I : Type} {b : ℕ}

theorem tail_lt (w : ℕ) {n : ℕ} (hn : 0 < n) : tail n w < n := Nat.mod_lt _ hn

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRequestBody
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A recursion step on the literal interchange request -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom NearSquareRoot.InterchangeFrame

variable {I X J : Type} {b n : ℕ} [NeZero b]

omit [NeZero b] in
theorem widthView_swap (P G B : Dims.Tape) {u v : ℕ} (eq : u = v)
    (z : SpanKey P G B (Block b u)) :
    (widthView P G B eq).cast (swapper _ _ _ z) = swapper _ _ _ ((widthView P G B eq).cast z) := by
  subst v
  rfl

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single finite-control kernel for splitting a recursive request header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFrame

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic IntegerMultiplication.Staff
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress

attribute [local fun_prop] Easy.append

attribute [local fun_prop] glue

/-- The encoded split uses the exact three P192 native request layouts. -/
theorem split_header (b n : ℕ) (a : Request b) :
    split ((tally b,tally n),header a.width a.before a.between a.after_) =
      (header 1 a.before (Request.headAfter n a ++ a.between) (Request.headAfter n a ++ a.after_),
       header (Request.tail n a.width) (a.before ++ Request.tailBefore n a)
         (a.between ++ Request.tailBefore n a) a.after_,
       header (Request.lanes n a.width) (a.before ++ [b])
         (InterchangeFrame.gap b 1 (Request.tail n a.width) a.between)
         (InterchangeFrame.post b (Request.tail n a.width) a.after_)) := by
  have remain : remaining ((tally b,tally n),header a.width a.before a.between a.after_) =
      tally (a.width-1) := by simp [remaining,header,cutLists,tally,List.drop_replicate]
  let x : Input := ((tally b,tally n),header a.width a.before a.between a.after_)
  have div : division x = (tally (Request.lanes n a.width),tally (Request.tail n a.width)) := by
    change quot (remaining x,tally n) = _
    rw [show remaining x = tally (a.width-1) from remain]
    apply quot_r
  have mid : middle x = shape (Rack (field b (Request.lanes n a.width)) n) := by
    change copies (tally n,(division x).1.map fun _ => tally b) = _
    rw [div,shape_field,copy_shape]
  have last : lastWord x = shape (field b (Request.tail n a.width)) := by
    change (division x).2.map (fun _ => tally b) = _
    rw [div,shape_field]
  change split x = _
  simp only [split, mid, last, div]
  dsimp only [x,header]
  simp [Request.headAfter,Request.tailBefore,InterchangeFrame.gap,InterchangeFrame.post,shape,field]

end InterchangeROMFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMExpose
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Leading and trailing endpoint requests for the parameter-uniform frame prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMExpose

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeFrame

variable (i : Input)

theorem header_tree :
    (leadRequest i).header = send (InterchangeROMFrame.split (template i)).1 ∧
    (tailRequest i).header = send (InterchangeROMFrame.split (template i)).2.1 ∧
    centerHeader i = (InterchangeROMFrame.split (template i)).2.2 := by
  rw [template, InterchangeROMFrame.split_header]
  simp [centerHeader,leadRequest,tailRequest,Request.header,InterchangeROMAddress.header,f,rem,pre,field]

private theorem transfer {X Y : Type} {s : Series X} {d : Series Y}
    (e : Adopt s d) (v : X → Tree) : stripe d (v ∘ e.cast.symm) = stripe s v :=
  (e.back.packet v).symm

theorem lead_payload : (leadRequest i).payload = i.req.payload :=
  (transfer (leadView i) (initial i)).trans ((home i).packet i.req.contents).symm

private theorem axis_reply {X : Type} {b j : ℕ} {P G B : Tape} {s : Series X}
    (e : Adopt s (stock b P G B j)) (changeKey : X → X)
    (holds : ∀ k, e.cast (changeKey k) = swapper _ _ _ (e.cast k)) (v : X → Tree) :
    stripe (stock b P G B j) ((v ∘ e.cast.symm) ∘ swapper _ _ _) = stripe s (v ∘ changeKey) := by
  rw [e.packet]
  apply congrArg (stripe s)
  funext k
  simp only [Function.comp_apply, ← holds, Equiv.symm_apply_apply]

theorem lead_reply : (Request.job i.b).reply (leadRequest i) =
    stripe (mesh i) (initial i ∘ leadMap i) :=
  axis_reply (leadView i) _ (leading_cast (ord i) i.b 1 (f i) (rem i) _ _ _) (initial i)

theorem tail_payload : (tailRequest i).payload = (Request.job i.b).reply (leadRequest i) :=
  (transfer (tailView i) (initial i ∘ leadMap i)).trans (lead_reply i).symm

theorem tail_reply : (Request.job i.b).reply (tailRequest i) = centerPayload i :=
  (axis_reply (tailView i) _ (trailing_cast (ord i) i.b 1 (f i) (rem i) _ _ _) (initial i ∘ leadMap i)).trans
    (transfer (centerView i) (initial i ∘ leadMap i ∘ tailMap i)).symm

theorem center_reply :
    stripe (centerRows i) (centerValues i ∘ swapper _ _ _) = (Request.job i.b).reply i.req := by
  change stripe _ _ = stripe _ _
  rw [(centerView i).packet,(home i).packet]
  apply congrArg (stripe _)
  funext k
  apply congrArg i.req.contents
  change (home i).cast (leadMap i (tailMap i ((centerView i).cast.symm
    (swapper _ _ _ ((centerView i).cast k))))) = swapper _ _ _ ((home i).cast k)
  rw [← center_cast (ord i) i.b 1 (f i) (rem i) _ _ _ k, Equiv.symm_apply_apply]
  have all := parent_cast (ord i) i.b 1 (f i) (rem i) i.req.before i.req.between i.req.after_ k
  let canon := Request.widthView (b:=i.b) i.req.before i.req.between i.req.after_ (width_split i).symm
  exact (congrArg canon.cast all).trans (Request.widthView_swap _ _ _ _ _)

theorem widths : (leadRequest i).width = 1 ∧ (tailRequest i).width < i.n :=
  ⟨rfl, Request.tail_lt _ i.slots⟩

theorem request_reply_count {b : ℕ} (r : Request b) : ((Request.job b).reply r).count = r.payload.count := by
  let sw : Equiv.Perm (SpanKey r.before r.between r.after_ (Block b r.width)) :=
    ⟨swapper _ _ _,swapper _ _ _,fun _ => rfl,fun _ => rfl⟩
  exact Controlled.stripe_count_perm r.rows sw r.contents

theorem data_counts :
    (leadRequest i).payload.count = i.req.payload.count ∧
    ((Request.job i.b).reply (leadRequest i)).count = i.req.payload.count ∧
    (tailRequest i).payload.count = i.req.payload.count ∧
    ((Request.job i.b).reply (tailRequest i)).count = i.req.payload.count ∧
    (centerPayload i).count = i.req.payload.count ∧
    (stripe (centerRows i) (centerValues i ∘ swapper _ _ _)).count = i.req.payload.count := by
  have a := congrArg Tree.count (lead_payload i)
  have b := (request_reply_count (leadRequest i)).trans a
  have c := (congrArg Tree.count (tail_payload i)).trans b
  have d := (request_reply_count (tailRequest i)).trans c
  have e := (congrArg Tree.count (tail_reply i).symm).trans d
  exact ⟨a,b,c,d,e,(congrArg Tree.count (center_reply i)).trans (request_reply_count i.req)⟩

theorem header_budget : ∃ e C : ℕ, ∀ i : Input,
    size (descriptor (leadRequest i)) + size (descriptor (tailRequest i)) + size (centerHeader i) ≤
      C * (size (template i) + 1) ^ e := by
  let x (i : Input) := size (template i)
  have radixBound : Dom x (fun i => size (tally i.b)) := by
    apply (Dom.base x).mono
    intro i
    dsimp only [x, template, size_prod]
    omega
  have splitBound : Dom x (fun i => size (InterchangeROMFrame.split (template i))) :=
    InterchangeROMFrame.split_poly.length.map template
  apply ((radixBound.add radixBound).add splitBound).mono
  intro i
  obtain ⟨h1,h2,h3⟩ := header_tree i
  have a := congrArg Tree.count h1
  have b := congrArg Tree.count h2
  let z := InterchangeROMFrame.split (template i)
  change (leadRequest i).header.count = size z.1 at a
  change (tailRequest i).header.count = size z.2.1 at b
  change centerHeader i = z.2.2 at h3
  change size (tally i.b) + (leadRequest i).header.count + 1 +
    (size (tally i.b) + (tailRequest i).header.count + 1) + size (centerHeader i) ≤
    size (tally i.b) + size (tally i.b) + (size z.1 + (size z.2.1 + size z.2.2 + 1) + 1)
  rw [a,b,h3]
  omega

theorem endpoint_cardinalities :
    (line i.b (leadRequest i).width).count ≤ i.b ^ i.n ∧
    (line i.b (tailRequest i).width).count ≤ i.b ^ i.n := by
  have ⟨lead,trail⟩ := widths i
  rw [lineSize,lineSize,lead]
  have hb : 0 < i.b := (by decide : 0 < 2).trans_le i.radix
  exact ⟨Nat.pow_le_pow_right hb i.slots,Nat.pow_le_pow_right hb trail.le⟩

end InterchangeROMExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeaf
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stable class routing for a variable-radix leaf interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeaf

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic NearSquareRoot.InterchangeAddress
  NearSquareRoot.InterchangeROMAddress

theorem masks_eq {b : ℕ} (a : Request b) (p) : (batch a).masks (label p) = masks a p := by
  simp only [InterchangeROMColors.Rows.masks,InterchangeROMColors.taggedMask,batch,rows,
    masks,color,label,Series.tab,List.map_map,Function.comp_def,Nat.pair_eq_pair,Fin.val_eq_val,and_comm]

theorem bank_eq {b : ℕ} (a : Request b) :
    ((batch a).colors.map (batch a).masks) = (ranks _).tab (masks a) := by
  change ((ranks _).tab label).map _ = _
  rw [Series.map_tab]
  exact congrArg ((ranks _).tab) (funext fun p => masks_eq a p)

end InterchangeROMLeaf

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCartesian
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cartesian products of encoded streams

To build a row, replicate the prefix record using a unary ruler read from the
local table, then zip it with the table. To build the entire stream, use the
same procedure to attach a private copy of the table to every prefix. All
replications, zips and list traversals use the P192 stack commands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Cartesian

open IntegerMultiplication.Code

variable {X Y : Type*} [Codec X] [Codec Y]

omit [Codec X] [Codec Y] in
private theorem zipConstantLeft (x : X) (l : List Y) :
    (List.replicate l.length x).zip l = l.map fun y => (x,y) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [List.replicate_succ, ih]

/-- Form one row of pairs with a common left-hand record. -/
theorem broadcastLeft :
    Computes (fun s : X × List Y => (s.2.length + 1) * size s.1 + size s.2)
      (fun s => s.2.map fun y => (s.1,y)) := by
  let copies (s : X × List Y) := List.replicate s.2.length s.1
  have prep : Easy (fun s : X × List Y => ((ruler s.2,s.1),s.2)) := by fun_prop
  have dup := (generate.on (fun s : X × List Y => (ruler s.2,s.1))).left
    (fun s => send s.2)
  simp only [ruler_length] at dup
  have alg := (Task.compose prep dup).compose <| zip_spec.on
    (fun s : X × List Y => ⟨(copies s,s.2), by simp [copies]⟩)
  simpa only [copies, zipConstantLeft] using (alg.bound 6 (b' := fun s =>
    (s.2.length + 1) * size s.1 + size s.2) (fun s => by
      change size s + (s.2.length+1)*size s.1 + size (copies s,s.2) + 1 ≤ _
      simp only [copies, size_prod, sizeReplicate, Nat.add_mul, Nat.mul_add,
        Nat.mul_one, Nat.one_mul]
      have hlen := Nat.le_mul_of_pos_right s.2.length (size_pos s.1)
      omega))

/-- The command also accepts empty streams and charges their initial scan. -/
theorem cartesianAll :
    Computes (fun s : List X × List Y =>
      size s.1 * (s.2.length+1) + size s.2 * (s.1.length+1))
      (fun s => s.1.flatMap fun x => s.2.map fun y => (x,y)) := by
  let rows (s : List X × List Y) := s.1.map fun x => (x,s.2)
  let outputs (s : List X × List Y) := s.1.map fun x => s.2.map fun y => (x,y)
  have run := broadcastRight.compose ((broadcastLeft (X := X) (Y := Y)).mapping.on rows)
  have flat := (Easy.flatten (X := X × Y)).on outputs
  simp only [rows, List.map_map, Function.comp_def] at run
  apply (run.compose flat).bound 5
  intro s
  have h := cartesian_row_budget s.1 s.2
  change size s.1 + (s.1.length + 1) * size s.2 +
    (size (rows s) + costSum _ (rows s)) + size (outputs s) + 1 ≤ _
  have hinput : size s.1 ≤ size s.1 * (s.2.length+1) := Nat.le_mul_of_pos_right _ (by omega)
  change size (rows s) + costSum _ (rows s) + size (outputs s) ≤ _ at h
  rw [Nat.mul_comm (s.1.length+1) (size s.2)]
  omega

end Cartesian

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the leaf mask queries in lexicographic rank order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasksBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeSpace NearSquareRoot.Space NearSquareRoot.InterchangeROMLeaf

private theorem polynomialPairs : Poly rankPairs := by
  have cart := Cartesian.cartesianAll (X:=Tally) (Y:=Tally)
  have cc := Poly.of_bound cart (show Dom size _ from by
    refine ⟨2,2,fun s => ?_⟩
    have x : size s.1 ≤ size s+1 := by simp only [size_prod]; omega
    have y : size s.2 ≤ size s+1 := by simp only [size_prod]; omega
    have xl : s.1.length+1 ≤ size s+1 := (duration s.1).trans_le x
    have yl : s.2.length+1 ≤ size s+1 := (duration s.2).trans_le y
    have a := Nat.mul_le_mul x yl
    have b := Nat.mul_le_mul y xl
    change size s.1*(s.2.length+1) + size s.2*(s.1.length+1) ≤ _
    rw [sq]; omega)
  exact (Iter.poly_line.pair Iter.poly_line).compose cc

private theorem rows_eq (h : Header) :
    ((rankPairs h.2.1).map (fun z => (z,h))).map both = queries h := by
  unfold queries ranks
  rw [Series.grouped]
  simp only [rankPairs,Iter.lineup,List.ofFn_eq_map,Series.natural,Series.tab,Series.fixed,
    List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def,both]

private theorem scaled {I : Type} {fuel t : I → ℕ} {p q : I → Tree}
    (cmd : Task t p q) (C : ℕ) (ht : ∀ i, t i ≤ C*fuel i) :
    Sized (fun i => (fuel i:ℝ)+1) p q := by
  apply (Sized.natural cmd).adapts (fun i => by simp) (C+1)
  intro i
  have x : t i + 1 ≤ (C+1)*(fuel i+1) := by
    have := ht i
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  exact_mod_cast x

/-- Only the rank dimension enters the polynomial. The other four tallies
contribute their serialized size once per generated descriptor. -/
theorem prepare : ∃ k, BoundedTask (cost k) (cost k) send (fun h => send (queries h)) := by
  have ds : Dom List.length (fun d : Tally => size d) :=
    ⟨1,2,fun d => by simp [size_tally]⟩
  obtain ⟨t,dt,run⟩ := polynomialPairs
  obtain ⟨k,C,cap⟩ := (((dt.add polynomialPairs.length).add (Dom.const size 1)).sub ds)
  let fuel := cost k
  let budget (h : Header) : ℝ := (fuel h:ℝ)+1
  have one (h : Header) : 1 ≤ budget h := by simp [budget]
  have hdr (h : Header) : size h ≤ fuel h := by
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _))
  have small : Volume budget (send (X:=Header)) := by
    refine ⟨1,fun h => ?_⟩
    change (size h:ℝ) ≤ ((1:ℕ):ℝ)*budget h
    simp only [Nat.cast_one,one_mul,budget]
    exact_mod_cast (hdr h).trans (Nat.le_succ _)
  have introPair := Carries.func one small (fun h : Header => (h.2.1,h)) (by fun_prop)
  have left := (run.on (fun h : Header => h.2.1)).left (fun h => send h)
  have ty (h : Header) : t h.2.1 + size (rankPairs h.2.1) + 1 ≤ C*(h.2.1.length+1)^k := cap _
  have top : Carries budget send (fun h : Header => send (rankPairs h.2.1,h)) := by
    apply introPair.sequence (scaled left C (fun h => ?_))
    exact (Nat.le_add_right _ _ |>.trans (Nat.le_succ _) |>.trans (ty h)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have broadcast := Cartesian.broadcastRight.on (fun h : Header => (rankPairs h.2.1,h))
  have dup := top.sequence (scaled broadcast C (fun h => by
    let v := rankPairs h.2.1
    have n : v.length + 1 ≤ size v := duration v
    have x : size v ≤ C*(h.2.1.length+1)^k := by have := ty h; dsimp only [v]; omega
    change size v + (v.length+1)*size h ≤ C*((h.2.1.length+1)^k*(size h+1))
    rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add x (Nat.mul_le_mul_right _ (n.trans x)) |>.trans (Nat.add_comm ..).le))
  have arrange : Easy (List.map both) := Easy.mapping (show Easy both from by unfold both; fun_prop)
  have bank := carries_bounded (dup.chain (Carries.func one dup.out (List.map both) arrange))
  have ce (h : Header) : ⌈budget h⌉₊ = fuel h+1 := by
    change ⌈(fuel h:ℝ)+1⌉₊ = fuel h+1
    rw [← Nat.cast_add_one,Nat.ceil_natCast]
  have fit h : ⌈budget h⌉₊+1 ≤ 2*(fuel h+1) := by rw [ce]; omega
  exact ⟨k,(bank.bound 2 2 fit fit).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun h => congrArg send (rows_eq h))⟩

end InterchangeROMLeafMasksBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksShape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the unary loop bounds of a leaf interchange from its shape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasksShape

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic NearSquareRoot.InterchangeAddress
  NearSquareRoot.Space NearSquareRoot.InterchangeSpace

theorem prepare {I : Type} (b : I → ℕ) (x : (i : I) → Request (b i))
    (hb : ∀ i, 2 ≤ b i) (valid : ∀ i, Request.Admissible (x i)) :
    BoundedTask (fun i => cost (x i)) (fun i => cost (x i))
      (fun i => .fork (send (tally (b i))) (x i).header) (fun i => send (rulers (x i))) :=
  prepare_solid b x hb fun i =>
    ⟨fun j hj => (valid i j (by simp [hj])).1,
     fun j hj => (valid i j (by simp [hj])).1,
     fun j hj => (valid i j (by simp [hj])).1⟩

end InterchangeROMLeafMasksShape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksSingle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnFinite _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One variable leaf class in native rectangular row order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasks

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Bits IntegerMultiplication.Carry

private theorem joint_mask {A : Type} (h : Series A) (u : Fin h.count) (x : A) :
    SpectralRuns.mask h u false true false x = decide (h.index x = u) := by
  by_cases t : h.index x < u
  · simp [SpectralRuns.mask,t,t.ne]
  · by_cases e : h.index x = u <;> simp [SpectralRuns.mask,t,e]

variable {I : Type} {P H G B : I → Type} (p : (i : I) → Series (P i))
    (h : (i : I) → Series (H i)) (g : (i : I) → Series (G i)) (b : (i : I) → Series (B i))
    (pp : ∀ i, 0 < (p i).count) (ph : ∀ i, 0 < (h i).count)
    (pg : ∀ i, 0 < (g i).count) (pb : ∀ i, 0 < (b i).count)
    (u v : (i : I) → Fin (h i).count)

include pp ph pg pb in
/-- The ranks and all five counts are read from the input. One P192 command
forms the early and late comparison runs, duplicates whole runs over the
spectators, and takes their pointwise conjunction. -/
theorem single : Task (fun i => (rows p h g b i).count) (fun i => send
    (query (p i).count (h i).count (g i).count (b i).count (u i).val (v i).val))
    (fun i => send ((rows p h g b i).tab fun x =>
      decide ((h i).index x.2.1 = u i ∧ (h i).index x.2.2.2.1 = v i))) := by
  let N i := (p i).count * ((h i).count * ((g i).count * ((h i).count * (b i).count)))
  let sh i := query (p i).count (h i).count (g i).count (b i).count (u i).val (v i).val
  let w i := (N i:ℝ)
  let tail i := (g i).cart ((h i).cart (b i))
  have ds (i : I) : 0 < (h i).count * (b i).count := Nat.mul_pos (ph i) (pb i)
  have gs (i : I) : 0 < (tail i).count := by simpa only [tail,Series.count_cart] using Nat.mul_pos (pg i) (ds i)
  have a (i : I) : 0 < (h i).count * (tail i).count := Nat.mul_pos (ph i) (gs i)
  have aa (i : I) : (h i).count * (tail i).count ≤ N i := by
    simpa only [tail,Series.count_cart] using Nat.le_mul_of_pos_left ((h i).count * ((g i).count*((h i).count*(b i).count))) (pp i)
  have gg (i : I) : (tail i).count ≤ N i :=
    (Nat.le_mul_of_pos_left _ (ph i)).trans (aa i)
  have bb (i : I) : (h i).count * (b i).count ≤ N i := (Nat.le_mul_of_pos_left _ (pg i)).trans (by simpa only [tail,Series.count_cart] using gg i)
  have positive (i : I) : 1 ≤ w i := by
    dsimp only [w]
    exact_mod_cast (show 1 ≤ N i from Nat.mul_pos (pp i) (Nat.mul_pos (ph i) (Nat.mul_pos (pg i) (ds i))))
  have vol : Volume w (send ∘ sh) := by
    refine ⟨28, fun i => ?_⟩
    have c₁ : (p i).count ≤ N i := Nat.le_mul_of_pos_right _ (Nat.mul_pos (ph i) (Nat.mul_pos (pg i) (ds i)))
    have c₂ : (h i).count ≤ N i := (Nat.le_mul_of_pos_right _ (pb i)).trans (bb i)
    have c₃ : (g i).count ≤ N i := (Nat.le_mul_of_pos_right _ (ds i)).trans (by simpa only [tail,Series.count_cart] using gg i)
    have c₄ : (b i).count ≤ N i := (Nat.le_mul_of_pos_left _ (ph i)).trans (bb i)
    have c₅ := gg i
    simp only [tail,Series.count_cart] at c₅
    have Npos := c₁.trans' (pp i)
    have ru := (u i).isLt
    have rv := (v i).isLt
    have vv : size (sh i) ≤ 28*N i := by
      simp only [sh,query,head,size_prod,size_tally,tally_length]
      omega
    change ((size (sh i)):ℝ) ≤ 28*w i
    dsimp only [w]
    exact_mod_cast vv
  have pick {X : Type} [Codec X] (f : Query → X) (easy : Easy f) :=
    Carries.func (y:=sh) positive vol f easy
  have chart (f : Query → Tally) (hf : Easy f) : Easy (fun z => born (f z).length) := hf.compose easy_chart
  have rank₁ := pick early ((chart (fun q => q.2.1) (by fun_prop)).pair
    ((chart (fun q => q.1.2.1) (by fun_prop)).pair (chart (fun q => q.1.2.2.2.2) (by fun_prop))))
  have rank₂ := pick late ((chart (fun q => q.2.2) (by fun_prop)).pair
    ((chart (fun q => q.1.2.1) (by fun_prop)).pair (chart (fun q => q.1.2.2.2.1) (by fun_prop))))
  have ea : Carries w (send ∘ sh)
      (fun i => stripe ((h i).cart (tail i)) fun x => send (decide ((h i).index x.1 = u i))) := by
    apply rank₁.chain
    simpa only [early,sh,query,head,tally_length,Function.comp_def,tail,Series.count_cart,joint_mask] using
      (SpectralRuns.fibre_stripe h tail gs u false true false).larger
        (show ∀ i, (((h i).count * (tail i).count : ℕ):ℝ) ≤ w i from fun i => by dsimp only [w]; exact_mod_cast aa i)
  have la : Carries w (send ∘ sh)
      (fun i => stripe ((h i).cart (b i)) fun x => send (decide ((h i).index x.1 = v i))) := by
    apply rank₂.chain
    simpa only [late,sh,query,head,tally_length,Function.comp_def,joint_mask] using
      (SpectralRuns.fibre_stripe h b pb v false true false).larger
        (show ∀ i, (((h i).count * (b i).count : ℕ):ℝ) ≤ w i from fun i => by dsimp only [w]; exact_mod_cast bb i)
  have hp := pick (fun q => q.1.1) (by fun_prop)
  have hh := pick (fun q => q.1.2.1) (by fun_prop)
  have hg := pick (fun q => q.1.2.2.1) (by fun_prop)
  let emit {A C : I → Type} (s : (i:I) → Series (A i)) (t : (i:I) → Series (C i))
      (f : (i:I) → C i → Bool) (ps : ∀ i, 0 < (s i).count) (pt : ∀ i, 0 < (t i).count)
      (count : Carries w (send ∘ sh) (fun i => send (tally (s i).count)))
      (body : Carries w (send ∘ sh) (fun i => stripe (t i) fun x => send (f i x)))
      (fits : ∀ i, (s i).count * (t i).count ≤ N i) :=
    SpectralTile.repeatFlat s t (fun i x => send (f i x)) ps pt 1 (fun _ _ => le_rfl) (count.twice body)
      (fun i => by dsimp only [w]; exact_mod_cast fits i)
  have left := emit p (fun i => (h i).cart (tail i)) (fun i x => decide ((h i).index x.1 = u i))
    pp (fun i => by simpa only [Series.count_cart] using a i) hp ea (fun i => by simp only [Series.count_cart,tail,N]; rfl)
  let lateEq i (a : G i × H i × B i) := decide ((h i).index a.2.1 = v i)
  have inner := emit g (fun i => (h i).cart (b i)) (fun i x => decide ((h i).index x.1 = v i))
    pg (fun i => by simpa only [Series.count_cart] using ds i) hg la (fun i => by simpa only [tail,Series.count_cart] using gg i)
  have mid := emit h tail lateEq ph gs hh inner aa
  have right := emit p (fun i => (h i).cart (tail i)) (fun i x => lateEq i x.2) pp (fun i => by simpa only [Series.count_cart] using a i) hp mid (fun i => by simp only [Series.count_cart,tail,N]; rfl)
  let rs := rows p h g b
  let lhs (i : I) (x : P i × H i × G i × H i × B i) := decide ((h i).index x.2.1 = u i)
  let rhs (i : I) (x : P i × H i × G i × H i × B i) := decide ((h i).index x.2.2.2.1 = v i)
  have pair := coalesce rs (fun i x => send (lhs i x)) (fun i x => send (rhs i x)) left right
  let digits i := (rs i).tab (fun x => (lhs i x,rhs i x))
  change Carries w (send ∘ sh) (fun i => stripe (rs i) fun x => send (lhs i x,rhs i x)) at pair
  simp_rw [stripe_eq'] at pair
  have run := pair.chain (Carries.func (y:=digits) positive pair.out
    (List.map (fun z : Bool × Bool => z.1 && z.2)) (Easy.finite _).mapping)
  obtain ⟨_,steps,cmd,K,bound⟩ := run.runs
  apply (cmd.bound K (fun i => ?_)).conform (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
  · have hb' := bound i
    dsimp only [w] at hb'
    have z : steps i + 1 ≤ K * N i := by exact_mod_cast hb'
    simpa only [rows,Series.count_cart,N] using z.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  · simp only [digits,Function.comp_def,Series.map_tab,rs,lhs,rhs]
    apply congrArg send
    apply congrArg ((rows p h g b i).tab)
    funext x
    by_cases x₁ : (h i).index x.2.1 = u i <;> by_cases x₂ : (h i).index x.2.2.2.1 = v i <;> simp [x₁,x₂]

end InterchangeROMLeafMasks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksNative
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling all leaf masks in physical request order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasks

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom IntegerMultiplication.Adic
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress
  NearSquareRoot.InterchangeROMLeafMasksShape

namespace Instance

private theorem posParts (s : Instance) :
    0 < (layout s.req.before).count ∧ 0 < s.D ∧ 0 < (layout s.req.between).count ∧
      0 < (layout s.req.after_).count := by
  have ok := s.property.2
  refine ⟨?_,?_,?_,?_⟩
  · rw [Dims.space]; exact wide _ (fun j hj => (ok j (by simp [hj])).1)
  · rw [D,lineSize]; exact Nat.pow_pos ((by decide : 0 < 2).trans_le s.property.1)
  · rw [Dims.space]; exact wide _ (fun j hj => (ok j (by simp [hj])).1)
  · rw [Dims.space]; exact wide _ (fun j hj => (ok j (by simp [hj])).1)

theorem size_rulers (i : Instance) : size (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers i.req) + 1 ≤ 20 * i.N := by
  obtain ⟨pp,pd,pg,pb⟩ := posParts i
  let P := (layout i.req.before).count
  let d := i.D
  let g := (layout i.req.between).count
  let b := (layout i.req.after_).count
  let tail := g*(d*b)
  have hdb : 0 < d*b := Nat.mul_pos pd pb
  have ht : 0 < tail := Nat.mul_pos pg hdb
  have le₁ : d*tail ≤ P*(d*tail) := Nat.le_mul_of_pos_left _ pp
  have le₂ : tail ≤ P*(d*tail) := (Nat.le_mul_of_pos_left _ pd).trans le₁
  have le₃ : d*b ≤ tail := Nat.le_mul_of_pos_left _ pg
  have le₄ : b ≤ P*(d*tail) := ((Nat.le_mul_of_pos_left _ pd).trans le₃).trans le₂
  have le₅ : d ≤ P*(d*tail) := ((Nat.le_mul_of_pos_right _ pb).trans le₃).trans le₂
  have le₆ : g ≤ P*(d*tail) := (Nat.le_mul_of_pos_right _ hdb).trans le₂
  have le₇ : P ≤ P*(d*tail) := Nat.le_mul_of_pos_right _ (Nat.mul_pos pd ht)
  change size (tally P,tally d,tally g,tally b,tally tail)+1 ≤ 20*i.N
  rw [show i.N = P*(d*tail) by change ((layout i.req.before).cart ((line i.radix i.req.width).cart ((layout i.req.between).cart ((line i.radix i.req.width).cart (layout i.req.after_))))).count = _; simp only [Series.count_cart]; rfl]
  simp only [size_prod,size_tally,tally_length]
  omega

private theorem runOne :
    Task (fun j : Sigma Rank => j.1.N) (fun j => send (desc j.1 j.2))
      (fun j => send (coords j.1 j.2)) :=
  single (fun j : Sigma Rank => layout j.1.req.before) (fun j => line j.1.radix j.1.req.width)
    (fun j => layout j.1.req.between) (fun j => layout j.1.req.after_)
    (fun j => (posParts j.1).1) (fun j => (posParts j.1).2.1)
    (fun j => (posParts j.1).2.2.1) (fun j => (posParts j.1).2.2.2)
    (fun j => j.2.1) (fun j => j.2.2)

private theorem sum_le {A : Type} (ls : List A) (f : A → ℕ) (k : ℕ) (h : ∀ x ∈ ls, f x ≤ k) :
    costSum f ls ≤ ls.length * k := by
  apply (costSum_le (u:=fun _ => k) h).trans
  simp [costSum]

private theorem descSize (i : Instance) (u : Rank i) : size (i.desc u) ≤ 65*i.N := by
  have h := i.size_rulers
  have du : 2*i.D ≤ size (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers i.req) := by
    simp only [InterchangeROMLeafMasksShape.rulers,size_prod,size_tally,tally_length,D,radix]
    omega
  have hu := u.1.isLt
  have hv := u.2.isLt
  change size (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers i.req) + (size (tally u.1.val) + size (tally u.2.val) + 1) + 1 ≤ _
  rw [size_tally,size_tally,tally_length,tally_length]
  omega

private theorem forest_tab {A B : Type} [Codec B] (s : Series A) (f : A → B) :
    Task.forest (fun x => send (f x)) s.explore = send (s.tab f) := by
  rw [← Task.forest_map,Task.forest_send]
  rfl

theorem materialize :
    Space.BoundedTask (fun i : Instance => (i.D+1)^2 * i.N) (fun i => (i.D+1)^2 * i.N)
      (fun i => send i.descs) (fun i => send ((InterchangeROMLeaf.batch i.req).colors.map
        (InterchangeROMLeaf.batch i.req).masks)) := by
  let J := Sigma Rank
  let tag (j : J) := send (desc j.1 j.2)
  let mask (j : J) := send (coords j.1 j.2)
  let t (j : J) := j.1.N
  let faces (i : Instance) (u : Rank i) : J × J := (⟨i,u⟩,⟨i,u.swap⟩)
  let list (i : Instance) := (InterchangeROMLeaf.ranks i.D).tab (faces i)
  have len i : (list i).length = i.D^2 := by simp [list,InterchangeROMLeaf.ranks,pow_two]
  have score i : costSum (pairPrice tag t) (list i) ≤ (list i).length*(67*i.N) := by
    apply sum_le
    intro x hx
    obtain ⟨u,rfl⟩ := (Series.elements ..).mp hx
    change size (i.desc u)+i.N+i.N ≤ _
    have := descSize i u
    omega
  have mem i : costSum (fun x => (pairDesc tag x).count) (list i) ≤ (list i).length*(130*i.N+1) := by
    apply sum_le
    intro x hx
    obtain ⟨u,rfl⟩ := (Series.elements ..).mp hx
    change size (i.desc u) + size (i.desc u.swap) + 1 ≤ _
    have := descSize i u
    have := descSize i u.swap
    omega
  have src i : Task.forest (pairDesc tag) (list i) = send i.descs := by
    simp only [list,Series.tab,Task.forest_map]
    exact forest_tab (InterchangeROMLeaf.ranks i.D) (fun p => (i.desc p,i.desc p.swap))
  have dst i : Task.forest (pairMasks mask) (list i) =
      send ((InterchangeROMLeaf.batch i.req).colors.map (InterchangeROMLeaf.batch i.req).masks) := by
    rw [InterchangeROMLeaf.bank_eq]
    simp only [list,Series.tab,Task.forest_map]
    exact forest_tab (InterchangeROMLeaf.ranks i.D) (InterchangeROMLeaf.masks i.req)
  have pay (i : Instance) : (197*i.N+2)*i.D^2+1 ≤ 199*((i.D+1)^2*i.N+1) := by
    have pN : 0 < i.N := by
      have := size_pos (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers i.req)
      have := size_rulers i
      omega
    nlinarith [Nat.mul_le_mul_right (i.D^2) pN,
      Nat.mul_le_mul_right i.N (Nat.pow_le_pow_left (Nat.le_succ i.D) 2)]
  have ready := (bank_task tag mask t runOne).on list
  have run := Space.BoundedTask.of_time ready
  apply (run.conform (fun _ => rfl) (fun _ => rfl) src dst).bound 200 400
  · intro i
    have a := score i
    have d := mem i
    rw [len] at a d
    change bankPrice tag t (list i) + 1 ≤ _
    rw [bankPrice,Task.forest_count,len]
    rw [Nat.mul_comm (i.D^2)] at a d
    nlinarith [pay i]
  · intro i
    have a := score i
    have d := mem i
    rw [len] at a d
    change (Task.forest (pairDesc tag) (list i)).count + bankPrice tag t (list i) + 1 ≤ _
    rw [bankPrice,Task.forest_count,len]
    nlinarith [pay i,Nat.mul_le_mul_right (i.D^2) (show 1 ≤ i.N from by have := size_rulers i; omega)]

end Instance
end InterchangeROMLeafMasks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed leaf mask-bank compiler on mixed-radix request headers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasks.Instance
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMLeafMasksShape

/-- The same command parses every radix and every leaf header, enumerates
all ordered pairs of ranks, and writes the complete bank of native masks. -/
theorem bank : ∃ k : ℕ, Space.BoundedTask (work k) (work k)
    (fun i => Tree.fork (send (tally i.radix)) i.req.header)
    (fun i => send ((InterchangeROMLeaf.batch i.req).colors.map (InterchangeROMLeaf.batch i.req).masks)) := by
  have sh := InterchangeROMLeafMasksShape.prepare Instance.radix Instance.req
    (fun i => i.property.1) (fun i => i.property.2)
  obtain ⟨k,build⟩ := InterchangeROMLeafMasksBank.prepare
  let c (i : Instance) := InterchangeROMLeafMasksBank.cost k (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers i.req)
  have mid : Space.BoundedTask c c (fun i => send (_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers i.req)) (fun i => send i.descs) := by
    apply (build.on (fun i : Instance => _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers i.req)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    intro i
    let out (d : ℕ) := send ((InterchangeROMLeaf.ranks d).tab (fun z =>
      ((_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers i.req,tally z.1.val,tally z.2.val),(_root_.OAI.Computability.NearSquareRoot.InterchangeROMLeafMasksShape.rulers i.req,tally z.2.val,tally z.1.val))))
    change out (tally i.D).length = out i.D
    exact congrArg out (tally_length _)
  let T (i : Instance) := (i.D+1)^(k+2)*i.N
  have b₁ (i : Instance) : i.N ≤ T i :=
    Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
  have b₂ (i : Instance) : (i.D+1)^2*i.N ≤ T i :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have b₃ (i : Instance) : c i ≤ 20*T i := by
    have b := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < i.D+1)
      (by omega : k ≤ k+2)) (size_rulers i)
    simpa only [c,InterchangeROMLeafMasksBank.cost,InterchangeROMLeafMasksShape.rulers,tally_length,
      T,Nat.mul_left_comm,Nat.mul_assoc,D] using b
  refine ⟨k+2,((sh.compose mid).compose materialize).bound 23 23 ?_ ?_⟩
  · intro i
    change i.N + (size (descriptor i.req)+1)^2 + c i + (i.D+1)^2*i.N+1 ≤
      23*(T i + (size (descriptor i.req)+1)^2+1)
    have := b₁ i
    have := b₂ i
    have := b₃ i
    omega
  · intro i
    change max (max (i.N + (size (descriptor i.req)+1)^2) (c i)) ((i.D+1)^2*i.N)+1 ≤
      23*(T i + (size (descriptor i.req)+1)^2+1)
    have := b₁ i
    have := b₂ i
    have := b₃ i
    omega

end InterchangeROMLeafMasks.Instance

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common physical leaf command for all radix and width parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeaf

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom InterchangeAddress InterchangeROMLeafMasks InterchangeROMLeafMasksShape

theorem reply_size {b : ℕ} (q : Request b) : ((Request.job b).reply q).count = (payload q).count := by
  let sw := swapper (T:=IntegerMultiplication.Adic.Block b q.width) q.before q.between q.after_
  let e : Equiv.Perm _ := ⟨sw,sw,fun _ => rfl,fun _ => rfl⟩
  exact Controlled.stripe_count_perm q.rows e q.contents

theorem rows_le_size {b : ℕ} (q : Request b) : q.rows.count ≤ (payload q).count := by
  unfold payload
  rw [stripe_simple,Series.count,Task.forest_count]
  omega

/-- The same program accepts every legal shape and radix. Its only
superlinear dependence is on the small field's cardinality, with an
additive descriptor cost independent of the sizes of individual records. -/
theorem universal_leaf : ∃ k : ℕ, Task
    (fun i : Instance => (i.D+1)^k * ((payload i.req).count+1) + (size (descriptor i.req)+1)^2)
    (fun i => leafQuery i.req) (fun i => (Request.job i.radix).reply i.req) := by
  obtain ⟨k,mask⟩ := Instance.bank
  have scan := mask.forget.left (fun i : Instance => payload i.req)
  have route := InterchangeROMColors.batch_program.forget.on (fun i : Instance => batch i.req)
  have actual : Task (fun i : Instance => (batch i.req).work)
      (fun i => Tree.fork (send ((batch i.req).colors.map (batch i.req).masks)) (payload i.req))
      (fun i => (Request.job i.radix).reply i.req) := by
    apply route.conform (fun _ => rfl) (fun i => ?_) (fun i => permuted _)
    exact congrArg (Tree.fork _) (original _)
  refine ⟨k+2,(scan.compose actual).bound 6 (fun i => ?_)⟩
  have total : (batch i.req).colors.length = i.D*i.D := by
    simp [batch,ranks,Instance.D]
  have volume : (batch i.req).volume = (payload i.req).count + (payload i.req).count + 1 := by
    change (send (batch i.req).values).count + (send (batch i.req).answer).count + 1 = _
    rw [original,permuted,reply_size]
    rfl
  have one : 0 < i.D + 1 := by omega
  have small := Nat.pow_le_pow_right one (by omega : k ≤ k+2)
  have pair := Nat.pow_le_pow_right one (by omega : 2 ≤ k+2)
  have N := rows_le_size i.req
  have l := Nat.mul_le_mul small (by dsimp only [Instance.N]; omega : i.N ≤ (payload i.req).count+1)
  have factor : i.D * i.D + 1 ≤ (i.D+1)^(k+2) := (by nlinarith : i.D*i.D+1 ≤ (i.D+1)^2).trans pair
  have banks := Nat.mul_le_mul_right (2*((payload i.req).count+1)) factor
  simp only [Instance.work,InterchangeROMColors.Batch.work,total,volume]
  nlinarith

end InterchangeROMLeaf

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local time for the shared interchange front end -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code

namespace Scale
variable {I : Type} (s : Scale I)

variable {s}

theorem Cost.mono {t u : I → ℕ} (h : s.Cost t) (le : ∀ i, u i ≤ t i) : s.Cost u := by
  obtain ⟨a,z,ha,hz,h⟩ := h
  exact ⟨a,z,ha,hz,fun i => (le i).trans (h i)⟩

theorem Cost.add {t u : I → ℕ} (h : s.Cost t) (g : s.Cost u) :
    s.Cost (fun i => t i + u i) := by
  obtain ⟨a,z,ha,hz,h⟩ := h; obtain ⟨a',z',ha',hz',g⟩ := g
  refine ⟨_,_,ha.add ha',hz.add hz',fun i => ?_⟩
  dsimp
  rw [Nat.add_mul]
  have ht := h i; have hu := g i
  omega

theorem Cost.compact {t : I → ℕ} (h : Dom s.header t) : s.Cost t :=
  ⟨fun _ => 0,t,Dom.const _ 0,h,by simp⟩

theorem Cost.scan : s.Cost s.payload :=
  ⟨fun _ => 1,fun _ => 0,Dom.const _ 1,Dom.const _ 0,by simp⟩

theorem Cost.extract {t : I → ℕ} (h : s.Cost t) :
    ∃ d C : ℕ, ∀ i, t i ≤ C * ((s.endpoint i+1)^d*(s.payload i+1)+(s.header i+1)^d) := by
  obtain ⟨a,z,⟨u,A,ua⟩,⟨v,Z,vz⟩,cost⟩ := h
  refine ⟨u+v,A+Z,fun i => (cost i).trans ?_⟩
  have h₁ := (ua i).trans (Dom.upper (by omega : u ≤ u+v) A (s.endpoint i))
  have h₂ := (vz i).trans (Dom.upper (by omega : v ≤ u+v) Z (s.header i))
  calc
    _ ≤ A*(s.endpoint i+1)^(u+v)*(s.payload i+1) + Z*(s.header i+1)^(u+v) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h₁) h₂
    _ ≤ _ := by simp only [Nat.add_mul,Nat.mul_add]; ring_nf; omega

theorem Run.compose {p q r : I → Tree} (a : s.Run p q) (b : s.Run q r) : s.Run p r := by
  obtain ⟨t,ht,f⟩ := a; obtain ⟨u,hu,g⟩ := b
  exact ⟨_,ht.add hu,f.compose g⟩

theorem Run.left {p q : I → Tree} (a : s.Run p q) (r : I → Tree) :
    s.Run (fun i => Tree.fork (p i) (r i)) (fun i => Tree.fork (q i) (r i)) := by
  obtain ⟨t,ht,f⟩ := a
  exact ⟨t,ht,f.left r⟩

theorem Run.right {p q : I → Tree} (a : s.Run p q) (r : I → Tree)
    (size : s.Cost (fun i => (r i).count)) :
    s.Run (fun i => Tree.fork (r i) (p i)) (fun i => Tree.fork (r i) (q i)) := by
  obtain ⟨t,ht,f⟩ := a
  exact ⟨_,size.add ht,f.right r⟩

theorem Run.easy {A B : Type} [Codec A] [Codec B] {f : A → B} (p : I → A)
    (code : Easy f) (size : s.Cost (fun i => size (p i))) :
    s.Run (fun i => send (p i)) (fun i => send (f (p i))) :=
  ⟨_,size,code.on p⟩

theorem Run.poly {A B : Type} [Codec A] [Codec B] {f : A → B} (p : I → A)
    (code : Poly f) (size : Dom s.header (fun i => size (p i))) :
    s.Run (fun i => send (p i)) (fun i => send (f (p i))) := by
  obtain ⟨t,ht,run⟩ := code
  exact ⟨_,Cost.compact ((ht.map p).sub size),run.on p⟩

theorem Run.extract {p q : I → Tree} (a : s.Run p q) :
    ∃ d, Task (fun i => (s.endpoint i+1)^d*(s.payload i+1)+(s.header i+1)^d) p q := by
  obtain ⟨t,ht,run⟩ := a
  obtain ⟨d,C,hh⟩ := ht.extract
  refine ⟨d,run.bound (C+1) (fun i => ?_)⟩
  let W := (s.endpoint i+1)^d*(s.payload i+1)+(s.header i+1)^d
  change t i+1 ≤ (C+1)*(W+1)
  have le : t i ≤ C*W := hh i
  nlinarith

end Scale
end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontBranch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A physical Boolean branch shared by all recursive front-end instances -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code

namespace Scale
variable {I J : Type} (s : Scale I)

theorem work_cost (d : ℕ) : s.Cost (s.work d) :=
  ⟨_,_,((Dom.base _).add (Dom.const _ 1)).pow d,((Dom.base _).add (Dom.const _ 1)).pow d,fun _ => le_rfl⟩

theorem work_le {d e : ℕ} (h : d ≤ e) (i : I) : s.work d i ≤ s.work e i := by
  unfold work
  gcongr <;> omega

variable {s}

theorem Run.on {p q : I → Tree} (h : s.Run p q) (map : J → I) :
    (s.on map).Run (p ∘ map) (q ∘ map) := by
  obtain ⟨t,⟨a,z,ha,hz,h⟩,task⟩ := h
  exact ⟨_,⟨_,_,ha.map map,hz.map map,fun i => h (map i)⟩,task.on map⟩

private theorem branch_task (w : I → ℕ) (p q : I → Tree) (test : I → Prop) [DecidablePred test]
    (off : Task (fun z : {i // ¬ test i} => w z.val) (fun z => p z.val) (fun z => q z.val))
    (on_ : Task (fun z : {i // test i} => w z.val) (fun z => p z.val) (fun z => q z.val)) :
    Task w (fun i => .fork (.atom (decide (test i))) (p i)) q := by
  obtain ⟨c,C,hc⟩ := off; obtain ⟨d,D,hd⟩ := on_
  refine ⟨Space.decodeBit c d,max C D+8,fun i env deck => ?_⟩
  have chosen : Fits env (bif decide (test i) then d else c) (pile 0 (p i) deck)
      (pile 0 (q i) deck) (max C D*(w i+1)) := by
    by_cases b : test i
    · simpa only [decide_eq_true b,Bool.cond_true] using
        (hd ⟨i,b⟩ env deck).mono (Nat.mul_le_mul_right _ (le_max_right C D))
    · simpa only [decide_eq_false b,Bool.cond_false] using
        (hc ⟨i,b⟩ env deck).mono (Nat.mul_le_mul_right _ (le_max_left C D))
  exact (fits_pair (c:=fun _ => .pass) (fits_bit (c:=fun b => bif b then d else c) (d:=.pass)
    (b:=decide (test i)) chosen)).mono (by simp only [Nat.add_mul,Nat.mul_add]; omega)

/-- Both programs may be established on their corresponding subtype. The
machine tests the leading Boolean exactly once and enters the chosen arm. -/
theorem Run.branch (p q : I → Tree) (test : I → Prop) [DecidablePred test]
    (off : (s.on (fun z : {i // ¬ test i} => z.val)).Run (fun z => p z.val) (fun z => q z.val))
    (on_ : (s.on (fun z : {i // test i} => z.val)).Run (fun z => p z.val) (fun z => q z.val)) :
    s.Run (fun i => .fork (.atom (decide (test i))) (p i)) q := by
  obtain ⟨c,hc⟩ := off.extract
  obtain ⟨d,hd⟩ := on_.extract
  exact ⟨_,s.work_cost (max c d),branch_task _ p q test
    (hc.mono fun z => s.work_le (le_max_left c d) z.val)
    (hd.mono fun z => s.work_le (le_max_right c d) z.val)⟩

end Scale
end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontPrepare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two endpoint leaf calls in the shared physical prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress
  InterchangeROMLeafMasks

theorem frames_poly : Poly frames := by
  unfold frames
  fun_prop

private theorem count_fork {I : Type} {s : Scale I} {u v : I → Tree}
    (a : s.Cost fun i => (u i).count) (b : s.Cost fun i => (v i).count) :
    s.Cost (fun i => ((u i).fork (v i)).count) :=
  (a.add b).add (Scale.Cost.compact (Dom.const _ 1))

theorem leaf {I : Type} {s : Scale I} (q : I → Instance)
    (card : ∀ i, (q i).D ≤ s.endpoint i)
    (head : Dom s.header (fun i => size (InterchangeROMLeafMasksShape.descriptor (q i).req)))
    (data : ∀ i, (InterchangeROMLeaf.payload (q i).req).count ≤ s.payload i) :
    s.Run (fun i => InterchangeROMLeaf.leafQuery (q i).req)
      (fun i => (Request.job (q i).radix).reply (q i).req) := by
  obtain ⟨k,run⟩ := InterchangeROMLeaf.universal_leaf
  refine ⟨_,?_,run.on q⟩
  refine ⟨_,_,((Dom.base s.endpoint).add (Dom.const _ 1)).pow k,
    (head.add (Dom.const _ 1)).pow 2,fun i => ?_⟩
  dsimp only
  gcongr
  · exact card i
  · exact data i

namespace Internal
open InterchangeROMExpose

private theorem compact : Dom scale.header (fun i =>
    size (InterchangeROMLeafMasksShape.descriptor (lead i).req) +
    size (InterchangeROMLeafMasksShape.descriptor (tail i).req) + size (centerHeader i)) :=
  header_budget

/-- Run the leading and trailing interchanges using the common leaf
program. The remaining center header is parked by the prelude_ and returned
together with the rearranged stream, ready for the generated stage. -/
theorem prepare : scale.Run internalQuery
    (fun i => Tree.fork (send (centerHeader i)) (centerPayload i)) := by
  have first : scale.Run internalQuery (fun i => Tree.fork (send (template i)) i.req.payload) := by
    apply Scale.Run.easy (f:=fun t : InterchangeROMFrame.Spec × Header × Tree => ((t.1,t.2.1),t.2.2))
      encoded (by fun_prop)
    apply ((Scale.Cost.compact (Dom.base scale.header)).add
      (Scale.Cost.scan (s:=scale))).add (Scale.Cost.compact (Dom.const _ 1)) |>.mono
    intro i
    simp only [encoded,scale,template,size_prod]
    have eq : size i.req.payload = i.req.payload.count := rfl
    omega
  have prog := (Scale.Run.poly (s:=scale) template frames_poly (Dom.base _)).left
    (fun i => i.req.payload)
  have formed := first.compose prog
  have hf : Dom scale.header (fun i => size (frames (template i))) :=
    (frames_poly.length.map template)
  have wires := Scale.Run.easy (s:=scale) (fun i => (frames (template i),i.req.payload))
    (show Easy wire from by unfold wire; fun_prop)
    (count_fork (Scale.Cost.compact hf) (Scale.Cost.scan (s:=scale)))
  have next := formed.compose wires
  have hfst : Dom scale.header (fun i => size (InterchangeROMLeafMasksShape.descriptor (lead i).req)) :=
    compact.mono (by intro i; omega)
  have hsnd : Dom scale.header (fun i => size (InterchangeROMLeafMasksShape.descriptor (tail i).req)) :=
    compact.mono (by intro i; omega)
  have hc : Dom scale.header (fun i => size (centerHeader i)) := compact.mono (by intro i; omega)
  have f := leaf (s:=scale) lead (fun i => (endpoint_cardinalities i).1) hfst
    (fun i => (data_counts i).1.le)
  have t := leaf (s:=scale) tail (fun i => (endpoint_cardinalities i).2) hsnd
    (fun i => (data_counts i).2.2.1.le)
  let meta2 (i : _root_.OAI.Computability.NearSquareRoot.InterchangeROMExpose.Input) := Tree.fork (send (tally i.b)) (tailRequest i).header
  have complete := (f.right meta2 (Scale.Cost.compact hsnd)).compose
    (show scale.Run (fun i => Tree.fork (meta2 i) ((Request.job i.b).reply (leadRequest i)))
        (fun i => centerPayload i) from by
      have a (i : _root_.OAI.Computability.NearSquareRoot.InterchangeROMExpose.Input) : InterchangeROMLeaf.leafQuery (tail i).req =
          Tree.fork (meta2 i) ((Request.job i.b).reply (leadRequest i)) :=
        congrArg (Tree.fork (meta2 i)) (tail_payload i)
      simpa only [funext a,show (fun i => (Request.job (tail i).radix).reply (tail i).req) =
        centerPayload from funext tail_reply] using t)
  apply next.compose
  have routed := complete.right (fun i => send (centerHeader i)) (Scale.Cost.compact hc)
  convert routed using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  obtain ⟨hl,ht,hc⟩ := header_tree i
  simp only [wire,frames,meta2, InterchangeROMLeaf.leafQuery]
  change (Tree.fork (send _) (.fork (.fork _ (send _)) (.fork (.fork _ (send _)) i.req.payload))) = _
  rw [← hl,← ht,← hc,← lead_payload i]
  rfl

end Internal
end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMPrelude
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed physical prelude_ for every interchange template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Adic NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress

namespace Input

private theorem encoded_cost : scale.Cost (fun i => size i.encoded) := by
  apply ((Scale.Cost.compact (Dom.base scale.header)).add
    (Scale.Cost.scan (s:=scale))).add (Scale.Cost.compact (Dom.const _ 1)) |>.mono
  intro i
  simp only [encoded,scale,template,size_prod]
  have eq : size i.req.payload = i.req.payload.count := rfl
  omega

private theorem flagged {X : Type} {s : Scale X} {q r : X → Tree} (bit : Bool) (h : s.Run q r) :
    s.Run q (fun i => .fork (.atom bit) (r i)) :=
  h.compose ⟨_,Scale.Cost.compact (Dom.const _ 0),Task.supply _ _⟩

private theorem small :
    (scale.on (fun z : {i // ¬stage i} => z.val)).Run (fun z => z.val.query) (fun z => z.val.result) := by
  let J := {i // ¬stage i}
  let get (z : J) := z.val
  let q (z : J) : InterchangeROMLeafMasks.Instance := ⟨⟨z.val.b,z.val.req⟩,z.val.radix,z.val.valid⟩
  have unzip : scale.Run query (fun i => InterchangeROMLeaf.leafQuery i.req) := by
    exact Scale.Run.easy encoded (show Easy (fun a : InterchangeROMFrame.Spec × Header × Tree =>
      ((a.1.1,a.2.1),a.2.2)) from by fun_prop) encoded_cost
  have cap (z : J) : (q z).D ≤ (scale.on get).endpoint z := by
    change (line z.val.b z.val.req.width).count ≤ z.val.b^z.val.n
    rw [lineSize]
    exact Nat.pow_le_pow_right (by have := z.val.radix; omega) (Nat.le_of_not_gt z.property)
  have tags : Dom (scale.on get).header (fun z => size
      (InterchangeROMLeafMasksShape.descriptor (q z).req)) := by
    apply (Dom.base _).mono
    intro z
    change size (tally z.val.b,(z.val.template).2) ≤ size z.val.template
    simp only [template,size_prod]
    omega
  have code := flagged false ((unzip.on get).compose (leaf q cap tags fun _ => le_rfl))
  convert code using 1 <;> first | rfl | skip
  funext z
  simp [result,z.property,q]

private theorem large :
    (scale.on (fun z : {i // stage i} => z.val)).Run (fun z => z.val.query) (fun z => z.val.result) := by
  have code := flagged true (Internal.prepare.on (fun z : {i // stage i} => z.val.inside z.property))
  convert code using 1 <;> first | rfl | skip
  funext z
  simp [result,z.property]

private theorem tag_easy : Easy tag :=
  ((show Easy (fun q : InterchangeROMFrame.Spec × Header × Tree => (q.1,q.2.1)) from
    by fun_prop).compose InterchangeROMFrame.internal_easy).pair easy_id

/-- A single physical program handles both branches for every radix,
template width, spectator shape and stream of arbitrarily sized records. -/
theorem prelude_ : ∃ d, Task (scale.work d) query result := by
  have dispatch := Scale.Run.branch query result stage small large
  have test : scale.Run query (fun i => .fork (.atom (decide i.stage)) i.query) := by
    have code := Scale.Run.easy encoded tag_easy encoded_cost
    convert code using 1 <;> first | rfl | skip
    funext i
    change Tree.fork (.atom (decide i.stage)) i.query =
      Tree.fork (.atom (InterchangeROMFrame.internal i.template)) i.query
    rw [template,InterchangeROMFrame.internal_header]
    rfl
  exact (test.compose dispatch).extract

end Input
end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontBound
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform clock for the native interchange prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMFrame
  NearSquareRoot.InterchangeROMRecursion

/-- The fixed hardware is chosen on the mixed domain of all radices, lane
counts, and request streams. -/
theorem exists_core : Nonempty Core := by
  obtain ⟨d,code⟩ := Input.prelude_
  obtain ⟨E,sz⟩ := code.sizeBound
  obtain ⟨c,C,run⟩ := code
  obtain ⟨R,pos,bounded⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and (RegisterSelect.within_eventually c)).exists
  exact ⟨⟨c,R,d,max C E,pos,bounded,
    fun i env deck => (run i env deck).mono (Nat.mul_le_mul_right _ (le_max_left ..)),
    fun i => (sz i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right ..)) _)⟩⟩

end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulers
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The emitted wiring for the physical row split and merge

The original center header is retained across the grouped stage. Its grouped
version goes to the cubic stage. Each endpoint regenerates its unary rulers
from the center header and the finite template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter.Wire

open IntegerMultiplication IntegerMultiplication.Code KernelEffectiveFamily GeneratorSyntax
  CommonRegisters InterchangeROM Space Filter

private theorem effective_prefix {A : Type} [Primcodable A] (rulers : Cmd) {W b n : A → ℕ}
    (w : Computable W) (h : Computable b) (v : Computable n) :
    Effective ltr (fun a => prefixCmd (W a) (b a) (n a) rulers) := by
  have p0 : Effective ltr (fun x => Task.prepare 0 (send (tally (n x)))) := PhysicalWalshCompile.effective_tally_prepare.comp v
  have p1 : Effective ltr (fun x => Task.prepare 0 (send (tally (b x)))) := PhysicalWalshCompile.effective_tally_prepare.comp h
  have p2 : Effective ltr (fun x => Task.prepare 0 (send (tally (W x)))) := PhysicalWalshCompile.effective_tally_prepare.comp w
  have p := p0.join (p1.join (effective_const ltr (pack 0)))
  have t := p.join (p2.join (effective_const ltr (pack 0)))
  exact (effective_const ltr dup_easy.choose).join
    (effective_left ((t.join (effective_const _ (pack 0))).join (effective_const _ rulers)))

theorem effective_bank {A : Type} [Primcodable A] (rulers : Cmd) {W b n : A → ℕ} {split : A → Cmd}
    (w : Computable W) (h : Computable b) (v : Computable n) (s : Effective ltr split) :
    Effective ltr (fun a => bank (W a) (b a) (n a) rulers (split a)) :=
  ((effective_prefix rulers w h v).join (effective_const _ enter_easy.choose)).join
    (effective_right (effective_right s))

theorem effective_unbank {A : Type} [Primcodable A] (rulers : Cmd) {W b n : A → ℕ} {merge : A → Cmd}
    (w : Computable W) (h : Computable b) (v : Computable n) (s : Effective ltr merge) :
    Effective ltr (fun a => unbank (W a) (b a) (n a) rulers (merge a)) :=
  ((effective_prefix rulers w h v).join (effective_const _ leave_easy.choose)).join (effective_right s)

/-- One register cutoff suffices as the three loop parameters increase. -/
theorem registers (rulers : Cmd) : ∀ᶠ R : ℕ in atTop, ∀ W b n split merge,
    Within R split → Within R merge → Within R (bank W b n rulers split) ∧ Within R (unbank W b n rulers merge) := by
  filter_upwards [eventually_ge_atTop 3,RegisterSelect.within_eventually rulers,
    RegisterSelect.within_eventually dup_easy.choose,RegisterSelect.within_eventually enter_easy.choose,
    RegisterSelect.within_eventually leave_easy.choose] with R hr hd hc he hl W b n split merge hs hm
  have core : Within R (prefixCmd W b n rulers) :=
    ⟨hc,within_left (by omega)
      ⟨⟨(RegisterWitness.prepare_within _).mpr (by omega),(show 0 < R by omega)⟩,hd⟩⟩
  exact ⟨⟨⟨core,he⟩,within_right hr (within_right hr hs)⟩,⟨⟨core,hl⟩,within_right hr hm⟩⟩

end InterchangeROMOuter.Wire

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named entry and return commands for the native grouped center -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1500000

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  CommonRegisters GeneratorSyntax InterchangeROMExpose InterchangeROMRecursion InterchangeAddress Space

attribute [local irreducible] InterchangeROMBank.bank InterchangeROMBank.unbank
  InterchangeROMBankRulers.command Wire.bank Wire.unbank

theorem effective_entry {A : Type} [Primcodable A] {W b n : A → ℕ}
    (w : Computable W) (h : Computable b) (v : Computable n) :
    Effective ltr (fun x => entry (W x) (b x) (n x)) := by
  let pair (x:A) := (b x,W x)
  have base : Computable pair := h.pair w
  have use := Computable.comp (f:=fun u : ℕ × ℕ => file ltr (InterchangeROMBank.bank u.1 u.2)) InterchangeROMBank.effective_bank base
  unfold entry
  exact Wire.effective_bank (split:=fun x => InterchangeROMBank.bank (b x) (W x)) InterchangeROMBankRulers.command w h v
    use

theorem effective_leave {A : Type} [Primcodable A] {W b n : A → ℕ}
    (w : Computable W) (h : Computable b) (v : Computable n) :
    Effective ltr (fun x => leave (W x) (b x) (n x)) := by
  let pair (x:A) := (b x,W x)
  have base : Computable pair := h.pair w
  have use := Computable.comp (f:=fun u : ℕ × ℕ => file ltr (InterchangeROMBank.unbank u.1 u.2)) InterchangeROMBank.effective_unbank base
  unfold leave
  exact Wire.effective_unbank (merge:=fun x => InterchangeROMBank.unbank (b x) (W x)) InterchangeROMBankRulers.command w h v
    use

theorem wire_registers : ∃ R, ∀ W b n, Within R (entry W b n) ∧ Within R (leave W b n) := by
  obtain ⟨A,_,ha⟩ := InterchangeROMBank.bank_within
  obtain ⟨B,_,hb⟩ := InterchangeROMBank.unbank_within
  obtain ⟨R,hA,hB,hh⟩ := ((Filter.eventually_ge_atTop A).and
    ((Filter.eventually_ge_atTop B).and (Wire.registers InterchangeROMBankRulers.command))).exists
  exact ⟨R,fun W b n => hh W b n _ _ (RegisterSelect.within_mono hA _ (ha b W))
    (RegisterSelect.within_mono hB _ (hb b W))⟩

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two generated bank adapters of the selected template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  CommonRegisters GeneratorSyntax Interchange InterchangeAddress InterchangeAddress.Request
  InterchangeROMExpose InterchangeROMRepair InterchangeROMRecursion InterchangeSpectralFibre

private theorem sizes : Computable rows ∧ Computable slots := by
  have m := (Template.Data.primrec_header 2).to_comp
  have a := (Template.Data.primrec_header 3).to_comp
  exact ⟨Primrec.nat_mul.to_comp.comp (Template.Data.primrec_header 4).to_comp
    (Raw.primrec_rowCount.to_comp.comp m), Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp a m) a⟩

theorem effective_templateEnter : Effective ltr templateEnter :=
  effective_entry sizes.1 (Template.Data.primrec_header 1).to_comp sizes.2

theorem effective_templateLeave : Effective ltr templateLeave :=
  effective_leave sizes.1 (Template.Data.primrec_header 1).to_comp sizes.2

theorem template_registers : ∃ R, ∀ x, Within R (templateEnter x) ∧ Within R (templateLeave x) := by
  obtain ⟨R,h⟩ := wire_registers
  exact ⟨R,fun x => h _ _ _⟩

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMUniform
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The uniform physical interchange codes

One finite-register compiler accepts the exponent index and a lower bound
on the radix. It emits the complete recursive program, including the
selected finite-field tables and both physical changes of row layout.
The binary specialization acts on ordinary records at every width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFamily

open InterchangeROMOuter

theorem exists_native_family_q684_oai : Nonempty NativeFamily := by
  obtain ⟨F⟩ := InterchangeROMFront.exists_core
  obtain ⟨kb,kc,ku,components⟩ := native_components_q684 F
  obtain ⟨R,regs⟩ := template_registers
  exact NativeFamily.ofComponents_q684 F templateEnter templateLeave effective_templateEnter
    effective_templateLeave R R (fun x => (regs x).1) (fun x => (regs x).2) kb kc ku components

end InterchangeROMFamily

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.InterchangeROMFamily.exists_native_family_q684_oai := @OAI.Computability.NearSquareRoot.InterchangeROMFamily.exists_native_family_q684_oai
