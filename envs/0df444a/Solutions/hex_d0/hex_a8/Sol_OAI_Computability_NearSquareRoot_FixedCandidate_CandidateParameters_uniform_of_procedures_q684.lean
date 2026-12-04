-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.uniform_of_procedures_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:03:25.672489+00:00
-- url     : https://prove2.me/submissions/bb42c8d4-00a6-4097-b8a4-319608e5a5b8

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
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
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
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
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
import Mathlib.Data.Nat.Digits.Defs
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
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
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
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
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
import Mathlib.Order.Interval.Finset.Nat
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
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004
import Definitions.hex_0e.hex_dc.Def_OAIQ684N026
import Theorems.hex_6c.hex_a3.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_ArenaFiles_digits_q684
import Theorems.hex_32.hex_8c.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_arenaFiles_of_rows_q684
import Theorems.hex_a4.hex_d4.Thm_OAI_Computability_NearSquareRoot_Generator_Staged_arenaPrograms_effective_q684
import Theorems.hex_82.hex_9e.Thm_OAI_Computability_NearSquareRoot_Generator_Staged_comparisons_q684
import Theorems.hex_d9.hex_ae.Thm_OAI_Computability_NearSquareRoot_GeneratorInputRun_Programs_uniformMultiplicationSpec_q684
import Theorems.hex_f2.hex_27.Thm_OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_primrec_dimensions_q684

section
-- module Solutions.OAIQ684N.IntegerMultiplication_TMProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Prog
variable {A : Type}

variable {j : ℕ → ℕ} (hj : Function.Injective j)

include hj in
theorem paint_at (r w : Reg A) (i : ℕ) : paint j r w (j i) = r i := by
  unfold paint
  split
  · next h => exact congrArg r (hj (Classical.choose_spec h)).symm
  · simp_all

theorem paint_else (r w : Reg A) (i : ℕ) (h : ∀ l, i ≠ j l) :
    paint j r w i = w i := by
  unfold paint
  split
  · next p => obtain ⟨l,e⟩ := p; exact ((h l) e).elim
  · rfl

include hj
private theorem paint_update (r w : Reg A) (i) (x : List A) :
    paint j (Function.update r i x) w = Function.update (paint j r w) (j i) x := by
  funext l
  by_cases hl : ∃ n, l=j n
  · obtain ⟨n,rfl⟩ := hl
    by_cases heq : n=i
    · subst n; rw [paint_at hj, Function.update_self, Function.update_self]
    · rw [paint_at hj, Function.update_of_ne heq, Function.update_of_ne (hj.ne heq), paint_at hj]
  · have h : ∀ n, l ≠ j n := by simpa using hl
    rw [paint_else _ w _ h, Function.update_of_ne (h i), paint_else _ w _ h]

theorem Run.rename {Γ : Scope A} {c r n s} (h : Run Γ c r n s) (w : Reg A) :
    Run (Γ.map (Prog.rename j)) (Prog.rename j c) (paint j r w) n (paint j s w) := by
  induction h with
  | pass => exact .pass
  | @push G i x b =>
    rw [paint_update hj, Prog.rename]
    rw [← paint_at hj b w i]
    exact .push
  | @pop G i b =>
    rw [paint_update hj, Prog.rename, ← paint_at hj b w i]
    exact .pop
  | @look G i c b n' b' h ih =>
    dsimp [Prog.rename]
    rw [← paint_at hj b w i] at ih
    exact .look ih
  | join _ _ ih jh => exact .join ih jh
  | tie _ ih =>
    exact .tie ih
  | @again G i c b n' b' e _ ih =>
    rw [List.map_drop] at ih
    exact .again (by rw [List.getElem?_map, e]; rfl) ih

end Prog

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Repeat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code.Task
variable {X : Type*}

-- Simpler iterator (no parking takes a single boolean constructor tag).
theorem iterate {a b : X → ℕ} {p f : X → Tree} (g : X → Option X)
    (h : Task a p fun x => match g x with
      | none => .fork (.atom false) (f x)
      | some y => .fork (.atom true) (p y))
    (hg : ∀ x y, g x=some y → f y=f x)
    (ht : ∀ x, a x + 1 + (g x).elim 0 b ≤ b x) : Task b p f := by
  apply loop (a := a) (fun x => match g x with
    | none => Event.done
    | some y => .jump y)
  · refine (h.compose (b' := fun _ => 0) ?_).mono ?_
    ·
      let d (x : X) := (g x).isSome
      let w (x : X) := match g x with
        | none => f x
        | some y => p y
      let v (x : X) := match g x with
        | none => Tree.fork (.atom false) (f x)
        | some y => (.fork (.atom true) (.fork (.atom false) (p y)):Tree)
      have hu : Task (fun _ => 0) (fun x => .fork (.atom (d x)) (w x)) v := by
        apply Task.control d
        · have e := Task.tag false (fun x : {x // d x=false} => w x)
          refine e.conform (by simp) (by simp) fun ⟨x,a⟩ => ?_
          cases y : g x <;> simp [d,w,v,y] at a ⊢
        · have e₁ := Task.tag false (fun x : {x // d x=true} => w x)
          have e₂ := Task.tag true (fun x : {x // d x=true} => Tree.fork (.atom false) (w x))
          refine (e₁.compose e₂).conform (by simp) (by simp) fun ⟨x,a⟩ => ?_
          cases y : g x <;> simp [d,w,v,y] at a ⊢
      refine hu.conform (by simp) (fun x => ?_) (fun x => ?_) <;> cases he : g x <;> simp [Event.signal,d,w,v,he]
    simp
  · intro x; cases e : g x <;> simp_all [Event.sound]; exact hg _ _ e
  · intro x; specialize ht x; cases e : g x <;> simp_all [Event.more]

end Code.Task

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_Asymptotic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The exponent in the uniform multiplication bound

Here `T n` is a single worst-case step count. Constants and length thresholds
may depend on the accuracy requested for the exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter
open scoped Topology

theorem tendsto_logScale : Tendsto logScale atTop atTop :=
  tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSqrtRescale
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying a physically prepared scale to an address-ordered array

The length scan over the input array determines the number of copies of the
scale word. Their order matches the left operand of the pointwise product
command. The original input-width ruler is retained for the readout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code DigitPacking

private theorem arrayBudget {n : ℕ} (hn : 2 ≤ n) :
    (capacity n+1)*(addressBits n+1) ≤ 193*n := by
  obtain ⟨_, upper⟩ := packed_volume hn
  have hk : 0 < addressBits n := by
    have := width_pos hn
    have := width_le_twice_addressBits hn
    omega
  have hN : 0 < capacity n := Nat.two_pow_pos _
  have h1 := Nat.le_mul_of_pos_left (addressBits n) hN
  have h2 := Nat.le_mul_of_pos_right (capacity n) hk
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- The pass clock is bounded by the input width times the logarithm of its
address width, including rounding to the next power of two. -/
theorem squareRootPass_clock {n : ℕ} (hn : 2 ≤ n) :
    (capacity n + 1) * GridTask.recordCost (addressBits n) ≤
      193 * n * (Nat.clog 2 (addressBits n + 1) + 1) := by
  unfold GridTask.recordCost
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (arrayBudget hn)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conversion of the separated physical clocks to an input-length bound -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open Filter DigitPacking

/-- The pointwise/sqrt command has only logarithmic overhead in address width. -/
theorem productClock_asymptotic {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, (productClock n : ℝ) ≤ K*n*logScale n^γ := by
  let d := 1 + (Real.log 2)⁻¹
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨K,hK,hB⟩ := eventually_integerBudget_le (C := 193*(d+1)) (P := 0)
    (by positivity) (by positivity) (ρ := 0) (by positivity) hγ 1 0
  refine ⟨K,hK,?_⟩
  filter_upwards [hB, eventually_ge_atTop (2:ℕ)] with n he hn
  apply le_trans _ he
  let k := addressBits n
  have hlog := clog_le_logScale (n := k+1) (by omega)
  have hcl : (Nat.clog 2 (k+1) : ℝ) ≤ d * logScale (k+1) := by
    exact (show ((Nat.clog 2 (k+1):ℕ):ℝ) ≤ (max 1 (Nat.clog 2 (k+1)) : ℕ) by exact_mod_cast le_max_right ..).trans hlog
  have hs : logScale (k+1) ≤ 1 + Real.log (2+(k:ℝ)) := by
    unfold logScale
    apply add_le_add_right
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have one : 1 ≤ 1 + Real.log (2+(k:ℝ)) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2+(k:ℝ) by exact_mod_cast (show 1 ≤ 2+k by omega))
    linarith
  have logBound : (Nat.clog 2 (k+1):ℝ)+1 ≤ (d+1)*(1+Real.log (2+(k:ℝ))) := by
    linarith [mul_le_mul_of_nonneg_left hs hd.le]
  have budget : (productClock n : ℝ) ≤ 193*(n:ℝ)*((Nat.clog 2 (k+1):ℝ)+1) := by
    exact_mod_cast FixedPoint.squareRootPass_clock hn
  have vol : (n:ℝ) ≤ (capacity n:ℝ)*k := by exact_mod_cast (packed_volume hn).1
  calc
    _ ≤ 193*((capacity n : ℝ)*k)*((d+1)*(1+Real.log (2+k))) := budget.trans (by gcongr)
    _ = _ := by simp [integerBudget,k] <;> ring

/-- Once the routing and transform clocks have the requested exponent, the
remaining multiplication commands preserve it. -/
theorem Clocks.eventually_total (c : Clocks) {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ clock ∈ [c.route,c.forward,c.inverse], ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in atTop, (clock n : ℝ) ≤ C*n*logScale n^γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (c.total n : ℝ) ≤ C*n*logScale n^γ := by
  obtain ⟨R,hR,hr⟩ := h c.route (by simp)
  obtain ⟨F,hF,hf⟩ := h c.forward (by simp)
  obtain ⟨J,hJ,hj⟩ := h c.inverse (by simp)
  obtain ⟨P,hP,hp⟩ := productClock_asymptotic hγ
  refine ⟨1+P+R+F+J,by positivity,?_⟩
  filter_upwards [hr,hf,hj,hp,eventually_ge_atTop (1:ℕ)] with n hr hf hj hp hn
  have hs : 1 ≤ logScale n := by
    unfold logScale
    linarith [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)]
  have hh : (n:ℝ) ≤ (n:ℝ)*logScale n^γ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hs hγ.le)
  unfold total
  push_cast
  linarith

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArenaRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective protected-search candidates, including slow parameter guesses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Space CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter

variable {P : Type} [Primcodable P]

/-- A good tuple transfers its per-transport time and linear arena to its
complete guarded candidate with the same exponent. Other tuples do not enter
either bound. -/
theorem good_arena_clock (c : Clocks) (A : ℕ → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hA : ∃ L : ℕ, ∀ᶠ n in atTop, A n ≤ L*(n+1))
    (hc : ∀ clock ∈ [c.route,c.forward,c.inverse], ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in atTop, (clock n : ℝ) ≤ C*n*logScale n^γ) :
    (∃ L : ℕ, ∀ᶠ n in atTop, arenaAt A n ≤ L*(n+1)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (clockAt c A n : ℝ) ≤ C*n*logScale n^γ := by
  obtain ⟨L,ha⟩ := hA
  obtain ⟨C,hC,ht⟩ := c.eventually_total hγ hc
  constructor
  · refine ⟨21+L,?_⟩
    filter_upwards [ha] with n h
    unfold arenaAt
    rw [Nat.add_mul]
    omega
  · refine ⟨1+C+2*L,by positivity,?_⟩
    filter_upwards [ha,ht,eventually_ge_atTop (1:ℕ),tendsto_logScale.eventually_ge_atTop 1] with n h q hn hs
    have na : A n ≤ (2*L)*n := h.trans <| calc
      L*(n+1) ≤ L*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
    have hlin : (n:ℝ) ≤ n*logScale n^γ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hs hγ.le)
    have scaled := mul_le_mul_of_nonneg_left hlin (show (0:ℝ) ≤ 2*L by positivity)
    have na' : (A n:ℝ) ≤ 2*(L:ℝ)*n := by exact_mod_cast na
    unfold clockAt
    push_cast
    linarith

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable working-range threshold for a recursive Walsh template

The input is a natural upper bound on the template's one-level growth factor.
Above the threshold every level reached at address width `k` has enough
rounding precision and the fanout padding exponent fits in half of `k`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

theorem precisionCutoff_primrec : Primrec precisionCutoff :=
  KernelComputableAddress.primrec_pow (.const 2)
    (Primrec.nat_mul.comp (.const 4) (Primrec.nat_add.comp .id (.const 1)))

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveFactor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable numerical error budget from the raw template

Each opcode receives an integer bound from its declared bank sizes and its
literal signed numerators. The product of these bounds controls the decoded
template, including malformed syntax and the parser's default zero bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open KernelPass KernelPass.ComputableSyntax KernelComputableDyadic PhysicalWalsh PhysicalWalshGrid

private theorem mass_primrec : Primrec mass :=
  Primrec.list_foldr .id (.const 0)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp .snd)))
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp .snd)))) (Primrec.snd.comp .snd)).to₂

private theorem budget_primrec : Primrec budget := by
  have a := primrec_arg.comp Primrec.id (.const 0)
  have b := primrec_arg.comp Primrec.id (.const 1)
  have v : Primrec (fun op : Op => mass op.2.2) := mass_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (.const 32) a)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp b (.const 1))
      (Primrec.nat_add.comp a (.const 1))) (Primrec.nat_add.comp v (.const 1)))

theorem rawFactor_primrec : Primrec rawFactor := by
  have word : Primrec wordWeight := Primrec.list_foldr .id (.const 1)
    (Primrec.nat_mul.comp (budget_primrec.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂
  exact Generator.primrecNatPow.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 5) (word.comp .snd)) (.const 2)) (.const 2)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Working precision for the actual templates selected by uniform search

The address width threshold is evaluated on the raw opcode list, including
its literal signed coefficients. It thereby supplies one computable function
of the scheduler index for the entire family of selected templates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open PhysicalWalshNode PhysicalWalsh.Pieces

theorem rawPrecisionCutoff_primrec : Primrec rawPrecisionCutoff :=
  precisionCutoff_primrec.comp rawFactor_primrec

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateThreshold
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable input-length guard for the selected Walsh precision -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open Filter DigitPacking ProductRecovery KernelPass.ComputableSyntax

theorem widthGuard_primrec (base : ℕ) : Primrec (widthGuard base) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const _)
    (KernelComputableAddress.primrec_pow (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.const _) (Primrec.nat_add.comp (Primrec.const _) Primrec.id)))) (Primrec.const _)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSparseCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit cutoff for sparse spectator padding

A lower bound on the logarithm makes the total selected width small enough
to reserve one spectator bit for every fanout bit at every recursion level.
The bound works for every template radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.SparseCutoff

theorem primrec_threshold : Primrec₂ threshold :=
  (KernelComputableAddress.primrec_pow (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (Primrec.succ.comp Primrec.fst)))).to₂

end PhysicalWalsh.SparseCutoff

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPlanCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitted selected-Walsh program in original record order

The source file combines the mask scanner, both position permutations, physical
padding, the agenda of even pieces and its odd-bit terminal branch. The two
source parameters are the position router and the recursive piece evaluator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code FixedPoint KernelPass PhysicalWalshNode Matrix
open CommonRegisters GeneratorSyntax

theorem selectedCutoff_computable {P : Type} [Primcodable P] {r G W M : P → ℕ}
    (hr : Computable r) (hg : Computable G) (hw : Computable W) (hm : Computable M) :
    Computable (fun p => selectedCutoff (r p) (G p) (W p) (M p)) :=
  Primrec.nat_max.to_comp.comp hr (Primrec.nat_max.to_comp.comp
    (SparseCutoff.primrec_threshold.to_comp.comp hg hw) (precisionCutoff_primrec.to_comp.comp hm))

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lowering a compiled selected template to the effective Walsh branch

The selector supplies one literal plan for each outer index. Its two parsed
dimensions drive the grouped controller, its raw word gives a computable
precision cutoff, and its proved matrix specifies the output of the same
emitted recursive command. Both source subroutines have a common register
bound, independent of the outer index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1800000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint FixedCandidate DigitPacking
open FixedLayerTickets ShortFourier.BatchWord
open PhysicalWalsh PhysicalWalsh.GatherProgram PhysicalWalshNode
open KernelPass KernelPass.ComputableSyntax PhysicalWalshCompile.Dispatch
open EffectiveBoundedTask CommonRegisters GeneratorSyntax

theorem walshTemplateCut_computable {P : Type} [Primcodable P] {r : P → Raw} {t : P → ℕ}
    (hs : Computable r) (ht : Computable t) : Computable (fun p => walshTemplateCut (t p) (r p)) :=
  selectedCutoff_computable ht (Computable.const 0)
    ((Primrec.snd.comp primrec_dimensions_q684).to_comp.comp hs) (rawFactor_primrec.to_comp.comp hs)

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateJointParameters
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joint computed Fourier, interchange and reserve parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Filter DigitPacking KernelPass.ComputableSyntax Controlled

theorem exterior_pr : Primrec exterior := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

theorem signedTemplate_computable : Computable signedTemplate :=
  computable_midpoint_templates.choose_spec.1.comp exponent_pr.to_comp

theorem positionCutoff_pr : Primrec positionCutoff := boxCutoff_primrec.comp positionLow_pr positionHigh_pr

theorem addressCut_computable (degree : ℕ) : Computable (addressCut degree) := by
  apply Primrec.nat_add.to_comp.comp
  · apply Primrec.nat_add.to_comp.comp
    · exact Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (.const baseWidth) (rawPrecisionCutoff_primrec.to_comp.comp signedTemplate_computable))
        (FixedLayer.walshTemplateCut_computable signedTemplate_computable positionCutoff_pr.to_comp)
    · exact boxCutoff_primrec.to_comp.comp exterior_pr.to_comp (.const 2)
  · apply boxCutoff_primrec.to_comp.comp _ (.const 0)
    exact Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 4) exterior_pr.to_comp) (.const _)

theorem inputCut_computable (degree : ℕ) : Computable (inputCut degree) :=
  (widthGuard_primrec 2).to_comp.comp (addressCut_computable degree)

theorem width (e : ℕ) (p : Guess) (i : LargeInput (inputCut e p)) :
    1024 ≤ addressBits i.val.width := by
  have := (accepted_width i.property).2.1
  omega

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleFence
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit products inside a common space fence

The uniform multiplier splits each operand into a power-of-two number of
chunks before running a candidate on a pair of chunks. Padding is independent
of the values of the operands, so these estimates also apply to inputs with
leading zeros.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform

theorem chunkWidth_bounds {n r : ℕ} (hr : 0 < r) :
    n ≤ r * chunkWidth n r ∧ r * chunkWidth n r < n + r := by
  constructor
  · exact (ceilDiv_le_iff_le_mul hr).1 le_rfl
  · unfold chunkWidth
    rw [Nat.ceilDiv_eq_add_pred_div, mul_comm]
    have := Nat.div_mul_le_self (n + r - 1) r
    omega

private theorem chunkExpansion (b x r : ℕ) :
    (∑ i ∈ Finset.range r, chunkDigit b x i * b ^ i) + x / b ^ r * b ^ r = x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    unfold chunkDigit
    calc
      _ = (∑ i ∈ Finset.range r, x / b ^ i % b * b ^ i) +
          (x / b ^ r % b + b * (x / b ^ r / b)) * b ^ r := by ring
      _ = x := by rw [Nat.mod_add_div]; exact ih

theorem sum_chunkDigits {b x r : ℕ} (hx : x < b ^ r) :
    ∑ i ∈ Finset.range r, chunkDigit b x i * b ^ i = x := by
  simpa [Nat.div_eq_of_lt hx] using chunkExpansion b x r

/-- The exact value added to the accumulator by all the shifted digit products. -/
theorem sum_shifted_products {b x y r : ℕ} (hx : x < b ^ r) (hy : y < b ^ r) :
    ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
      chunkDigit b x i * chunkDigit b y j * b ^ (i + j) = x * y := by
  calc
    _ = (∑ i ∈ Finset.range r, chunkDigit b x i * b ^ i) *
        (∑ j ∈ Finset.range r, chunkDigit b y j * b ^ j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ = _ := by rw [sum_chunkDigits hx, sum_chunkDigits hy]

/-- The dyadic padded expansion computes the original product. Its magnitude
fits even in the original unpadded `2*n` output positions. -/
theorem padded_product {n r x y : ℕ} (hr : 0 < r) (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    let b := 2 ^ chunkWidth n r
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
        chunkDigit b x i * chunkDigit b y j * b ^ (i+j)) = x * y ∧
      x * y < 2 ^ (2 * n) := by
  dsimp only
  have hpow : 2 ^ n ≤ (2 ^ chunkWidth n r) ^ r := by
    rw [← pow_mul, Nat.mul_comm (chunkWidth n r)]
    exact Nat.pow_le_pow_right (by decide) (chunkWidth_bounds hr).1
  refine ⟨sum_shifted_products (hx.trans_le hpow) (hy.trans_le hpow), ?_⟩
  rw [two_mul, pow_add]
  calc x * y ≤ x * 2 ^ n := Nat.mul_le_mul_left _ hy.le
       _ < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_pos_right hx (by positivity)

end Uniform

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential digit operations for a fenced attempt

The chunk addresses and widths travel on tape as unary cursors. Each operation
uses one fixed P192 program for every cursor length.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkArithmetic

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

theorem easy_extract : Easy extract := by
  unfold extract
  apply easy_reverse
  apply easy_resize
  apply Easy.pair (by fun_prop)
  exact (easy_cut (g := fun p : Tally × Tally × Word => (p.1, p.2.2)) (by fun_prop)).sndCompose

private theorem eq_tally_length (u : Tally) : u = tally u.length := by
  induction u with
  | nil => rfl
  | cons a l ih => simpa [List.length_cons] using congrArg (() :: ·) ih

private theorem value_drop (d : ℕ) (x : Word) : value (x.drop d) = value x / 2 ^ d := by
  induction d generalizing x with
  | zero => simp
  | succ k ih =>
    cases x with
    | nil => simp
    | cons a l =>
      rw [List.drop_succ_cons, ih, pow_succ', ← Nat.div_div_eq_div_mul, value_half]

theorem extract_length (o u : Tally) (x : Word) :
    (extract (o,u,x)).length = u.length := by
  change (resize (u, x.drop o.length)).reverse.length = u.length
  rw [List.length_reverse, show resize (u, x.drop o.length) = sized u.length (x.drop o.length)
    from congrArg (fun t => resize (t, x.drop o.length)) (eq_tally_length u), sized_length]

theorem extract_value (o u : Tally) (x : Word) :
    bitValue (extract (o,u,x)) = value x / 2 ^ o.length % 2 ^ u.length := by
  rw [endianness, extract, List.reverse_reverse]
  change value (resize (u, x.drop o.length)) = _
  rw [show resize (u, x.drop o.length) = sized u.length (x.drop o.length)
    from congrArg (fun t => resize (t, x.drop o.length)) (eq_tally_length u)]
  rw [sized_low, value_drop]

/-- At offset `i*u`, the input to the digit multiplier is exactly the digit
with index `i` in the base used by the reconstruction theorem. -/
theorem extract_chunkDigit (o u : Tally) (x : Word) (i : ℕ) (h : o.length = i*u.length) :
    bitValue (extract (o,u,x)) = Uniform.chunkDigit (2 ^ u.length) (value x) i := by
  rw [extract_value, Uniform.chunkDigit, ← pow_mul, h, Nat.mul_comm i]

theorem easy_accumulate : Easy accumulate := by unfold accumulate; fun_prop

private theorem accumulate_eq (o : Tally) (z a : Word) :
    accumulate (o,z,a) = sized a.length (add (a, shift (o,z.reverse))) := by
  change resize (ruler a, _) = _
  have h : ruler a = tally a.length := by simp [ruler, tally]
  rw [h]
  rfl

theorem accumulate_length (o : Tally) (z a : Word) :
    (accumulate (o,z,a)).length = a.length := by simp [accumulate_eq]

theorem accumulate_value (o : Tally) (z a : Word) :
    value (accumulate (o,z,a)) = (value a + 2 ^ o.length * bitValue z) % 2 ^ a.length := by
  rw [accumulate_eq, sized_low, add_val, shift_value, endianness]

end ChunkArithmetic

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkCursors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform row and column cursors for fenced products -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkCursor

open IntegerMultiplication.Code

theorem easy_initial : Easy initial := by unfold initial; fun_prop

theorem initial_eq (r u : ℕ) : initial (tally u,tally r) = atPair r u 0 0 := by
  simp [initial, atPair, tally]

private theorem easy_tail : Easy (fun l : Tally => l.tail) := by
  convert Easy.listCase [] (Easy.snd (X := Unit) (Y := Tally)) using 1
  all_goals try with_reducible_and_instances rfl
  funext l
  cases l <;> rfl

private theorem easy_empty : Easy (fun l : Tally => l.isEmpty) := by
  convert Easy.listCase true (Easy.const false (X := Unit × Tally)) using 1
  all_goals try with_reducible_and_instances rfl
  funext l
  cases l <;> rfl

theorem easy_exhausted : Easy exhausted := by
  exact (show Easy (fun c : Cursor => c.1.1) by fun_prop).compose easy_empty

theorem easy_advance : Easy advance := by
  have h₁ : Easy rowStep := by
    unfold rowStep
    exact (((show Easy (fun c : Cursor => c.1.1) by fun_prop).compose easy_tail).pair
      (by fun_prop)).pair (by fun_prop)
  have h₂ : Easy columnStep := by
    unfold columnStep
    exact Easy.fst.pair ((((show Easy (fun c : Cursor => c.2.1.1) by fun_prop).compose easy_tail).pair
      (by fun_prop)).pair (by fun_prop))
  exact ((((show Easy (fun c : Cursor => c.2.1.1) by fun_prop).compose easy_tail).compose
    easy_empty).pair Easy.identity).compose (Easy.ifst h₂ h₁)

private theorem tail_tally (v : ℕ) : (tally v).tail = tally (v-1) := by
  cases v <;> simp [tally]

private theorem append_tally (m n : ℕ) : tally m ++ tally n = tally (m+n) := by
  rw [← recover_tally (tally m ++ tally n)]
  simp

theorem advance_column {r j : ℕ} (u i : ℕ) (hj : j+1 < r) :
    advance (atPair r u i j) = atPair r u i (j+1) := by
  have he : (tally (r-(j+1))).isEmpty = false := by
    cases h : r-(j+1) with
    | zero => omega
    | succ k => simp
  simp only [advance, atPair, tail_tally, he, Bool.cond_false, columnStep, append_tally, Nat.succ_mul,
    show r-j-1 = r-(j+1) by omega]

theorem advance_row {r j : ℕ} (u i : ℕ) (hj : j+1 = r) :
    advance (atPair r u i j) = atPair r u (i+1) 0 := by
  simp [advance, atPair, tail_tally, show r-j-1=0 by omega, show tally 0 = [] from rfl,
    rowStep, append_tally, Nat.succ_mul, show r-i-1=r-(i+1) by omega]

theorem exhausted_iff (r u i j : ℕ) : exhausted (atPair r u i j) = true ↔ r ≤ i := by
  simp [exhausted, atPair, tally, Nat.sub_eq_zero_iff_le]

theorem advance_to_column (r u i j : ℕ) (hj : j < r) :
    advance^[j] (atPair r u i 0) = atPair r u i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), advance_column _ _ hj]

theorem advance_one_row {r : ℕ} (hr : 0 < r) (u i : ℕ) :
    advance^[r] (atPair r u i 0) = atPair r u (i+1) 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Function.iterate_succ_apply', advance_to_column _ _ _ _ (by omega), advance_row _ _ rfl]

/-- Slot `i*r+j` addresses exactly the pair `(i,j)` in row-major order. -/
theorem visit {r : ℕ} (hr : 0 < r) (u i j : ℕ) (hj : j < r) :
    advance^[i*r+j] (atPair r u 0 0) = atPair r u i j := by
  have rows (l : ℕ) : advance^[l*r] (atPair r u 0 0) = atPair r u l 0 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, advance_one_row hr]
  rw [Nat.add_comm, Function.iterate_add_apply, rows, advance_to_column _ _ _ _ hj]

/-- At most a linear amount of cursor data is live even when the number of
digit products is quadratic in the input length. -/
theorem size_atPair {r u i j n : ℕ} (hi : i ≤ r) (hj : j ≤ r) (hr : r ≤ n)
    (hu : u ≤ n) (hru : r*u ≤ 2*n) :
    size (atPair r u i j) ≤ 16*n+11 := by
  have h₁ := (Nat.mul_le_mul_right u hi).trans hru
  have h₂ := (Nat.mul_le_mul_right u hj).trans hru
  simp [atPair, size_tally]
  omega

end ChunkCursor

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkLoop
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Row-major multiplication using a common pair of unary cursors

The accumulator width stays fixed. Each loop body makes one call to a
short multiplier on MSF words extracted from the two little-endian operands.
The iterator below describes the data at successive call boundaries.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkLoop

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkCursor ChunkArithmetic

theorem easy_query : Easy query := by
  unfold query
  exact ((show Easy (fun p : Operands × State => (p.2.1.1.2,p.2.1.2.2.1,p.1.1))
    by fun_prop).compose easy_extract).pair
    ((show Easy (fun p : Operands × State => (p.2.1.2.1.2,p.2.1.2.2.1,p.1.2))
    by fun_prop).compose easy_extract)

theorem easy_update : Easy update := by
  unfold update
  exact ((show Easy (fun p : State × Word => p.1.1) by fun_prop).compose easy_advance).pair
    ((show Easy (fun p : State × Word => (p.1.1.1.2 ++ p.1.1.2.1.2,p.2,p.1.2))
    by fun_prop).compose easy_accumulate)

theorem length_step (shortMul : Operands → Word) (w : Operands) (s : State) :
    (step shortMul w s).2.length = s.2.length := accumulate_length ..

private theorem cursor_iterate (shortMul : Operands → Word) (w : Operands) (s : State) (t : ℕ) :
    ((step shortMul w)^[t] s).1 = advance^[t] s.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg advance ih

theorem length_iterate (shortMul : Operands → Word) (w : Operands) (s : State) (t : ℕ) :
    ((step shortMul w)^[t] s).2.length = s.2.length := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', length_step, ih]

theorem cursor_at_step (shortMul : Operands → Word) (w : Operands) {r : ℕ} (hr : 0 < r)
    (u t : ℕ) (a : Word) :
    ((step shortMul w)^[t] (atPair r u 0 0, a)).1 = atPair r u (t/r) (t%r) := by
  rw [cursor_iterate]
  simpa only [Nat.div_add_mod'] using visit hr u (t/r) (t%r) (Nat.mod_lt t hr)

theorem exhausted_iterate (shortMul : Operands → Word) (w : Operands) {r : ℕ}
    (hr : 0 < r) (u t : ℕ) (ht : t ≤ r*r) (a : Word) :
    exhausted ((step shortMul w)^[t] (atPair r u 0 0,a)).1 = decide (t = r*r) := by
  rw [cursor_at_step shortMul w hr u t a]
  apply Bool.eq_iff_iff.mpr
  rw [exhausted_iff, decide_eq_true_eq, Nat.le_div_iff_mul_le hr]
  omega

theorem size_iterate (shortMul : Operands → Word) (w : Operands) {n r t : ℕ}
    (hr : 0 < r) (hrn : r ≤ n) (ht : t ≤ r*r) (a : Word) (ha : a.length ≤ 2*n) :
    Code.size ((step shortMul w)^[t] (atPair r (Uniform.chunkWidth n r) 0 0,a)) ≤ 20*n+13 := by
  let u := Uniform.chunkWidth n r
  have hq : t/r ≤ r := (Nat.div_le_div_right ht).trans (by simp [hr.ne'])
  have hm : t%r ≤ r := (Nat.mod_lt t hr).le
  have hu : u ≤ n :=
    (ceilDiv_le_iff_le_mul hr).2 (Nat.le_mul_of_pos_left n hr)
  have hru : r*u ≤ 2*n := by have := (Uniform.chunkWidth_bounds (n := n) hr).2; dsimp [u]; omega
  have hc := size_atPair hq hm hrn hu hru
  rw [size_prod, cursor_at_step shortMul w hr, size_word, length_iterate]
  dsimp only [u] at hc
  dsimp only
  omega

theorem value_step_at (shortMul : Operands → Word) (w : Operands) (r u i j : ℕ) (a : Word)
    (h : ExactAt shortMul u) :
    value (step shortMul w (atPair r u i j,a)).2 = (value a + term w u i j) % 2 ^ a.length := by
  let x := extract (tally (i*u),tally u,w.1)
  let y := extract (tally (j*u),tally u,w.2)
  have hx : x.length = u := (extract_length ..).trans (tally_length u)
  have hy : y.length = u := (extract_length ..).trans (tally_length u)
  have hvx := extract_chunkDigit (tally (i*u)) (tally u) w.1 i (by simp)
  have hvy := extract_chunkDigit (tally (j*u)) (tally u) w.2 j (by simp)
  change value (accumulate (tally (i*u) ++ tally (j*u),shortMul (x,y),a)) = _
  rw [accumulate_value, h x y hx hy]
  change bitValue x = _ at hvx
  change bitValue y = _ at hvy
  rw [hvx,hvy]
  simp only [term,tally_length,List.length_append, ← pow_mul]
  rw [Nat.mul_add u, Nat.mul_comm u i, Nat.mul_comm u j, Nat.mul_comm (2^_)]

/-- Every prefix is accumulated modulo the original word width. -/
theorem value_iterate (shortMul : Operands → Word) (w : Operands) {r : ℕ} (hr : 0 < r)
    (u t : ℕ) (a : Word) (h : ExactAt shortMul u) :
    value ((step shortMul w)^[t] (atPair r u 0 0,a)).2 =
      (value a + ∑ k ∈ Finset.range t, term w u (k/r) (k%r)) % 2 ^ a.length := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt (value_lt a)]
  | succ t ih =>
    let current := (step shortMul w)^[t] (atPair r u 0 0,a)
    have hc : current.1 = atPair r u (t/r) (t%r) := cursor_at_step shortMul w hr u t a
    have hl : current.2.length = a.length := length_iterate shortMul w _ t
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    change value (step shortMul w current).2 = _
    have hs : current = (atPair r u (t/r) (t%r),current.2) := Prod.ext hc rfl
    conv_lhs => rw [hs]
    rw [value_step_at _ _ _ _ _ _ _ h, hl]
    change value current.2 = _ at ih
    rw [ih,Nat.mod_add_mod, Nat.add_assoc]

private theorem sum_rows {r : ℕ} (hr : 0 < r) (f : ℕ → ℕ → ℕ) (i : ℕ) :
    ∑ k ∈ Finset.range (i*r), f (k/r) (k%r) =
      ∑ h ∈ Finset.range i, ∑ j ∈ Finset.range r, f h j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Nat.mul_comm i r, Nat.mul_add_div hr, Nat.div_eq_of_lt hj', Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj']

/-- `r²` sequential calls recover the exact unpadded product on the MSF interface. -/
theorem output_exact (shortMul : Operands → Word) (x y : Word) {n r : ℕ}
    (hx : x.length = n) (hy : y.length = n) (hr : 0 < r)
    (h : ExactAt shortMul (Uniform.chunkWidth n r)) :
    let u := Uniform.chunkWidth n r
    let z := ((step shortMul (x.reverse,y.reverse))^[r*r]
      (atPair r u 0 0, List.replicate (2*n) false)).2.reverse
    z.length = 2*n ∧ bitValue z = bitValue x * bitValue y := by
  dsimp only
  have bx : value x.reverse < 2 ^ n := by simpa [hx] using value_lt x.reverse
  have by' : value y.reverse < 2 ^ n := by simpa [hy] using value_lt y.reverse
  obtain ⟨hfull,hbound⟩ := Uniform.padded_product hr bx by'
  constructor
  · simp only [List.length_reverse, length_iterate, List.length_replicate]
  · rw [endianness, List.reverse_reverse, value_iterate _ _ hr _ _ _ h, sum_rows hr]
    simp only [zeroes, zero_add, List.length_replicate, term, hfull, Nat.mod_eq_of_lt hbound]
    rw [endianness, endianness y]

end ChunkLoop

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkWidth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing a dyadic chunk width with one stack program

A live record consists of three unary lists: the remaining exponent, the
current width, and the current number of chunks. Doubling the chunk count
uses list append. Halving the width uses the two-state stream transducer
`Toom.piece 2`. The exponent is input data throughout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Dyadic
open IntegerMultiplication IntegerMultiplication.Code

private theorem easyTail : Easy (fun l : Tally => l.tail) := by
  have eq : (fun l : Tally => l.tail) =
      (fun l : Tally => List.casesOn l ([] : Tally) (fun _ xs => xs)) := by
    funext l; cases l <;> rfl
  rw [eq]
  exact Easy.listCase [] Easy.snd

theorem easy_step : Easy step := by
  apply Easy.pair (Easy.fst.compose easyTail)
  exact (Toom.easy_piece (K := 2) Easy.snd.fstCompose).pair
    (easy_append Easy.snd.sndCompose Easy.snd.sndCompose)

theorem half_width (x : Tally) : (Toom.piece 2 x).length = x.length ⌈/⌉ 2 := by
  have h := Toom.piece_bounds (K := 2) x
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem dyadic_ceil_succ (n d : ℕ) : (n ⌈/⌉ (2 ^ d)) ⌈/⌉ 2 = n ⌈/⌉ (2 ^ (d+1)) := by
  have hd : 0 < 2 ^ d := by positivity
  have hd' : 0 < 2 ^ (d+1) := by positivity
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul (by decide : 0 < (2 : ℕ))).2
    apply (ceilDiv_le_iff_le_mul hd).2
    rw [← Nat.mul_assoc, ← pow_succ]
    exact (ceilDiv_le_iff_le_mul hd').1 le_rfl
  · apply (ceilDiv_le_iff_le_mul hd').2
    rw [pow_succ, Nat.mul_assoc]
    apply (ceilDiv_le_iff_le_mul hd).1
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < (2 : ℕ))).1 le_rfl

theorem step_stage (n : ℕ) {k d : ℕ} (h : d < k) :
    step (stage n k d) = stage n k (d+1) := by
  unfold step stage
  have hk : k-d = (k-(d+1))+1 := by omega
  rw [hk, tally_succ, List.tail_cons]
  congr 2
  · rw [← recover_tally (Toom.piece 2 _), half_width, tally_length, dyadic_ceil_succ]
  · rw [← recover_tally (tally _ ++ tally _), List.length_append, tally_length, pow_succ]
    congr 1
    omega

theorem stage_size_bound {n k : ℕ} (h : 2 ^ k ≤ n) {d : ℕ} (hd : d ≤ k) :
    size (stage n k d) ≤ 6 * n + 5 := by
  have hr : 2 ^ d ≤ n := (Nat.pow_le_pow_right (by decide) hd).trans h
  have hw : n ⌈/⌉ 2 ^ d ≤ n := (ceilDiv_le_iff_le_mul (by positivity)).2
    (Nat.le_mul_of_pos_left _ (by positivity))
  have hk : k ≤ n := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans h
  simp only [stage, size_prod, size_tally, tally_length]
  omega

private theorem easyRunning : Easy running := by
  apply Easy.compose (f := Prod.fst) (g := fun l : Tally => !l.isEmpty) Easy.fst
  have h : (fun l : Tally => !l.isEmpty) =
      (fun l : Tally => List.casesOn l false (fun _ _ => true)) := by
    funext l; cases l <;> rfl
  change Easy (fun l : Tally => !l.isEmpty)
  rw [h]
  exact Easy.listCase false (Easy.const true)

private theorem easySignal : Easy signal := by
  apply Easy.pair easyRunning
  exact (easyRunning.pair Easy.identity).compose (Easy.identity.ifst easy_step)

private theorem running_stage (i : Index) : running (current i) = decide (i.d < i.k) := by
  unfold running current stage
  by_cases h : i.d < i.k
  · have he : i.k-i.d = (i.k-i.d-1)+1 := by omega
    change (! (tally (i.k-i.d)).isEmpty) = decide (i.d < i.k)
    rw [he, tally_succ, decide_eq_true h]
    rfl
  · simp [Nat.sub_eq_zero_of_le (by omega : i.k ≤ i.d), h, tally]

private theorem credit_step (i : Index) :
    size (current i) + 1 + (next i).elim 0 credit ≤ credit i := by
  simp only [current, stage, size_prod, size_tally, tally_length]
  unfold next
  split
  · next hd =>
    simp only [Option.elim_some, credit]
    have he : i.k-i.d = (i.k-(i.d+1))+1 := by omega
    have hwidth := half_width (tally (i.n ⌈/⌉ 2 ^ i.d))
    rw [tally_length, dyadic_ceil_succ] at hwidth
    have hw := (Toom.piece_bounds (K := 2) (tally (i.n ⌈/⌉ 2 ^ i.d))).2
    rw [tally_length, hwidth] at hw
    have hp : 2 ^ (i.d+1) ≤ 2 ^ i.k := Nat.pow_le_pow_right (by decide) hd
    rw [pow_succ] at hp
    rw [he]
    simp only [pow_succ (2 : ℕ) i.d, Nat.mul_two] at *
    ring_nf at *
    omega
  · next hd =>
    have he : i.d=i.k := by have := i.within; omega
    simp [he, credit]
    omega

private theorem setup_task :
    Task credit (fun i => send (current i)) (fun i => send (finish i)) := by
  apply Task.iterate (a := fun i => size (current i)) next
  · apply (easySignal.on current).conform (fun _ => rfl) (fun _ => rfl)
    intro i
    by_cases h : i.d < i.k
    · simp only [next, dite_eq_left h, signal, running_stage, decide_eq_true h, Bool.cond_true]
      change Tree.fork (.atom true) (send (step (stage i.n i.k i.d))) = _
      rw [step_stage _ h]
      rfl
    · have eq : i.d=i.k := by have := i.within; omega
      simp only [next, dite_eq_right h, signal, running_stage, decide_eq_false h, Bool.cond_false]
      change Tree.fork (.atom false) (send (stage i.n i.k i.d)) = _
      rw [eq]
      rfl
  · intro i j h
    unfold next at h
    split at h
    · cases h; rfl
    · contradiction
  · exact credit_step

private theorem sq_bound (k : ℕ) : k ^ 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k < 3
    · interval_cases k <;> decide
    · rw [pow_succ (2 : ℕ)]
      nlinarith

/-- One fixed stack program transforms the initial three tallies into the
terminal tallies. On every accepted split its entire run, including all
intermediate passes, has a common linear time bound. -/
theorem compute_width :
    Task (fun i : {p : ℕ × ℕ // 2 ^ p.2 ≤ p.1} => i.val.1)
      (fun i => send (tally i.val.2, tally i.val.1, tally 1))
      (fun i => send (tally 0, tally (i.val.1 ⌈/⌉ 2 ^ i.val.2), tally (2 ^ i.val.2))) := by
  let start (i : {p : ℕ × ℕ // 2 ^ p.2 ≤ p.1}) : Index :=
    ⟨i.val.1,i.val.2,0,i.property,Nat.zero_le _⟩
  refine ((setup_task.on start).bound 32 ?_).conform (fun _ => rfl) ?_ ?_
  · intro i
    have hk : i.val.2 ≤ i.val.1 := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans i.property
    have hs := sq_bound i.val.2
    have hr := i.property
    simp [credit, start]
    omega
  · intro i
    simp only [current, start, stage, Nat.sub_zero, pow_zero, ceilDiv_one]
  · intro i
    simp [finish, start, stage]

private theorem lt_born_length (k n : ℕ) : k < (Carry.born n).length ↔ 2 ^ k ≤ n := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp [Carry.birth (Nat.zero_lt_succ n)]
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Carry.birth (Nat.zero_lt_succ n), List.length_cons, Nat.succ_lt_succ_iff,
        ih, pow_succ]
      exact Nat.le_div_iff_mul_le (by decide)

/-- Check the split before allocating any of its chunks. Counting the
length tally to minimal binary is the linear-time P192 routine. -/
theorem easy_guard : Easy (fun p : Tally × Tally => decide (2 ^ p.1.length ≤ p.2.length)) := by
  have h := (Easy.fst.pair (Easy.snd.compose Carry.easy_chart)).compose
    (Iter.small_easy (X := Unit) (Y := Bool))
  simpa only [Iter.small, lt_born_length] using h

/-- One fixed command accepts valid splits and rejects oversize splits before
allocation. Its total running time is linear in the unary input size. -/
theorem easy_checked : Easy checked := by
  let P := Tally × Tally
  let ok (p : P) := decide (2 ^ p.1.length ≤ p.2.length)
  let prep (p : P) : State := (p.1,p.2,tally 1)
  have hp : Easy prep := Easy.fst.pair (Easy.snd.pair (Easy.const _))
  have guard : Task (fun p : P => size p)
      (fun p => Tree.fork (.atom (ok p)) (send p)) (fun p => send (checked p)) := by
    apply Task.control ok
    · let C := (Option (Tally × Tally))
      refine ((Easy.const (none : C)).on (fun x : {p : P // ok p = false} => x.val)).conform
        (fun _ => rfl) (fun _ => rfl) ?_
      intro x
      have hx := x.property
      change decide _ = false at hx
      simp [checked, of_decide_eq_false hx]
    · let G := {p : P // ok p = true}
      let index (x : G) : {q : ℕ × ℕ // 2 ^ q.2 ≤ q.1} :=
        ⟨(x.val.2.length,x.val.1.length), of_decide_eq_true x.property⟩
      let output (x : G) : State := stage x.val.2.length x.val.1.length x.val.1.length
      have sim := (compute_width.on index).conform (fun _ => rfl)
        (p' := fun x => send (prep x.val)) (fun x => by simp [prep, index, recover_tally])
        (q' := fun x => send (output x)) (fun x => by simp [output, stage, index])
      have pack : Easy (fun s : State => some s.2) := easy_some Easy.snd
      have prog := ((hp.on (fun x : G => x.val)).compose sim).compose (pack.on output)
      refine (prog.bound 10 ?_).conform (fun _ => rfl) (fun _ => rfl) ?_
      · intro x
        have H := stage_size_bound (of_decide_eq_true x.property) (le_refl x.val.1.length)
        change size x.val + x.val.2.length + size (stage _ _ _) + 1 ≤ 10 * (size x.val + 1)
        rw [size_prod, size_tally, size_tally]
        omega
      · intro x
        have hx : 2 ^ x.val.1.length ≤ x.val.2.length := of_decide_eq_true x.property
        simp [checked, hx, output, stage]
  exact (Code.Task.compose (easy_guard.pair Easy.identity) guard).bound 2 (by intro x; omega)

end Uniform.Dyadic

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkTask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single costed program for variable dyadic splits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkTask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkLoop

namespace Input

theorem positive (p : Input) : 0 < p.r := by dsimp [r] <;> positivity

theorem width_pos (p : Input) : 0 < p.u := by
  have hn : 0 < p.n := p.positive.trans_le p.fits
  have h : p.n ≤ p.r * p.u := (Uniform.chunkWidth_bounds p.positive).1
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at h
  omega

theorem width_le (p : Input) : p.u ≤ p.n := by
  apply (ceilDiv_le_iff_le_mul p.positive).2
  exact Nat.le_mul_of_pos_left _ p.positive

theorem done_test (p : Input) (m : Operands → Word) (t : ℕ) (ht : t ≤ p.count) :
    ChunkCursor.exhausted (p.state m t).1 = decide (t = p.count) :=
  exhausted_iterate m p.operands p.positive p.u t ht _

theorem bundle_size (p : Input) (m : Operands → Word) (t : ℕ) (ht : t ≤ p.count) :
    size (p.bundle m t) ≤ 24*p.n+17 := by
  have h : size (p.state m t) ≤ 20*p.n+13 :=
    size_iterate m p.operands p.positive p.fits ht _ (by simp)
  change size (p.operands, p.state m t) ≤ _
  rw [size_prod, size_prod p.operands, size_word, size_word]
  simp only [List.length_reverse, p.same, n] at *
  omega

theorem query_width (p : Input) (m : Operands → Word) (t : ℕ) :
    (query (p.bundle m t)).1.length = p.u ∧ (query (p.bundle m t)).2.length = p.u := by
  have hc : (p.state m t).1 = _ := cursor_at_step m p.operands p.positive p.u t _
  simp [query,hc,ChunkCursor.atPair,ChunkArithmetic.extract_length]

end Input

end ChunkTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the full directed word to the original operand length

The per-row bound includes padded record volume, the fixed selected exponent,
and any fixed power of the logarithm of the address width. The actual number
of rows consumes one more logarithm. The ceiling in the primitive sweep clocks
and the final copy of the operand frame are included.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open DigitPacking Filter ShortFourier.BatchWord PhysicalWalsh.Pieces

noncomputable section

private theorem budget_eq (B ρ : ℝ) (l n : ℕ) :
    integerBudget B 0 ρ l 0 n = B*volumeTerm ρ n*(logTerm (addressBits n))^l := by
  unfold integerBudget volumeTerm logTerm
  ring

private theorem one_le_logTerm (k : ℕ) : 1 ≤ logTerm k := by
  unfold logTerm
  linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (1:ℝ) ≤ 2+k)]

private theorem volume_nonneg (ρ : ℝ) (n : ℕ) : 0 ≤ volumeTerm ρ n := by unfold volumeTerm; positivity

private theorem le_volume {ρ : ℝ} (hr : 0 ≤ ρ) {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ≤ volumeTerm ρ n := by
  have base : 1 ≤ (1+(addressBits n:ℝ))^ρ := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) (addressBits n)]) hr
  exact (show (n : ℝ) ≤ (capacity n:ℝ)*addressBits n by exact_mod_cast (packed_volume hn).1).trans
    (le_mul_of_one_le_right (by positivity) base)

private theorem clog_bound (k : ℕ) :
    (Nat.clog 2 (k+1):ℝ) ≤ (1+(Real.log 2)⁻¹)*logTerm k := by
  have h := clog_le_logScale (n:=k+1) (by omega)
  have hm : logScale (k+1) ≤ logTerm k := by
    unfold logScale logTerm
    push_cast
    apply add_le_add_right
    exact Real.log_le_log (by positivity) (by linarith)
  calc
    _ ≤ ((max 1 (Nat.clog 2 (k+1)):ℕ):ℝ) := by exact_mod_cast le_max_right 1 _
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left hm (by positivity))

/-- The phase branch works for every operand width with at least two bits. -/
theorem phaseClock_le_budget {ρ : ℝ} (hr : 0 ≤ ρ) {n : ℕ} (hn : 2 ≤ n) :
    (phaseClock n:ℝ) ≤ integerBudget (2+(Real.log 2)⁻¹) 0 ρ 1 0 n := by
  rw [budget_eq, pow_one]
  unfold phaseClock
  push_cast
  have h := clog_bound (addressBits n)
  have e := one_le_logTerm (addressBits n)
  have he : (Nat.clog 2 (addressBits n+1):ℝ)+1 ≤ (2+(Real.log 2)⁻¹)*logTerm (addressBits n) := by linarith
  calc
    _ ≤ volumeTerm ρ n * ((2+(Real.log 2)⁻¹)*logTerm (addressBits n)) :=
      mul_le_mul (le_volume hr hn) he (by positivity) (volume_nonneg _ _)
    _ = _ := by ring

theorem phaseClock_bound {ρ : ℝ} (hr : 0 ≤ ρ) : RowClock ρ phaseClock :=
  ⟨_,by positivity,1,(eventually_ge_atTop (2:ℕ)).mono fun _ hn => phaseClock_le_budget hr hn⟩

theorem RowClock.add {ρ : ℝ} {f g : ℕ → ℕ} (hf : RowClock ρ f) (hg : RowClock ρ g) :
    RowClock ρ (fun n => f n + g n) := by
  obtain ⟨B,b,l,fa⟩ := hf
  obtain ⟨D,d,m,ga⟩ := hg
  refine ⟨B+D,add_nonneg b d,max l m,?_⟩
  filter_upwards [fa,ga] with n fn gn
  rw [budget_eq] at fn gn ⊢
  push_cast
  have h := one_le_logTerm (addressBits n)
  calc
    _ ≤ B*volumeTerm ρ n*(logTerm (addressBits n))^(max l m) +
        D*volumeTerm ρ n*(logTerm (addressBits n))^(max l m) :=
      add_le_add (fn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_left _ _))
        (mul_nonneg b (volume_nonneg _ _)))) (gn.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h (le_max_right _ _)) (mul_nonneg d (volume_nonneg _ _))))
    _ = _ := by ring

/-- A polynomial in the logarithm of the address width can count arbitrary
routing stages as well as scheduled Fourier rows. -/
theorem RowClock.mulCount {ρ D : ℝ} {clock count : ℕ → ℕ} (hc : RowClock ρ clock)
    (hD : 0 ≤ D) (d : ℕ)
    (countBound : ∀ᶠ n in atTop, (count n:ℝ) ≤ D*(1+Real.log (2+(addressBits n:ℝ)))^d) :
    RowClock ρ (fun n => count n * clock n) := by
  obtain ⟨B,b,l,ca⟩ := hc
  refine ⟨D*B,mul_nonneg hD b,d+l,?_⟩
  filter_upwards [countBound,ca] with n cn cl
  rw [budget_eq] at cl ⊢
  push_cast
  change (count n:ℝ) ≤ D*logTerm (addressBits n)^d at cn
  calc
    _ ≤ (D*logTerm (addressBits n)^d)*(B*volumeTerm ρ n*logTerm (addressBits n)^l) :=
      mul_le_mul cn cl (Nat.cast_nonneg _) (mul_nonneg hD (pow_nonneg (zero_le_one.trans (one_le_logTerm _)) _))
    _ = _ := by rw [pow_add]; ring

theorem RowClock.linear {ρ : ℝ} (hr : 0 ≤ ρ) : RowClock ρ id := by
  refine ⟨1,zero_le_one,0,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  simpa only [budget_eq,one_mul,pow_zero,mul_one,id_eq] using le_volume hr hn

private theorem depth_le (k : ℕ) :
    (3*boxDepth k : ℕ) ≤ (936230400*(1+(Real.log 2)⁻¹)+117074160)*logTerm k := by
  have hd : 3*boxDepth k = 936230400*Nat.clog 2 k+117074160 := by unfold boxDepth BoxScale.width; ring
  rw [hd]
  push_cast
  have h : (Nat.clog 2 k:ℝ) ≤ Nat.clog 2 (k+1) := by exact_mod_cast Nat.clog_mono_right 2 (Nat.le_succ k)
  have hb := h.trans (clog_bound k)
  have ho := one_le_logTerm k
  linarith

theorem RowClock.transform {ρ : ℝ} (hr : 0 ≤ ρ) {clock : ℕ → ℕ} (hc : RowClock ρ clock) :
    RowClock ρ (fun n => 3*boxDepth (addressBits n)*clock n+n) :=
  (hc.mulCount (D:=936230400*(1+(Real.log 2)⁻¹)+117074160) (by positivity) 1
    (Filter.Eventually.of_forall fun n => by simpa only [pow_one,logTerm] using depth_le (addressBits n))).add
    (RowClock.linear hr)

theorem RowClock.eventually_le {ρ γ : ℝ} (hr : 0 ≤ ρ) (hγ : ρ < γ) {clock : ℕ → ℕ}
    (hc : RowClock ρ clock) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (clock n:ℝ) ≤ C*n*logScale n^γ := by
  obtain ⟨B,b,l,ca⟩ := hc
  obtain ⟨K,hK,leK⟩ := eventually_integerBudget_le b (P:=0) le_rfl hr hγ l 0
  exact ⟨K,hK,ca.and leK |>.mono fun _ ⟨h,h'⟩ => h.trans h'⟩

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateTuples
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the physical permutation and Walsh rows on every parameter tuple -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code DigitPacking FixedPoint FixedLayer EffectiveBoundedTask Filter

/-- Time and workspace of one good tuple with a logarithmic row slack. -/
theorem rowClocks_good {route row A : ℕ → ℕ} {ρ γ : ℝ} (hr : 0 ≤ ρ) (hg : ρ < γ)
    (ha : ∃ L : ℕ, ∀ᶠ n in atTop, A n ≤ L*(n+1))
    (hroute : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (route n : ℝ) ≤ C*n*logScale n^γ)
    (hrow : RowClock ρ row) :
    (∃ L : ℕ, ∀ᶠ n in atTop, arenaAt A n ≤ L*(n+1)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (clockAt (rowClocks route row) A n : ℝ) ≤ C*n*logScale n^γ := by
  apply good_arena_clock _ _ (hr.trans_lt hg) ha
  intro op hm
  have ft := (hrow.transform hr).eventually_le hr hg
  simp only [rowClocks,List.mem_cons,List.not_mem_nil,or_false,or_self] at hm
  rcases hm with rfl | rfl
  · exact hroute
  · exact ft

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleArithmeticClocks
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calibration of arithmetic files before choosing a physical digit split -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate
open Filter GeneratorSyntax

/-- The physical digit machine spends a calibration-dependent fixed multiple
of its source time and area plus one linear scan. -/
theorem Calibrated.digit_bounds {T S : ℕ → ℕ → ℕ} (h : Calibrated T S) (E : ℕ → ℕ) (j : ℕ) :
    ∃ i : ℕ, ∃ H : ℝ, ∃ D : ℕ, 0 ≤ H ∧
      (∀ᶠ n : ℕ in atTop, ((E (i+1)*(T i n+n+1) : ℕ) : ℝ) ≤ H*n*logScale n^((1:ℝ)/2+1/(j+2:ℝ))) ∧
      ∀ᶠ n : ℕ in atTop, E (i+1)*(S i n+n+1) ≤ D*(n+1) := by
  obtain ⟨i,H,D,hH,ht,hs⟩ := h j
  let F := E (i+1)
  refine ⟨i,(F:ℝ)*(H+2),F*(D+1),by positivity,?_,?_⟩
  · filter_upwards [ht,eventually_ge_atTop (1:ℕ),tendsto_logScale.eventually_ge_atTop 1] with n hn hn' hl
    let w := logScale n^((1:ℝ)/2+1/(j+2:ℝ))
    have hw : 1 ≤ w := Real.one_le_rpow hl (by positivity)
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    have grow := le_mul_of_one_le_right (Nat.cast_nonneg n (α := ℝ)) hw
    change (T i n : ℝ) ≤ H*n*w at hn
    change ((F*(T i n+n+1) : ℕ) : ℝ) ≤ F*(H+2)*n*w
    push_cast
    calc
      _ ≤ F*((H+2)*(n*w)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  · filter_upwards [hs] with n hn
    change F*(S i n+n+1) ≤ F*(D+1)*(n+1)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateTupleCalibration
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.RepairSearch.tableEnc _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calibration witnesses for a computable enumeration of physical candidates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open Filter FixedLayer

theorem decodeParameter_primrec (P : Type) [Primcodable P] [Inhabited P] : Primrec (decodeParameter P) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

theorem decodeParameter_surjective (P : Type) [Primcodable P] [Inhabited P] :
    Function.Surjective (decodeParameter P) := fun p => ⟨Encodable.encode p,by simp [decodeParameter]⟩

/-- Proofs choose a good tuple separately for each reciprocal exponent. The
encoder used to run the programs enumerates every tuple in advance and need
not decide which resource estimates are good. -/
theorem calibrated_of_row_guesses {P : Type} (enum : ℕ → P) (surj : Function.Surjective enum)
    (routeTick rowTick arena : P → ℕ → ℕ)
    (good : ∀ j : ℕ, ∃ p : P, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < (1:ℝ)/2+1/(j+2:ℝ) ∧
      (∃ L : ℕ, ∀ᶠ n in atTop, arena p n ≤ L*(n+1)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (routeTick p n : ℝ) ≤ C*n*logScale n^((1:ℝ)/2+1/(j+2:ℝ))) ∧
      RowClock ρ (rowTick p)) :
    Calibrated (fun i => clockAt (rowClocks (routeTick (enum i)) (rowTick (enum i))) (arena (enum i)))
      (fun i => arenaAt (arena (enum i))) := by
  intro j
  obtain ⟨p,ρ,hr,hγ,ha,hroute,hrow⟩ := good j
  obtain ⟨D,hD⟩ := (rowClocks_good hr hγ ha hroute hrow).1
  obtain ⟨C,hC,ht⟩ := (rowClocks_good hr hγ ha hroute hrow).2
  obtain ⟨i,rfl⟩ := surj p
  exact ⟨i,C,D,hC.le,ht,hD⟩

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkCalleeSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Calling a space-bounded compiled program in a larger register bank

The compiler places both control locations and register names in finite
subtypes specific to the surrounding code. We recover a structural height
certificate from the prefixes of the original compiled run. Its register
names may be changed injectively and its lexical scope extended. Registers
outside the image retain their caller-supplied contents.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkCalleeSpace
open IntegerMultiplication IntegerMultiplication.Prog Space Schoolbook

open _root_.OAI.Computability.IntegerMultiplication.Prog (pc)
open _root_.OAI.Computability.IntegerMultiplication.Prog (ix)
open _root_.OAI.Computability.IntegerMultiplication.Prog (next)
open _root_.OAI.Computability.IntegerMultiplication.Prog (next_do)
open _root_.OAI.Computability.IntegerMultiplication.Prog (ret_step)
open _root_.OAI.Computability.IntegerMultiplication.Prog (pc_good)
open _root_.OAI.Computability.IntegerMultiplication.Prog (touched_mem)
open _root_.OAI.Computability.IntegerMultiplication.Prog (update)
open _root_.OAI.Computability.IntegerMultiplication.Prog (paint_update)

variable {A : Type} [Fintype A] (U : List (Loc A))

open IntegerMultiplication.Code

/-- Register zero contains the parent frame and register one the active
query or reply. The remaining registers are empty. -/
theorem paint_succ_raw (frame data : List Ltr) :
    paint Nat.succ (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw data) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw frame) = Function.update (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw frame) 1 data := by
  funext i
  cases i with
  | zero =>
    rw [paint_else _ _ _ (by intro l; omega), Function.update_of_ne (by decide : 0 ≠ 1)]
  | succ i =>
    rw [paint_at Nat.succ_injective]
    cases i with
    | zero => simp
    | succ i =>
      have ne : i+2 ≠ 1 := by omega
      simp only [Function.update_of_ne ne]
      simp [_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw]

end ChunkCalleeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkSetup
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External encodings of the fenced digit-product loop

The preparation command reverses both MSF words, checks and computes a dyadic
split, allocates a zero accumulator, and buildCursors the two cursors. On return
the used state is discarded and the accumulator is reversed to MSF order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkTask
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits ChunkLoop

private theorem easy_prepare : Easy prepare := by
  apply Easy.pair
  · exact (Easy.fst.pair (Easy.ruler Easy.snd.fstCompose)).compose Uniform.Dyadic.easy_checked
  · apply Easy.pair
    · exact (easy_reverse Easy.snd.fstCompose).pair (easy_reverse Easy.snd.sndCompose)
    · exact easy_fill false (Easy.ruler (easy_append Easy.snd.fstCompose Easy.snd.sndCompose))

private theorem easy_buildCursor : Easy buildCursor :=
  Easy.snd.fstCompose.pair ((Easy.fst.sndCompose.compose ChunkCursor.easy_initial).pair
    Easy.snd.sndCompose)

/-- Prepare a valid dyadic split from the split exponent and the two original
MSF inputs. A single stack command works simultaneously for all inputs. -/
theorem setup (m : Operands → Word) :
    Task (fun p : Input => p.n) (fun p => send (tally p.k,(p.x,p.y)))
      (fun p => send (p.bundle m 0)) := by
  let input (p : Input) : RawInput := (tally p.k,p.x,p.y)
  let record (p : Input) : (Bool × Descriptor) × Working :=
    ((true,tally p.u,tally p.r),p.operands,List.replicate (2*p.n) false)
  have pre := (easy_prepare.on input).conform (fun _ => rfl) (fun _ => rfl)
    (q' := fun p => send (record p)) (fun p => by
      have h := p.fits
      simp only [prepare, input, Uniform.Dyadic.checked, tally_length, ruler_length]
      rw [ite_eq_left h]
      simp only [record, Input.u, Uniform.chunkWidth, Input.operands, Input.r, Input.n,
        send_prod, send_some, show send true = Tree.atom true from rfl, fill_eq, ruler_length, List.length_append, p.same,
        two_mul])
  have run := pre.compose (easy_buildCursor.on record)
  refine (run.bound 42 ?_).conform (fun _ => rfl) (fun _ => rfl) ?_
  · intro p
    have h₁ : p.k ≤ p.n := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) p.fits
    have h₂ := p.width_le
    have h₃ : p.r ≤ p.n := p.fits
    simp only [input, record, size_prod, size_tally, size_word, tally_length, List.length_replicate,
      show size true = 1 from rfl, Input.operands, List.length_reverse, p.same]
    change _ ≤ 42 * (p.n+1)
    dsimp only [Input.n] at *
    omega
  · intro p
    simp [buildCursor, record, Input.bundle, Input.state, ChunkCursor.initial_eq]

end ChunkTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkPhases
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed register programs for the fenced product controller

The cursor test, digit query, and returned digit product have explicit stack
layouts. The query or answer is staged on register one, leaving the working
record on register zero throughout the digit call.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkPhases

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkTask ChunkLoop
open Schoolbook (raw)

private theorem program {X : Type} {b : X → ℕ} {q a : X → Tree} (h : Task b q a) :
    ∃ c : Cmd, ∃ C : ℕ, ∀ x, Runs c (C*(b x+1)) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (q x).spell) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (a x).spell) := by
  obtain ⟨c,C,hc⟩ := h
  refine ⟨c,C,fun x => ?_⟩
  obtain ⟨t,ht,run⟩ := hc x [] (fun _ => [])
  exact ⟨t,ht,by simpa only [Schoolbook.letters_pile_empty] using run⟩

private theorem pop_root (x : List Ltr) (a : Ltr) :
    Prog.Run [] (.pop 0) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (a::x)) 1 (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw x) := by
  convert (Prog.Run.pop (Γ := []) (r := _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (a::x)) (i := 0)) using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  cases i <;> simp [Schoolbook.raw]

private theorem push_root (x : List Ltr) :
    Prog.Run [] (.push 0 .node) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw x) 1 (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (.node::x)) := by
  convert (Prog.Run.push (Γ := []) (r := _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw x) (i := 0) (x := .node)) using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  cases i <;> simp [Schoolbook.raw]

private theorem letters_stacked (q b : Tree) :
    letters (pile 0 q (pile 0 b (fun _ => []))) = _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (q.spell ++ b.spell) := by
  rw [letters_pile, Schoolbook.letters_pile_empty]
  funext i
  cases i <;> simp [Schoolbook.raw]

private theorem letters_frame (q : Tree) (b : Bundle) :
    letters (pile 1 q (pile 0 (send b) (fun _ => []))) = frame b q := by
  rw [letters_pile, Schoolbook.letters_pile_empty]
  change Function.update _ 1 (q.spell ++ []) = _
  rw [List.append_nil]
  rfl

private theorem move_out (b : Bundle) (q : Tree) :
    Runs (move 0 1 2) (42*q.count) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (q.spell ++ (send b).spell)) (frame b q) := by
  obtain ⟨t,ht,run⟩ := fits_move (i := 0) (j := 1) (u := 2) (by decide) (by decide)
    q [] (pile 0 (send b) (fun _ => []))
  exact ⟨t,ht,by simpa only [letters_stacked,letters_frame] using run⟩

private theorem move_in (b : Bundle) (q : Tree) :
    Runs (move 1 0 2) (42*q.count) (frame b q) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (q.spell ++ (send b).spell)) := by
  obtain ⟨t,ht,run⟩ := fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
    q [] (pile 0 (send b) (fun _ => []))
  exact ⟨t,ht,by simpa only [letters_stacked,letters_frame] using run⟩

private theorem cost_bound {t C s k n B : ℕ} (ht : t ≤ C*(s+1))
    (hs : s+1 ≤ k*(n+1)) (hB : C*k+3 ≤ B) : t+3 ≤ B*(n+1) := by
  have h := Nat.mul_le_mul_left C hs
  rw [← Nat.mul_assoc] at h
  exact (by nlinarith only [ht,h,Nat.zero_le n] : t+3 ≤ (C*k+3)*(n+1)).trans
    (Nat.mul_le_mul_right _ hB)

private theorem moved_bound {t tm C s k n B : ℕ} (ht : t ≤ C*(s+1))
    (hs : s+1 ≤ k*(n+1)) (hm : tm ≤ 200*(n+1)) (hB : C*k+205 ≤ B) :
    t+tm+5 ≤ B*(n+1) := by
  have h := Nat.mul_le_mul_left C hs
  rw [← Nat.mul_assoc] at h
  exact (by nlinarith only [ht,h,hm,Nat.zero_le n] :
    t+tm+5 ≤ (C*k+205)*(n+1)).trans (Nat.mul_le_mul_right _ hB)

private theorem tag_easy : Easy tag :=
  ((show Easy (fun b : Bundle => b.2.1) by fun_prop).compose ChunkCursor.easy_exhausted).pair
    Easy.identity

private theorem collect_easy : Easy collectPair :=
  (show Easy (fun p : Word × Bundle => p.2.1) by fun_prop).pair
    ((show Easy (fun p : Word × Bundle => (p.2.2,p.1)) by fun_prop).compose easy_update)

/-- All five programs and the constant in their linear cost bounds are fixed
before choosing the digit multiplier, the split, or even the input length. -/
theorem controllers :
    ∃ (load test prepare collect emit : Cmd) (C : ℕ),
      ∀ (m : Operands → Word) (p : Input), Calls load test prepare collect emit C m p := by
  obtain ⟨load,A,hl⟩ := program (setup (fun _ => []))
  obtain ⟨test,B,ht⟩ := program tag_easy
  obtain ⟨prep,D,hp⟩ := program (show Easy preparePair from easy_query.pair Easy.identity)
  obtain ⟨collect,E,hc⟩ := program collect_easy
  obtain ⟨emit,F,he⟩ := program (show Easy unwrap from easy_reverse Easy.snd.sndCompose)
  let C := 50*(A+B+D+E+F)+210
  refine ⟨load,.join test (.pop 0),(Prog.join prep (.pop 0)).join (move 0 1 2),
    (move 1 0 2).join (.join (.push 0 .node) collect),
    emit,C,fun m p => ?_⟩
  constructor
  · obtain ⟨t,ht,run⟩ := hl p
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (show A ≤ C by dsimp [C]; omega)), run⟩
  · intro i hi
    let b := p.bundle m i
    obtain ⟨t,ht,run⟩ := ht b
    have hr : Prog.Run [] test (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p i)) t
        (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (.node :: .bit (decide (i=p.count)) :: record m p i)) := by
      change Prog.Run [] test (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p i)) t
        (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (.node :: .bit (ChunkCursor.exhausted (p.state m i).1) :: record m p i)) at run
      rwa [p.done_test m i hi] at run
    refine ⟨_, ?_, Prog.Run.join hr (pop_root _ _)⟩
    have hs : size b ≤ 24*p.n+17 := p.bundle_size _ _ hi
    have h := cost_bound (k := 25) ht (n := p.n) (by omega) (B := C) (by dsimp [C]; omega)
    omega
  · intro i hi
    let b := p.bundle m i
    obtain ⟨t,ht,run⟩ := hp b
    change Prog.Run [] prep (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (record m p i)) t
      (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (.node :: ((send (digitQuery m p i)).spell ++ record m p i))) at run
    let q := digitQuery m p i
    obtain ⟨tm,hm,mv⟩ := move_out b (send q)
    refine ⟨_, ?_, Prog.Run.join (Prog.Run.join run (pop_root _ _)) mv⟩
    have hs : size b ≤ 24*p.n+17 := p.bundle_size _ _ hi.le
    have hq := p.query_width m i
    change q.1.length = p.u ∧ q.2.length = p.u at hq
    change tm ≤ 42 * size q at hm
    rw [size_prod, size_word, size_word, hq.1, hq.2] at hm
    have hu := p.width_le
    have h := moved_bound (k := 25) ht (n := p.n) (by omega)
      (tm := tm) (by omega) (B := C) (by dsimp [C]; omega)
    omega
  · intro i hi hwidth
    let b := p.bundle m i
    let z := digitReply m p i
    obtain ⟨t,ht,run⟩ := hc (z,b)
    change Prog.Run [] collect
      (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (.node :: ((send z).spell ++ record m p i)))
      t (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (send (p.operands, step m p.operands (p.state m i))).spell) at run
    obtain ⟨tm,hm,mv⟩ := move_in b (send z)
    have hs : size b ≤ 24*p.n+17 := p.bundle_size _ _ hi.le
    have hz : z.length = 2*p.u := hwidth
    have hu := p.width_le
    have grow : size (z,b)+1 ≤ 32*(p.n+1) := by
      change size z + size b + 1 + 1 ≤ _
      rw [size_word, hz]
      omega
    change tm ≤ 42 * size z at hm
    rw [size_word, hz] at hm
    have h := moved_bound ht grow (tm := tm) (by omega) (B := C) (by dsimp [C]; omega)
    refine ⟨1+tm+1+(1+1+1+t), by omega, ?_⟩
    simpa only [b, z, record, Input.bundle, Input.state, Function.iterate_succ_apply']
      using Prog.Run.join mv (Prog.Run.join (push_root _) run)
  · let b := p.bundle m p.count
    obtain ⟨t,ht,run⟩ := he b
    have hs : size b ≤ 24*p.n+17 := p.bundle_size _ _ le_rfl
    have h := cost_bound (k := 25) ht (n := p.n) (by omega) (B := C) (by dsimp [C]; omega)
    exact ⟨t,by omega,run⟩

end ChunkPhases

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkProduct
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Variable-split multiplication as a physical subroutine

The split exponent is an input of the program. The same program implements all
permitted shapes for a given digit multiplier, including ceiling division of
the operand width, preparation of each digit pair, shifted addition, and output
conversion.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkTask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkLoop

theorem answer_spec (m : Operands → Word)
    (correct : ∀ q : EqualWords, bitValue (m q.val) = bitValue q.val.1 * bitValue q.val.2)
    (p : Input) : (answer m p).length = 2*p.n ∧
      bitValue (answer m p) = bitValue p.x * bitValue p.y := by
  apply ChunkLoop.output_exact m _ _ rfl p.same p.positive
  intro x y hx hy
  exact correct ⟨(x,y),hx.trans hy.symm,hx.symm ▸ p.width_pos⟩

end ChunkTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkWhole
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Standalone initialization of a fenced product candidate

A unary width buffer and a chunk-input record are supplied on separate tapes.
Each tape initially has clear endpoint bits. The same finite rule installs
the endpoints and executes the whole candidate at every permitted split.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkWhole

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkControl ChunkLoop ChunkTask

noncomputable section
open Classical

private theorem widen {a b : ℕ} {c : Cmd} {r s : Reg Ltr} (h : ChunkPhases.Runs c a r s)
    (hab : a ≤ b) : ChunkPhases.Runs c b r s := by
  obtain ⟨t, ht, run⟩ := h
  exact ⟨t, ht.trans hab, run⟩

theorem raw_driver :
    ∃ (d : Driver) (C : ℕ), ∀ (m : Operands → Word) (p : Input), (answer m p).length = 2*p.n →
      ChunkPhases.Calls d.load d.test d.prepare d.collect d.emit C m p ((answer m p).map Ltr.bit) := by
  obtain ⟨load,test,prepare,collect,emit,C,ctl⟩ := ChunkPhases.controllers
  refine ⟨⟨load,test,prepare,collect,emit.join Schoolbook.unloadCmd⟩, C+32, ?_⟩
  intro m p hlen
  have small : C*(p.n+1) ≤ (C+32)*(p.n+1) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨widen (ctl m p).load_run small, fun t h => widen ((ctl m p).test_run t h) small,
    fun t h => widen ((ctl m p).prepare_run t h) small,
    fun t h w => widen ((ctl m p).collect_run t h w) small, ?_⟩
  obtain ⟨t, ht, run⟩ := (ctl m p).emit_run
  have tail := Schoolbook.unload_run (answer m p) []
  refine ⟨_, ?_, Prog.Run.join run tail⟩
  rw [hlen, Nat.add_mul]
  omega

end
end ChunkWhole

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingPhases
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Raw digit-call interface for the fenced multiplier

The controller places delimiter-separated MSF digits on register one. A
returned MSF bit stream is encoded there before the accumulation phase. The
fixed conversions charge every bit and preserve the record on register zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingPhases

open IntegerMultiplication IntegerMultiplication.Code
open Schoolbook (raw)

open _root_.OAI.Computability.IntegerMultiplication.Interface (Does.br)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Does.push)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Does.pop)

private theorem unparseFirst_run (x y : List Bool) (E : Env) :
    Prog.Run (unparseFirst::E) unparseFirst (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw ((send x).spell ++ (send y).spell))
      (13+12*(x.length+y.length)) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (x.map Ltr.bit ++ .sep :: y.map Ltr.bit)) := by
  induction x with
  | nil =>
    change Prog.Run _ unparseFirst (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (.bit false :: (send y).spell)) (13+12*(0+y.length))
      (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (.sep :: y.map Ltr.bit))
    rw [show 13+12*(0+y.length) = 1+(1+1+1+(1+(6+12*y.length)+1+1)) by omega]
    apply Does.br (.bit false)
    exact Prog.Run.join (Schoolbook.unload_run y _) (Does.push ..)
  | cons b x ih =>
    have loop := Prog.Run.again (i:=0) (Γ:=unparseFirst::E) (c:=unparseFirst) (by simp) ih
    have run := Prog.Run.join loop (Does.push _ (Ltr.bit b) _)
    rw [List.length_cons]
    rw [show 13+12*(x.length+1+y.length) =
      1+(1+1+1+(1+(1+1+1+(1+(1+(13+12*(x.length+y.length)))+1+1)))) by omega]
    apply Does.br .node
    apply Does.br (.bit b)
    exact run

theorem unparsePair_run (x y : List Bool) (E : Env) :
    Prog.Run E unparsePair (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (send (x,y)).spell) (17+12*(x.length+y.length))
      (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (x.map Ltr.bit ++ .sep :: y.map Ltr.bit)) := by
  rw [show 17+12*(x.length+y.length) = 1+1+1+(1+(13+12*(x.length+y.length))) by omega]
  exact Prog.Run.join (Does.pop _ .node _) (Prog.Run.tie (unparseFirst_run x y E))


open IntegerMultiplication.Bits ChunkTask ChunkLoop
open ChunkPhases (input record digitQuery digitReply output Runs Bundle)

open _root_.OAI.Computability.IntegerMultiplication.Interface (codeY)
open _root_.OAI.Computability.IntegerMultiplication.Interface (inList_cost)
open _root_.OAI.Computability.IntegerMultiplication.Interface (Ybase)

theorem parseWord_run (z : Word) (e : Env) :
    Prog.Run e parseWord (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (z.map Ltr.bit)) (6+11*z.length) (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (send z).spell) := by
  have h := inList_cost _ _ [] [] 5 e (Ybase e) z
  rw [show 6+11*z.length = 1+(11*z.length+5) by omega]
  apply Prog.Run.tie (c := codeY)
  change Prog.Run (codeY :: e) codeY (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (z.map Ltr.bit ++ [])) _ (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw ((send z).spell ++ [])) at h
  simpa only [List.append_nil] using h

private theorem lift_slot {c : Cmd} {x y : List Ltr} {t : ℕ} (b : Bundle)
    (h : Prog.Run [] c (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw x) t (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw y)) :
    Prog.Run [] (c.rename Nat.succ) (slot b x) t (slot b y) := by
  simpa only [slot, List.map_nil, ChunkCalleeSpace.paint_succ_raw] using
    h.rename Nat.succ_injective (_root_.OAI.Computability.NearSquareRoot.Schoolbook.raw (send b).spell)

theorem unparse_digit (b : Bundle) (q : Operands) :
    Prog.Run [] (unparsePair.rename Nat.succ) (ChunkPhases.frame b (send q))
      (17+12*(q.1.length+q.2.length)) (slot b (request q)) :=
  lift_slot b (unparsePair_run q.1 q.2 [])

theorem parse_digit (b : Bundle) (z : Word) :
    Prog.Run [] (parseWord.rename Nat.succ) (slot b (z.map Ltr.bit))
      (6+11*z.length) (ChunkPhases.frame b (send z)) :=
  lift_slot b (parseWord_run z [])

theorem adapt {load test prep collect emit : Cmd} {C : ℕ} {m : Operands → Word}
    {p : Input} {result : List Ltr} (h : ChunkPhases.Calls load test prep collect emit C m p result) :
    Calls load test (prep.join (unparsePair.rename Nat.succ))
      ((parseWord.rename Nat.succ).join collect) emit (C+32) m p result := by
  have small : C*(p.n+1) ≤ (C+32)*(p.n+1) := Nat.mul_le_mul_right _ (by omega)
  have widen {src dest c} (hr : Runs c (C*(p.n+1)) src dest) :
      Runs c ((C+32)*(p.n+1)) src dest := by
    obtain ⟨t,ht,hr⟩ := hr
    exact ⟨t,ht.trans small,hr⟩
  refine ⟨widen h.load_run, fun i hi => widen (h.test_run i hi), ?_, ?_, widen h.emit_run⟩
  · intro i hi
    obtain ⟨t,ht,hr⟩ := h.prepare_run i hi
    have rest := unparse_digit (p.bundle m i) (digitQuery m p i)
    refine ⟨_, ?_, hr.join rest⟩
    have hq := p.query_width m i
    have := p.width_le
    rw [digitQuery, hq.1,hq.2, Nat.add_mul]
    omega
  · intro i hi hwidth
    obtain ⟨t,ht,hr⟩ := h.collect_run i hi hwidth
    have first := parse_digit (p.bundle m i) (digitReply m p i)
    refine ⟨_, ?_, first.join hr⟩
    have := p.width_le
    rw [hwidth,Nat.add_mul]
    omega

end StagingPhases

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingRaw
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingPhases

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open ChunkLoop ChunkTask

/-- A single fixed controller stages literal digit pairs and emits literal product bits. -/
theorem raw_controllers :
    ∃ (d : ChunkControl.Driver) (C : ℕ), ∀ (m : Operands → Word) (p : Input),
      (answer m p).length = 2*p.n →
      Calls d.load d.test d.prepare d.collect d.emit C m p ((answer m p).map Ltr.bit) := by
  obtain ⟨d,C,ctl⟩ := ChunkWhole.raw_driver
  exact ⟨⟨d.load,d.test,d.prepare.join (unparsePair.rename Nat.succ),
    (parseWord.rename Nat.succ).join d.collect,d.emit⟩,C+32,fun m p h => adapt (ctl m p h)⟩

end StagingPhases

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the common fenced controller to the effective literal digit family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingLiteral

open IntegerMultiplication TM Code Bits Filter
open ChunkControl (Driver)
open ChunkTask ChunkLoop ChunkPhases

private theorem digits_correct : StagingProduct.Multiplies Lea.answer := fun a => Lea.value_answer a.property.1

/-- The controller and all data and tape types are selected before the
effective family of programs. -/
theorem controller : ∃ (d : Driver) (C : ℕ), Spec d C := by
  obtain ⟨d,C,ctl⟩ := StagingPhases.raw_controllers
  exact ⟨d,C,fun p => ctl Lea.answer p (answer_spec Lea.answer digits_correct p).1⟩

end StagingLiteral

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleArithmeticRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnFinite _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Releasing calibrated arithmetic source files as one uniform multiplier -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate
open GeneratorSyntax CommonAlphabet Filter
noncomputable section

/-- Effective arithmetic files with a common source-register bound yield the
literal uniform multiplication theorem once one fixed tuple attains each requested
clock and uses linear space. The finite law does not test these comparisons.
Index zero runs schoolbook multiplication on the same public input and output banks. -/
theorem ArenaFiles.uniformMultiplicationSpec {T S : ℕ → ℕ → ℕ}
    (f : ArenaFiles T S) (calibration : Calibrated T S) : UniformMultiplicationSpec := by
  classical
  let a := f.positiveSlots
  obtain ⟨d,C,ctl⟩ := StagingLiteral.controller
  let I := Option (Pack.FixedTapes a.registers)
  let B := StagingProtection.Cell d
  let J := StagingFallback.Axes d I
  let _ : Fintype J := Fintype.ofFinite J
  let Y := Universal.Tag B J
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Nonempty Y := ⟨.origin⟩
  obtain ⟨M,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Fintype.card_pos (α := Y)))
  let enum : Y ≃ Fin (M+1) := (Fintype.equivFin Y).trans (finCongr hm)
  obtain ⟨_,_,_,digits⟩ := a.digits_q684
  choose E _ all using digits
  let Tr (i n : ℕ) := E i*(T i.pred n+n+1)
  let Sr (i n : ℕ) := E i*(S i.pred n+n+1)
  have good (h : ℕ) : ∃ (j L : ℕ) (A : ℝ), 0 ≤ A ∧
      (∀ᶠ n : ℕ in atTop, Sr (j+1) n ≤ L*(n+1)) ∧
      ∀ᶠ n : ℕ in atTop, (Tr (j+1) n : ℝ) ≤ A*n*logScale n^((1:ℝ)/2+1/(h+2:ℝ)) := by
    obtain ⟨j,A,L,hA,ht,hs⟩ := calibration.digit_bounds E h
    exact ⟨j,L,A,hA,hs,ht⟩
  exact (Generator.Staged.arenaPrograms a d C).uniformMultiplicationSpec_q684
    (StagingFallback.ports d I) enum (Generator.Staged.arenaPrograms_effective_q684 a d C enum)
    (Generator.Staged.comparisons_q684 d C ctl a.digitStates a.digitRule a.digitStart Tr Sr all good)

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateRowRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The independent tape-machine specification from physical array kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate
open IntegerMultiplication Code DigitPacking FixedPoint FixedLayer Filter

/-- The four physical kernel families are valid at every tuple. Good tuples,
which may be chosen non-effectively for each requested exponent, control the
speed and visited cells of a single scheduled machine on all positive inputs. -/
theorem uniformMultiplicationSpec_of_row_guesses {P : Type} [Primcodable P] [Inhabited P]
    (K : P → ℕ) (hK : Computable K) (hN : ∀ p, 2 ≤ K p)
    (hv : ∀ p (i : LargeInput (K p)), Directory i.val.width)
    (hd : ∀ p (i : LargeInput (K p)), 4 ≤ (box i.val.width).length)
    (hk : ∀ p (i : LargeInput (K p)), 1024 ≤ addressBits i.val.width)
    (A routeTick rowTick : P → ℕ → ℕ) (ha : ∀ p n, n ≤ A p n)
    (lin : ∀ p (i : LargeInput (K p)), A p i.val.width ≤ rowTick p i.val.width)
    (hl : ∀ p (i : LargeInput (K p)), phaseClock i.val.width ≤ rowTick p i.val.width)
    (crt : EffectiveCRTAt K A routeTick (fun p i => route (hv p i)))
    (undo : EffectiveCRTAt K A routeTick (fun p i => afterInverseCRT (hv p i)))
    (perm : ∀ dir : Bool, EffectiveImplementsAt (fun p (i : LargeInput (K p)) => i.val.width) hv
      (fun _ _ => dir) hd A rowTick .permutation)
    (walsh : ∀ dir : Bool, EffectiveImplementsAt (fun p (i : LargeInput (K p)) => i.val.width) hv
      (fun _ _ => dir) hd A rowTick .walsh)
    (good : ∀ j : ℕ, ∃ p : P, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < (1:ℝ)/2+1/(j+2:ℝ) ∧
      (∃ L : ℕ, ∀ᶠ n in atTop, A p n ≤ L*(n+1)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (routeTick p n : ℝ) ≤ C*n*logScale n^((1:ℝ)/2+1/(j+2:ℝ))) ∧
      RowClock ρ (rowTick p)) : UniformMultiplicationSpec := by
  let e := decodeParameter P
  obtain ⟨files⟩ := arenaFiles_of_rows_q684 e (decodeParameter_primrec P).to_comp K hK hN hv hd hk
    A routeTick rowTick ha lin hl crt undo perm walsh
  exact files.uniformMultiplicationSpec
    (calibrated_of_row_guesses e (decodeParameter_surjective P) routeTick rowTick A good)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common accounting function for the emitted fixed-candidate stages -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget
open IntegerMultiplication FixedCandidate FixedLayer SynchronizedLayers Filter
open DigitPacking IntegerMultiplication.Code EffectiveBoundedTask

private theorem le_sumAt {L P : Type*} (stages : List L) {l : L} (hl : l ∈ stages)
    (f : L → P → ℕ → ℕ) (p : P) (n : ℕ) : f l p n ≤ sumAt stages f p n := by
  induction stages with
  | nil => simp at hl
  | cons a t ih =>
    rcases List.mem_cons.mp hl with eq | mem
    · subst a; simp [sumAt]
    · exact (ih mem).trans (Nat.le_add_left ..)

theorem common_bounds {L P : Type*} (stages : List L) (s t : L → P → ℕ → ℕ) (p : P) (n : ℕ) :
    n ≤ commonArena stages s p n ∧ commonArena stages s p n ≤ commonClock stages s t p n ∧
      phaseClock n ≤ commonClock stages s t p n := by
  unfold commonArena commonClock
  exact ⟨Nat.le_add_right .., (Nat.le_add_right ..).trans (Nat.le_add_right ..),
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)⟩

theorem individual_bounds {L P : Type*} (stages : List L) {l : L} (hl : l ∈ stages)
    (s t : L → P → ℕ → ℕ) (p : P) (n : ℕ) :
    s l p n ≤ commonArena stages s p n ∧ t l p n ≤ commonClock stages s t p n :=
  ⟨(le_sumAt stages hl s p n).trans (Nat.le_add_left ..),
   (le_sumAt stages hl t p n).trans (Nat.le_add_left ..)⟩

private theorem linear_add {f g : ℕ → ℕ} (hf : LinearArena f) (hg : LinearArena g) :
    LinearArena (fun n => f n+g n) := by
  obtain ⟨C,c⟩ := hf
  obtain ⟨D,d⟩ := hg
  refine ⟨C+D,?_⟩
  filter_upwards [c,d] with n h k
  exact (Nat.add_le_add h k).trans_eq (Nat.add_mul ..).symm

private theorem sum_linear {L P : Type*} (stages : List L) (s : L → P → ℕ → ℕ) (p : P)
    (hs : ∀ l ∈ stages, LinearArena (s l p)) : LinearArena (sumAt stages s p) := by
  induction stages with
  | nil => exact ⟨0,Eventually.of_forall fun n => by simp [sumAt]⟩
  | cons a tail ih =>
    exact linear_add (hs a (List.mem_cons_self ..)) (ih (fun l h => hs l (List.mem_cons_of_mem _ h)))

theorem common_linear {L P : Type*} (stages : List L) (s : L → P → ℕ → ℕ) (p : P)
    (hs : ∀ l ∈ stages, LinearArena (s l p)) : LinearArena (commonArena stages s p) :=
  linear_add (f := id) ⟨1,Eventually.of_forall fun n => by simp⟩ (sum_linear stages s p hs)

private theorem row_mono {ρ : ℝ} {f g : ℕ → ℕ} (hf : RowClock ρ f) (hg : ∀ᶠ n in atTop, g n ≤ f n) :
    RowClock ρ g := by
  obtain ⟨B,pos,l,h⟩ := hf
  refine ⟨B,pos,l,?_⟩
  filter_upwards [h,hg] with n h hn
  exact (Nat.cast_le.mpr hn).trans h

private theorem linear_clock {ρ : ℝ} (hr : 0 ≤ ρ) {s : ℕ → ℕ} (linear : LinearArena s) :
    RowClock ρ s := by
  obtain ⟨C,hC⟩ := linear
  obtain ⟨B,pos,l,cost⟩ := RowClock.linear hr
  refine ⟨(2*C)*B,by positivity,l,?_⟩
  filter_upwards [hC,cost,eventually_ge_atTop (1:ℕ)] with n hn hc positive
  have bound := hn.trans (Nat.mul_le_mul_left C (show n+1 ≤ 2*n by omega))
  have natBound : s n ≤ (2*C)*n := bound.trans_eq (by ring)
  have scaled : (s n:ℝ) ≤ (2*C:ℕ)*(n:ℝ) := by exact_mod_cast natBound
  calc
    _ ≤ (2*C:ℕ)*(n:ℝ) := scaled
    _ ≤ (2*C:ℕ)*integerBudget B 0 ρ l 0 n := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by unfold integerBudget; push_cast <;> ring

private theorem sum_clock {L P : Type*} (stages : List L) (t : L → P → ℕ → ℕ) (p : P) {ρ : ℝ}
    (hr : 0 ≤ ρ) (ht : ∀ l ∈ stages, RowClock ρ (t l p)) : RowClock ρ (sumAt stages t p) := by
  induction stages with
  | nil => exact row_mono (RowClock.linear hr) (Eventually.of_forall fun n => by simp [sumAt])
  | cons a tail ih =>
    exact (ht a (List.mem_cons_self ..)).add (ih (fun l h => ht l (List.mem_cons_of_mem _ h)))

/-- The eventual resource estimates concern just the selected good tuple. All of
the same functions still bound their exact executable on every other tuple. -/
theorem common_good {L P : Type*} (stages : List L) (s t : L → P → ℕ → ℕ) (p : P) {ρ : ℝ}
    (hr : 0 ≤ ρ) (hs : ∀ l ∈ stages, LinearArena (s l p)) (ht : ∀ l ∈ stages, RowClock ρ (t l p)) :
    LinearArena (commonArena stages s p) ∧ RowClock ρ (commonClock stages s t p) := by
  have area := common_linear stages s p hs
  exact ⟨area,((linear_clock hr area).add (phaseClock_bound hr)).add (sum_clock stages t p hr ht)⟩

/-- Widen a row's two certified resource functions simultaneously, leaving its
file and resulting array fixed. -/
theorem promote_row {P : Type} [Primcodable P] {I : P → Type} (n : ∀ p, I p → ℕ)
    (hv : ∀ p i, Directory (n p i)) (dir : ∀ p, I p → Bool)
    (hd : ∀ p i, 4 ≤ (box (n p i)).length) (kind : Kind) {L : Type*}
    (stages : List L) {l : L} (hl : l ∈ stages) (s t : L → P → ℕ → ℕ)
    (run : EffectiveImplementsAt n hv dir hd (s l) (t l) kind) :
    EffectiveImplementsAt n hv dir hd (commonArena stages s) (commonClock stages s t) kind := by
  obtain ⟨y,cmd,err⟩ := run
  exact ⟨y,cmd.mono (fun p e => (individual_bounds stages hl s t p (n p e.val.instanceIndex)).2)
    (fun p e => (individual_bounds stages hl s t p (n p e.val.instanceIndex)).1),err⟩

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalKernelProfiles
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Combining the actual time and space profiles of the six transport programs

Both CRT directions are run once at each multiplication. Within each Fourier
word the per-row clock covers its permutation and Walsh directions. A full
CRT time bound is therefore kept out of the per-row clock. Peak space can be
shared by all six programs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code DigitPacking FixedPoint FixedLayer SynchronizedLayers
  SynchronizedPermutationBudget Filter

namespace TransportKind

theorem mem_all (k : TransportKind) : k ∈ all := by
  cases k with
  | crt b => cases b <;> decide
  | permutation b => cases b <;> decide
  | walsh b => cases b <;> decide

end TransportKind

theorem RouteBound.add {γ : ℝ} {f g : ℕ → ℕ} (hf : RouteBound γ f) (hg : RouteBound γ g) :
    RouteBound γ (fun n => f n+g n) := by
  obtain ⟨C,hC,fc⟩ := hf
  obtain ⟨D,hD,gc⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [fc,gc] with n a b
  push_cast
  calc
    _ ≤ _ := add_le_add a b
    _ = _ := by ring

set_option maxHeartbeats 2200000 in
/-- Assemble the common tape machine from independently costed transport
files. The joint good tuple can be selected non-effectively in this estimate
because all tuple files are already executed by the same effective scheduler. -/
theorem uniform_of_profiles {P : Type} [Primcodable P] [Inhabited P]
    (K : P → ℕ) (hK : Computable K) (hN : ∀ p,2 ≤ K p)
    (hv : ∀ p (i : LargeInput (K p)), Directory i.val.width)
    (hd : ∀ p (i : LargeInput (K p)),4 ≤ (box i.val.width).length)
    (hk : ∀ p (i : LargeInput (K p)),1024 ≤ addressBits i.val.width)
    (space time : TransportKind → P → ℕ → ℕ)
    (crt : EffectiveCRTAt K (space (.crt false)) (time (.crt false)) (fun p i => route (hv p i)))
    (undo : EffectiveCRTAt K (space (.crt true)) (time (.crt true)) (fun p i => afterInverseCRT (hv p i)))
    (perm : ∀ d, EffectiveImplementsAt (fun p (i : LargeInput (K p)) => i.val.width) hv (fun _ _ => d) hd
      (space (.permutation d)) (time (.permutation d)) .permutation)
    (walsh : ∀ d, EffectiveImplementsAt (fun p (i : LargeInput (K p)) => i.val.width) hv (fun _ _ => d) hd
      (space (.walsh d)) (time (.walsh d)) .walsh)
    (good : ∀ j : ℕ, ∃ p : P, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < (1:ℝ)/2+1/(j+2:ℝ) ∧
      (∀ b, LinearArena (space b p)) ∧
      (∀ d,RouteBound ((1:ℝ)/2+1/(j+2:ℝ)) (time (.crt d) p)) ∧
      (∀ d,RowClock ρ (time (.permutation d) p)) ∧ (∀ d,RowClock ρ (time (.walsh d) p))) :
    UniformMultiplicationSpec := by
  let tags := TransportKind.all
  let tick := TransportKind.perRow time
  let A := commonArena tags space
  let u := commonClock tags space tick
  let v (p : P) (n : ℕ) := time (.crt false) p n + time (.crt true) p n
  have prices (k : TransportKind) (p : P) (n : ℕ) :=
    individual_bounds tags (TransportKind.mem_all k) space tick p n
  apply uniformMultiplicationSpec_of_row_guesses K hK hN hv hd hk A v u
    (fun p n => (common_bounds tags space tick p n).1)
    (fun p i => (common_bounds tags space tick p i.val.width).2.1)
    (fun p i => (common_bounds tags space tick p i.val.width).2.2)
  · exact crt.mono (fun _ _ => Nat.le_add_right ..) (fun p e => (prices (.crt false) p e.1.val.width).1)
  · exact undo.mono (fun _ _ => Nat.le_add_left ..) (fun p e => (prices (.crt true) p e.1.val.width).1)
  · intro d
    exact promote_row _ hv _ hd .permutation tags (TransportKind.mem_all (.permutation d)) space tick (perm d)
  · intro d
    exact promote_row _ hv _ hd .walsh tags (TransportKind.mem_all (.walsh d)) space tick (walsh d)
  · intro j
    obtain ⟨p,ρ,hρ,lt,lin,r,pm,w⟩ := good j
    have rt (b : TransportKind) : RowClock ρ (tick b p) := by
      cases b with
      | crt d => exact ⟨0,le_rfl,0,Eventually.of_forall (fun n => by simp [tick,TransportKind.perRow,integerBudget])⟩
      | permutation d => exact pm d
      | walsh d => exact w d
    obtain ⟨hs,ht⟩ := common_good tags space tick p hρ (fun b _ => lin b) (fun b _ => rt b)
    exact ⟨p,ρ,hρ,lt,hs,(r false).add (r true),ht⟩

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedPhysicalKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical recursive Walsh execution for the selected literal templates

The arity, bank width, rounded update and recursive-call saving in the tape
bound all refer to the same parsed template. The arithmetic correctness
cutoff is computed from the actual code file.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open PhysicalWalshNode PhysicalWalsh.Pieces

theorem midpoint_bounds (j : ℕ) : 1/2 < Generator.midExponent j ∧ Generator.midExponent j ≤ 1 := by
  constructor
  ·
    unfold Generator.midExponent
    have h : 0 < 1/(2*((j:ℝ)+2)) := by positivity
    linarith
  ·
    unfold Generator.midExponent
    have h : 1/(2*((j:ℝ)+2)) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    linarith

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedKernelProfiles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The six physical source files on the common effective parameter tuple

The scheduler enumerates every tuple. Eventual inequalities on the three
reserve parameters serve to identify one simultaneous comparison for each
requested exponent. They do not enter its executable control.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Code DigitPacking FixedPoint FixedLayer
  SynchronizedLayers SynchronizedPermutationBudget Filter KernelPass.ComputableSyntax

theorem EventuallyReserves.and {j : ℕ} {P Q : Guess → Prop}
    (hp : EventuallyReserves j P) (hq : EventuallyReserves j Q) :
    EventuallyReserves j (fun p => P p ∧ Q p) := by
  filter_upwards [hp,hq] with a aP aQ
  filter_upwards [aP,aQ] with b bP bQ
  exact bP.and bQ

theorem EventuallyReserves.of_forall {j : ℕ} {P : Guess → Prop} (h : ∀ a b d,P (j,a,b,d)) :
    EventuallyReserves j P :=
  Eventually.of_forall (fun a => Eventually.of_forall fun b => Eventually.of_forall fun d => h a b d)

theorem EventuallyReserves.mono {j : ℕ} {P Q : Guess → Prop}
    (hp : EventuallyReserves j P) (h : ∀ p,P p → Q p) : EventuallyReserves j Q := by
  filter_upwards [hp] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with d hd
  exact h (j,a,b,d) hd

theorem EventuallyReserves.choose {j : ℕ} {P : Guess → Prop} (h : EventuallyReserves j P) :
    ∃ p : Guess, exponent p = j ∧ P p := by
  obtain ⟨a,ha⟩ := h.exists
  obtain ⟨b,hb⟩ := ha.exists
  obtain ⟨d,hd⟩ := hb.exists
  exact ⟨(j,a,b,d),rfl,hd⟩

private theorem allReserves {L : Type} {j : ℕ} (l : List L) (P : L → Guess → Prop)
    (h : ∀ k ∈ l, EventuallyReserves j (P k)) :
    EventuallyReserves j (fun p => ∀ k ∈ l, P k p) := by
  induction l with
  | nil => exact .of_forall (fun _ _ _ k hk => (List.not_mem_nil hk).elim)
  | cons k tail ih =>
    have rest := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ((h k (List.mem_cons_self ..)).and rest).mono (fun p good b hb => by
      rcases List.mem_cons.mp hb with rfl|h'
      · exact good.1
      · exact good.2 b h')

/-- A finite intersection provides a tuple at which both CRT and both
transform directions attain their certified budgets simultaneously. -/
theorem uniform_of_procedures_q684_oai (degree : ℕ) (procedures : ∀ k, Nonempty (Procedure degree k)) :
    UniformMultiplicationSpec := by
  classical
  let f k := (procedures k).some
  apply uniform_of_profiles (inputCut degree) (inputCut_computable _) (inputCut_ge_two _)
    (directory degree) (axes degree) (width degree)
    (fun k => (f k).arena) (fun k => (f k).clock)
  · exact (f (.crt false)).run
  · exact (f (.crt true)).run
  · exact fun d => (f (.permutation d)).run
  · exact fun d => (f (.walsh d)).run
  · intro j
    let P (k : TransportKind) (p : Guess) := LinearArena ((f k).arena p) ∧ GoodClock k j ((f k).clock p)
    obtain ⟨p,_,hs⟩ := (allReserves TransportKind.all P (fun k _ => (f k).good j)).choose
    have hp (k : TransportKind) := hs k (TransportKind.mem_all k)
    have lt : Generator.midExponent j < (1:ℝ)/2+1/(j+2:ℝ) := by
      unfold Generator.midExponent
      gcongr
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    exact ⟨p,Generator.midExponent j,(by linarith [(midpoint_bounds j).1]),lt,fun k => (hp k).1,
      fun d => (hp (.crt d)).2,fun d => (hp (.permutation d)).2,fun d => (hp (.walsh d)).2⟩

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.uniform_of_procedures_q684_oai := @OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.uniform_of_procedures_q684_oai
