-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.computable_correctFactor_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:07:36.247513+00:00
-- url     : https://prove2.me/submissions/18176d93-b72f-44c4-a49c-e906596ac343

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
import Definitions.hex_75.hex_44.Def_OAIQ684N020

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective list folds for parameterized P192 program generation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication

variable {X B S : Type} [Primcodable X] [Primcodable B] [Primcodable S]

/-- Right-fold a computably generated sequence, allowing the accumulator update
to depend on the family parameter and to perform an arbitrary total computation. -/
theorem computable_foldr {l : X → List B} {z : X → S} {f : X → B × S → S}
    (hl : Computable l) (hz : Computable z) (hf : Computable₂ f) :
    Computable fun x => (l x).foldr (fun b s => f x (b,s)) (z x) := by
  let step (x : X) (ns : ℕ × S) : S :=
    Option.casesOn ((l x)[(l x).length - (ns.1+1)]?) ns.2 (fun b => f x (b,ns.2))
  have len := Computable.list_length.comp hl
  have hs : Computable₂ step := by
    let j : X × ℕ × S → ℕ := fun v => (l v.1).length - (v.2.1+1)
    have hj : Computable j := Primrec.nat_sub.to_comp.comp (len.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
    apply Computable.option_casesOn (Computable.list_getElem?.comp (hl.comp Computable.fst) hj)
      (Computable.snd.comp Computable.snd)
    exact hf.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have run := Computable.nat_rec len hz hs
  apply run.of_eq
  intro x
  have partialRun (n : ℕ) (h : n ≤ (l x).length) :
      Nat.rec (z x) (fun j acc => step x (j,acc)) n =
        ((l x).drop ((l x).length-n)).foldr (fun b s => f x (b,s)) (z x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hj : (l x).length - (n+1) < (l x).length := by omega
      have eq : (l x).length - (n+1) + 1 = (l x).length - n := by omega
      rw [List.drop_eq_getElem_cons hj, eq]
      simp [step, List.getElem?_eq_getElem hj, ih (by omega)]
  simpa only [Nat.sub_self, List.drop_zero] using partialRun (l x).length le_rfl

theorem computable_map {l : X → List B} {f : X → B → S}
    (hl : Computable l) (hf : Computable₂ f) :
    Computable fun x => (l x).map (f x) := by
  have step : Computable₂ (fun x (v : B × List S) => f x v.1 :: v.2) :=
    Computable.list_cons.comp (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  apply (computable_foldr (z := fun _ => []) hl (Computable.const []) step).of_eq
  intro x
  induction l x <;> simp_all

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem primrec_words {A : Type*} [Primcodable A] : Primrec₂ (@words A) := by
  let step (a : List A) (v : ℕ × List (List A)) :=
    a.flatMap fun k => v.2.map (k :: ·)
  have hs : Primrec₂ step := by
    change Primrec fun v : List A × (ℕ × List (List A)) => step v.1 v.2
    apply Primrec.list_flatMap Primrec.fst
    change Primrec fun v : (List A × (ℕ × List (List A))) × A => v.1.2.2.map (v.2 :: ·)
    apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  refine (Primrec.nat_rec (Primrec.const ([[]] : List (List A))) hs).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun v => step a (n,v)) ih

theorem primrec_dot {c w : X → List ℕ} {n : X → ℕ}
    (hc : Primrec c) (hw : Primrec w) (hn : Primrec n) :
    Primrec fun x => dot (c x) (w x) (n x) := by
  let step (x : X) (v : ℕ × ℕ) := v.2 + (c x).getD v.1 0 * (w x).getD v.1 0
  have hs : Primrec₂ step := by
    change Primrec fun v : X × (ℕ × ℕ) => step v.1 v.2
    exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) <| Primrec.nat_mul.comp
      ((Primrec.list_getD 0).comp (hc.comp .fst) (Primrec.fst.comp Primrec.snd))
      ((Primrec.list_getD 0).comp (hw.comp .fst) (Primrec.fst.comp Primrec.snd))
  have he (x : X) (i : ℕ) : i.rec 0 (fun i s => step x (i,s)) = dot (c x) (w x) i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (fun s => step x (i,s)) ih
  exact ((Primrec.nat_rec (Primrec.const 0) hs).comp Primrec.id hn).of_eq fun x => he x (n x)

theorem primrec_matrixRows {p n : X → ℕ} {matrix : X → List (List ℕ)}
    (hp : Primrec p) (hn : Primrec n) (hm : Primrec matrix) :
    Primrec (fun x => matrixRows (p x) (n x) (matrix x)) := by
  apply Primrec.list_map (primrec_words.comp (Primrec.list_range.comp hp) hn)
  change Primrec fun v : X × List ℕ => (v.2,(matrix v.1).map fun c => dot c v.2 (n v.1) % p v.1)
  apply Primrec.snd.pair
  apply Primrec.list_map (hm.comp Primrec.fst)
  change Primrec fun v : (X × List ℕ) × List ℕ => dot v.2 v.1.2 (n v.1.1) % p v.1.1
  exact Primrec.nat_mod.comp (primrec_dot Primrec.snd (Primrec.snd.comp Primrec.fst)
    (hn.comp (Primrec.fst.comp Primrec.fst))) (hp.comp (Primrec.fst.comp Primrec.fst))

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableSpelling
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective spellings of literal bank tables

Control generation uses the P192 four-letter alphabet. These formulas give the
actual spelling of each generated tree, including the terminator of every nested
forest. The emitted ROM can therefore consume numerical lists directly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code

private theorem spelling_numeral_succ (n : ℕ) :
    spelling (numeral (n+1)) = 2 :: 0 :: spelling (numeral n) := by
  rw [numeral,tally_succ,send_cons,spelling_fork]
  rfl

theorem primrec_spelling_numeral : Primrec (fun a => spelling (numeral a)) := by
  let step (_ : Unit) (v : ℕ × List ℕ) := 2 :: 0 :: v.2
  have hs : Primrec₂ step :=
    (Primrec.list_cons.comp (Primrec.const 2) <| Primrec.list_cons.comp
      (Primrec.const 0) (Primrec.snd.comp Primrec.snd)).to₂
  have he (i : ℕ) : i.rec [0] (fun i s => step () (i,s)) = spelling (numeral i) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (congrArg (fun s => 2::0::s) ih).trans (spelling_numeral_succ i).symm
  exact ((Primrec.nat_rec (Primrec.const [0]) hs).comp (Primrec.const ()) Primrec.id).of_eq he

theorem primrec_spelling_numeralWord : Primrec (fun w => spelling (numeralWord w)) := by
  let step (_ : List ℕ) (v : ℕ × List ℕ) := 2 :: spelling (numeral v.1) ++ v.2
  have hs : Primrec₂ step :=
    (Primrec.list_cons.comp (Primrec.const 2) <| Primrec.list_append.comp
      (primrec_spelling_numeral.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  apply (Primrec.list_foldr Primrec.id (Primrec.const [0]) hs).of_eq
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    simpa only [id_eq,List.foldr_cons,step,numeralWord,Task.forest_cons,spelling_fork] using
      congrArg (fun s => 2 :: spelling (numeral a) ++ s) ih

variable {X : Type*} [Primcodable X]

theorem primrec_spelled_matrixTable {p n : X → ℕ} {matrix : X → List (List ℕ)}
    (hp : Primrec p) (hn : Primrec n) (hm : Primrec matrix) :
    Primrec (fun x => spelledTable (matrixTable (p x) (n x) (matrix x))) := by
  simp only [spelledTable,matrixTable,List.map_map,Function.comp_def]
  apply Primrec.list_map (primrec_matrixRows hp hn hm)
  exact ((primrec_spelling_numeralWord.comp (Primrec.fst.comp Primrec.snd)).pair
    (primrec_spelling_numeralWord.comp (Primrec.snd.comp Primrec.snd))).to₂

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling arbitrary effective finite bank operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable
open IntegerMultiplication IntegerMultiplication.Code
variable {X : Type} [Primcodable X]

/-- Spelling a forest over an effective alphabet is uniform in the letter
encoding, including when the alphabet or its representation varies. -/
theorem computable_spelling_forest {A : Type} [Primcodable A]
    {letter : X → A → Tree} (hl : Computable₂ fun x a => spelling (letter x a)) :
    Computable₂ fun x w => spelling (Task.forest (letter x) w) := by
  let step (v : X × List A) (u : A × List ℕ) := 2 :: spelling (letter v.1 u.1) ++ u.2
  have hs : Computable₂ step :=
    (Computable.list_cons.comp (Computable.const 2) <| Computable.list_append.comp
      (hl.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  show Computable fun v : X × List A => spelling (Task.forest (letter v.1) v.2)
  apply (GeneratorSyntax.computable_foldr Computable.snd (Computable.const [0]) hs).of_eq
  intro v
  rcases v with ⟨x,w⟩
  induction w with
  | nil => rfl
  | cons a w ih =>
    simpa only [List.foldr_cons,step,Task.forest_cons,spelling_fork] using
      congrArg (fun s => 2 :: spelling (letter x a) ++ s) ih

/-- Arbitrary varying finite functions compile by direct enumeration provided
their alphabet, arity, symbol code and finite-word evaluator are computable. -/
theorem computable_spelled_literal {A : Type} [Primcodable A]
    {alphabet : X → List A} {arity : X → ℕ} {letter : X → A → Tree}
    {result : X → List A → Tree} (ha : Computable alphabet) (hn : Computable arity)
    (hl : Computable₂ fun x a => spelling (letter x a))
    (hr : Computable₂ fun x w => spelling (result x w)) :
    Computable (fun x => spelledTable (literal (alphabet x) (arity x) (letter x) (result x))) := by
  simp only [spelledTable,literal,List.map_map,Function.comp_def]
  apply GeneratorSyntax.computable_map (primrec_words.to_comp.comp ha hn)
  change Computable fun v : X × List A => (_, _)
  exact (show Computable (fun v : X × List A => spelling (Task.forest (letter v.1) v.2)) from
    computable_spelling_forest hl).pair hr

/-- The coefficient matrix may be obtained by an unbounded, terminating search. -/
theorem computable_spelled_matrixTable {p n : X → ℕ} {matrix : X → List (List ℕ)}
    (hp : Computable p) (hn : Computable n) (hm : Computable matrix) :
    Computable (fun x => spelledTable (matrixTable (p x) (n x) (matrix x))) := by
  have h : Primrec (fun v : ℕ × ℕ × List (List ℕ) =>
      spelledTable (matrixTable v.1 v.2.1 v.2.2)) :=
    primrec_spelled_matrixTable Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  exact h.to_comp.comp (hp.pair (hn.pair hm))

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

variable {X A : Type} [Primcodable X] [Primcodable A]

theorem computable_spelled_tagged {tags : X → List A} {enc : X → A → Tree}
    {t : X → A → List (Tree × Tree)} (ht : Computable tags)
    (he : Computable₂ fun x a => spelling (enc x a))
    (hm : Computable₂ fun x a => spelledTable (t x a)) :
    Computable fun x => spelledTable (tagged (tags x) (enc x) (t x)) := by
  let row (v : X × A) (w : List ℕ × List ℕ) := (2 :: spelling (enc v.1 v.2) ++ w.1, w.2)
  have hr : Computable₂ row :=
    (Computable.pair (Computable.list_cons.comp (Computable.const 2) (Computable.list_append.comp
      (he.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
      (Computable.fst.comp Computable.snd))) (Computable.snd.comp Computable.snd)).to₂
  have piece : Computable fun v : X × A => (spelledTable (t v.1 v.2)).map (row v) :=
    computable_map hm hr
  have gen := Primrec.list_flatten.to_comp.comp (computable_map ht piece.to₂)
  apply gen.of_eq
  intro x
  simp [row,spelledTable,tagged,tagRows,List.flatMap_def,Function.comp_def]

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableCorrectionEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective control generation for the complete four-slot correction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication InterchangeROMRepair GeneratorSyntax
variable {X : Type} [Primcodable X]

private theorem bitNat {b : X → Bool} (h : Computable b) : Computable fun x => (b x).toNat := by
  apply (Computable.cond h (Computable.const 1) (Computable.const 0)).of_eq
  intro x
  cases b x <;> rfl

private theorem computable_checkEntry {p s m z : X → ℕ} {t : X → Raw.Tape} {u v : X → CheckIndex}
    (hp : Computable p) (hs : Computable s) (hm : Computable m) (hz : Computable z)
    (ht : Computable t) (hu : Computable u) (hv : Computable v) :
    Computable fun x => checkEntry (p x) (s x) (m x) (z x) (t x) (u x) (v x) := by
  let add := Primrec.nat_add.to_comp
  let mul := Primrec.nat_mul.to_comp
  have key : Computable (fun x => correctSlot (m x) (z x) (u x).1 (v x).1) :=
    add.comp (add.comp (add.comp (add.comp (Computable.const 3) hm) (mul.comp (Computable.const 4) hz))
      (mul.comp (Computable.const 2) (bitNat (Computable.fst.comp hu)))) (bitNat (Computable.fst.comp hv))
  have blob := (Primrec.list_getD ([] : List ℕ)).to_comp.comp ht key
  have ix := add.comp (mul.comp (Computable.snd.comp (Computable.snd.comp hu)) hs)
    (Computable.snd.comp (Computable.snd.comp hv))
  have residue := Primrec.nat_mod.to_comp.comp ((Primrec.list_getD 0).to_comp.comp blob ix) (Computable.succ.comp hp)
  have test := Primrec.eq.decide.to_comp.comp (Computable.fst.comp (Computable.snd.comp hu))
    (Computable.fst.comp (Computable.snd.comp hv))
  exact (Computable.cond test residue (Computable.const 0)).of_eq fun x => by
    simp [checkEntry,Raw.atSlot,Raw.read]

private theorem computable_checkRows {p s m z : X → ℕ} {t : X → Raw.Tape} {oi ii : X → List CheckIndex}
    (hp : Computable p) (hs : Computable s) (hm : Computable m) (hz : Computable z)
    (ht : Computable t) (ho : Computable oi) (hi : Computable ii) :
    Computable fun x => checkRows (p x) (s x) (m x) (z x) (t x) (oi x) (ii x) := by
  apply computable_map ho
  change Computable fun v : X × CheckIndex =>
    (ii v.1).map fun a => checkEntry (p v.1) (s v.1) (m v.1) (z v.1) (t v.1) v.2 a
  apply computable_map (hi.comp Computable.fst)
  let S := (X × CheckIndex) × CheckIndex
  have hx : Computable (fun v : S => v.1.1) := Computable.fst.comp Computable.fst
  exact (computable_checkEntry (hp.comp hx) (hs.comp hx) (hm.comp hx) (hz.comp hx) (ht.comp hx)
    (Computable.snd.comp Computable.fst) Computable.snd).to₂

theorem computable_spelled_checkTable {p s m : X → ℕ} {t : X → Raw.Tape} {oi ii : X → List CheckIndex}
    (hp : Computable p) (hs : Computable s) (hm : Computable m)
    (ht : Computable t) (ho : Computable oi) (hi : Computable ii) :
    Computable fun x => spelledTable (checkTable (p x) (s x) (m x) (t x) (oi x) (ii x)) := by
  have powers : Primrec (fun m : ℕ => 2^m) :=
    KernelComputableAddress.primrec_pow (Primrec.const 2) Primrec.id
  apply computable_spelled_tagged (enc := fun (_ : X) => numeral)
    (Primrec.list_range.to_comp.comp (powers.to_comp.comp hm)) (primrec_spelling_numeral.to_comp.comp Computable.snd).to₂
  exact (computable_spelled_matrixTable (Computable.succ.comp (hp.comp Computable.fst))
    (Computable.list_length.comp (hi.comp Computable.fst))
    (computable_checkRows (hp.comp Computable.fst) (hs.comp Computable.fst) (hm.comp Computable.fst)
      Computable.snd (ht.comp Computable.fst) (ho.comp Computable.fst) (hi.comp Computable.fst))).to₂

end InterchangeROMTable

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

theorem primrec_alignedFactor {X : Type} [Primcodable X] {f o C : X → ℕ}
    (hf : Primrec f) (ho : Primrec o) (hc : Primrec C) :
    Primrec (fun x => alignedFactor (f x) (o x) (C x)) := by
  have plus {g : X → ℕ} (hg : Primrec g) (c : ℕ) : Primrec (fun x => g x + c) :=
    Primrec.nat_add.comp hg (Primrec.const c)
  have times {g : X → ℕ} (hg : Primrec g) (c : ℕ) : Primrec (fun x => c * g x) :=
    Primrec.nat_mul.comp (Primrec.const c) hg
  have hv : Primrec (fun x => volumeFactor (f x) (o x) (C x)) :=
    plus (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hf (plus hc 3))
      (Primrec.nat_mul.comp ho (plus hc 2))) hc) 12
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 3000) (times (plus hf 1) 401)) (times (plus ho 1) 250))
    (times ho 2)) (plus hv 1)

theorem primrec_packedFactor {X : Type} [Primcodable X] {f o C : X → ℕ}
    (hf : Primrec f) (ho : Primrec o) (hc : Primrec C) :
    Primrec (fun x => packedFactor (f x) (o x) (C x)) :=
  primrec_alignedFactor hf ho (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_alignedFactor hf ho hc) hc)
    (Primrec.const 2))

theorem primrec_wordClock : Primrec wordClock := by
  unfold wordClock
  exact Primrec.list_foldr Primrec.id (Primrec.const 1) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 50) (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))) (Primrec.const 1)))
    (Primrec.snd.comp Primrec.snd)).to₂

theorem wordClock_spelledTable (tab : List (Tree × Tree)) :
    wordClock (spelledTable tab) = RegisterTable.cost tab := by
  induction tab with
  | nil => rfl
  | cons uv tab ih =>
    simp only [wordClock, spelledTable, List.map_cons, List.foldr_cons, spelling,
      List.length_map, Tree.spell_length, RegisterTable.cost] at *
    rw [ih]

theorem primrec_romPayloadFactor {X : Type} [Primcodable X] {n m : X → ℕ} {bytes : X → SpellingTable}
    (hn : Primrec n) (hm : Primrec m) (hb : Primrec bytes) :
    Primrec (fun x => romPayloadFactor (n x) (m x) (bytes x)) :=
  primrec_packedFactor hn hm (Primrec.nat_mul.comp (Primrec.const 2) (primrec_wordClock.comp hb))

theorem computable_tableCost {X : Type} [Primcodable X] {t : X → List (Tree × Tree)}
    (hb : Computable fun x => spelledTable (t x)) :
    Computable (fun x => RegisterTable.cost (t x)) :=
  (primrec_wordClock.to_comp.comp hb).of_eq (fun x => wordClock_spelledTable (t x))

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
theorem computable_kernelFactor {X : Type} [Primcodable X] {p s m : X → ℕ} {t : X → Raw.Tape}
    {oi ii : X → List CheckIndex} (hp : Computable p) (hs : Computable s) (hm : Computable m)
    (ht : Computable t) (ho : Computable oi) (hi : Computable ii) :
    Computable fun x => kernelFactor (p x) (s x) (m x) (t x) (oi x) (ii x) := by
  have h : Primrec (fun v : ℕ × ℕ × SpellingTable => romPayloadFactor v.1 v.2.1 v.2.2) :=
    primrec_romPayloadFactor (X := ℕ × ℕ × SpellingTable) Primrec.fst
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  apply Computable.comp (f:=fun v : ℕ × ℕ × SpellingTable => romPayloadFactor v.1 v.2.1 v.2.2) (g:=fun x : X => ((ii x).length+1,(oi x).length,spelledTable (checkTable (p x) (s x) (m x) (t x) (oi x) (ii x)))) h.to_comp
  exact ((Computable.succ.comp (Computable.list_length.comp hi)).pair
    ((Computable.list_length.comp ho).pair (computable_spelled_checkTable hp hs hm ht ho hi)))

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem primrec_maskValue : Primrec₂ maskValue := by
  apply KernelComputableAddress.primrec_rangeSum (Primrec.list_length.comp Primrec.fst)
  have hpos : Primrec (fun v : (List ℕ × List (Fin 3)) × ℕ => v.1.1.getD v.2 0) := (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hcode : Primrec (fun v : (List ℕ × List (Fin 3)) × ℕ => v.1.2.getD v.2 0) := (Primrec.list_getD (0 : Fin 3)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact (Primrec.nat_mul.comp (Primrec.ite (Primrec.eq.comp hcode (Primrec.const 2))
    (Primrec.const 1) (Primrec.const 0)) (KernelComputableAddress.primrec_pow (Primrec.const 2) hpos)).to₂

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMaskRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Loom.instFiniteStateBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnFinite _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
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

private theorem computable_comparisonBytes {X : Type} [Primcodable X] {pos : X → List ℕ}
    (hp : Computable pos) : Computable (fun x => spelledTable (comparisonTable (pos x))) := by
  apply computable_spelled_literal (letter := fun _ => comparisonMark) (Computable.const _)
    (Computable.list_length.comp hp) ((Primrec.dom_finite (fun v => spelling (comparisonMark v))).to_comp.comp Computable.snd).to₂
  exact (primrec_spelling_numeral.to_comp.comp
    (primrec_maskValue.to_comp.comp (hp.comp Computable.fst) Computable.snd)).to₂

theorem computable_maskResultBytes {X : Type} [Primcodable X] {pos : X → List ℕ}
    (hp : Computable pos) : Computable (fun x => spelledTable (maskResultTable (pos x))) := by
  let f (u : List ℕ × List ℕ) := (u.1,2 :: u.2 ++ [0])
  have hf : Primrec f := Primrec.fst.pair (Primrec.list_cons.comp (Primrec.const 2)
    (Primrec.list_append.comp Primrec.snd (Primrec.const [0])))
  have c := (Primrec.list_map Primrec.id (hf.comp Primrec.snd).to₂).to_comp.comp (computable_comparisonBytes hp)
  apply c.of_eq
  intro x
  simp [f,maskResultTable,InterchangeROMTable.spelledTable,List.map_map,Function.comp_def]

set_option backward.isDefEq.respectTransparency false in
theorem computable_maskRowsFactor {X : Type} [Primcodable X] {pos : X → List ℕ} (hp : Computable pos) :
    Computable fun x => maskRowsFactor (pos x) := by
  have h : Primrec (fun v : ℕ × ℕ => alignedFactor v.1 1 (2*v.2)) :=
    primrec_alignedFactor Primrec.fst (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
  have c : Computable (fun x => RegisterTable.cost (maskResultTable (pos x))) :=
    computable_tableCost (t := fun x => maskResultTable (pos x)) (computable_maskResultBytes hp)
  let g (x : X) := ((pos x).length, RegisterTable.cost (maskResultTable (pos x)))
  have hg : Computable g := (Computable.list_length.comp hp).pair c
  have result := h.to_comp.comp hg
  exact result

theorem computable_maskRowFactor {X : Type} [Primcodable X] {pos : X → List ℕ} (hp : Computable pos) :
    Computable fun x => maskRowFactor (pos x) := by
  have cost : Computable fun x => RegisterTable.cost (maskResultTable (pos x)) :=
    computable_tableCost (t := fun x => maskResultTable (pos x)) (computable_maskResultBytes hp)
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (computable_maskRowsFactor hp)
    (Primrec.nat_mul.to_comp.comp (Computable.const 100)
      (Primrec.nat_add.to_comp.comp cost (Computable.const 4)))) (Computable.const 3)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem computable_linearFactor {X : Type} [Primcodable X] {p s m : X → ℕ}
    {t : X → Raw.Tape} {oi ii : X → List CheckIndex} (hp : Computable p)
    (hs : Computable s) (hm : Computable m) (ht : Computable t)
    (ho : Computable oi) (hi : Computable ii) :
    Computable fun x => linearFactor (p x) (s x) (m x) (t x) (oi x) (ii x) := by
  have pow : Computable fun z : ℕ => 2^z :=
    (KernelComputableAddress.primrec_pow (Primrec.const 2) Primrec.id).to_comp
  let plus := @Primrec₂.to_comp _ _ _ _ _ _ Nat.add Primrec.nat_add
  let times := @Primrec₂.to_comp _ _ _ _ _ _ Nat.mul Primrec.nat_mul
  exact plus.comp (computable_kernelFactor hp hs hm ht ho hi) (times.comp (Computable.const 1200)
    (plus.comp (plus.comp (times.comp (plus.comp (Primrec.list_length.to_comp.comp hi) (Computable.const 1))
      (plus.comp (times.comp (Computable.const 2) hp) (Computable.const 8)))
      (times.comp (Computable.const 4) (pow.comp hm))) (Computable.const 9)))

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem computable_linearFactor {X : Type} [Primcodable X] (C D A : ℕ)
    {b n m : X → ℕ} {pos : X → List ℕ} (hb : Computable b) (hn : Computable n)
    (hm : Computable m) (hp : Computable pos) :
    Computable fun x => linearFactor C D A (b x) (n x) (m x) (pos x) := by
  have front : Computable fun x => factor C (m x) (pos x) :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const _) hm)
          (Computable.const 60)) (Primrec.nat_mul.to_comp.comp (Computable.const 6) hm))
        (Computable.const C)) (computable_maskRowFactor hp)) (Computable.const 20)
  have base : Computable fun x => 4*b x+8*n x+24 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 4) hb)
      (Primrec.nat_mul.to_comp.comp (Computable.const 8) hn)) (Computable.const 24)
  have pw : Computable₂ (fun (x k : ℕ) => x^k) :=
    (KernelComputableAddress.primrec_pow Primrec.fst Primrec.snd).to₂.to_comp
  exact Primrec.nat_mul.to_comp.comp front (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const _) (Primrec.nat_mul.to_comp.comp
      (pw.comp base (Computable.const (D+1))) (Computable.const A)))
    (Computable.const 2))

end InterchangeROMMaskCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedIndices
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem computable_indices {X : Type} [Primcodable X] {l s : X → ℕ}
    (hl : Computable l) (hs : Computable s) : Computable (fun x => indices (l x) (s x)) := by
  have h (b : Bool) : Computable fun x =>
      (List.range (l x*s x)).map fun i => (b,i/s x,i%s x) :=
    Generator.computable_rangeMap (Primrec.nat_mul.to_comp.comp hl hs)
      ((Computable.const b).pair ((Primrec.nat_div.to_comp.comp Computable.snd (hs.comp Computable.fst)).pair
        (Primrec.nat_mod.to_comp.comp Computable.snd (hs.comp Computable.fst)))).to₂
  exact Primrec.list_append.to_comp.comp (h false) (h true)

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionCanonical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Raw.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem computable_nativeFactor {X : Type} [Primcodable X] (C E H : ℕ)
    {b a p l s m : X → ℕ} {t : X → Raw.Tape} (hb : Computable b) (ha : Computable a)
    (hp : Computable p) (hl : Computable l) (hs : Computable s) (hm : Computable m) (ht : Computable t) :
    Computable fun x => nativeFactor C E H (b x) (a x) (p x) (l x) (s x) (m x) (t x) := by
  have idx := Selected.computable_indices hl hs
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 1201)
    (InterchangeROMMaskCompile.computable_linearFactor C E H hb
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp ha hm) ha) hm
      (Primrec.list_range.to_comp.comp hm))) (computable_linearFactor hp hs hm ht idx idx)

end InterchangeROMRepair.Physical.Correction

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalCorrectionSelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem computable_correctFactor_q684_oai (C E H : ℕ) : Computable (correctFactor C E H) :=
  Primrec.nat_mul.to_comp.comp (Computable.const 2) (Correction.computable_nativeFactor C E H
    (Data.primrec_header 1).to_comp (Data.primrec_header 3).to_comp Data.primrec_modulusIndex.to_comp
    (Data.primrec_header 4).to_comp ((Raw.primrec_checkCount.comp (Data.primrec_header 2)).to_comp)
    (Data.primrec_header 2).to_comp Data.primrec_repair.to_comp)

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.computable_correctFactor_q684_oai := @OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.computable_correctFactor_q684_oai
