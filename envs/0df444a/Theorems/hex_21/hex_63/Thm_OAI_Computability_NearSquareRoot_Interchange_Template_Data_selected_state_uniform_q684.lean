-- Prove2me | Theorems.hex_21.hex_63.Thm_OAI_Computability_NearSquareRoot_Interchange_Template_Data_selected_state_uniform_q684
-- name    : OAI.Computability.NearSquareRoot.Interchange.Template.Data.selected_state_uniform_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:00.207769+00:00
-- url     : https://prove2.me/theorems/216305de-e011-5e10-8b49-0d2156983982
-- title:
--   OAI.Computability.NearSquareRoot.Interchange.Template.Data.selected_state_uniform_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.Interchange.Template.Data.selected_state_uniform` of [lean/OAI/Computability/NearSquareRoot/InterchangeROMStageSelectWordUniform.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/InterchangeROMStageSelectWordUniform.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.Interchange.Template.Data`, with `open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip`):
--
--   ```lean
--   theorem selected_state_uniform_q684 : ∃ M C K e : ℕ, 1 ≤ e ∧ ∀ {j threshold f l : ℕ}
--       {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
--       (h : Valid j threshold x) (P G S : Tape) (_ : solid P) (_ : solid G) (_ : solid S)
--       {D : Type} (pay : Series D) (v : x.Wide P G S f D)
--       (k : Fin 6) (z : (roleRealization h).Boundary (Frame.Realization.routePos k+1)) (d : x.WideIndex),
--       let r := roleRealization h
--       let n := Frame.Realization.routePos k
--       let op := r.moveAt k z
--       let μ := r.operand op
--       let hdr := InterchangeROMAddress.header f P G S
--       let rows := x.stageRows P G S f
--       let src := stripe rows (stateRecord h pay v n (r.srcAt k z) d)
--       let dst := stripe rows (stateRecord h pay v (n+1) z d)
--       let F := rowFactor M C K e x * rowMass e hdr rows.count pay.count
--       ∃ qs, qs.length = wordPrice h op ∧
--         (∀ q∈qs, OpcodeProgram.Valid (b:=x.b) f rows.count l P G S (x.recordGood pay) q) ∧
--         InterchangeROMSequence.Step (Request.job x.b) (x.moveCmd μ) (send hdr) src dst qs F F F
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.IntegerMultiplication.Adic.field`, `OAI.Computability.IntegerMultiplication.Strip.Series`, `OAI.Computability.IntegerMultiplication.Strip.stripe`, `OAI.Computability.IntegerMultiplication.Strip.Dims.solid` and `OAI.Computability.IntegerMultiplication.Strip.Series.count` (definitions bundle `OAIQ684N000` of this split); `OAI.Computability.NearSquareRoot.Interchange.Template.Data`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.WideIndex`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.a`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.b`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.m` and `OAI.Computability.NearSquareRoot.Interchange.Template.Data.modulusIndex` (definitions bundle `OAIQ684N003` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Move` and `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.routePos` (definitions bundle `OAIQ684N004` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMAddress.Header` and `OAI.Computability.NearSquareRoot.InterchangeROMAddress.header` (definitions bundle `OAIQ684N007` of this split); `OAI.Computability.NearSquareRoot.Interchange.Template.Data.Valid` (definitions bundle `OAIQ684N009` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.roleFrame` and `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.Boundary` (definitions bundle `OAIQ684N010` of this split); `OAI.Computability.NearSquareRoot.InterchangeAddress.Request` and `OAI.Computability.NearSquareRoot.InterchangeAddress.Request.job` (definitions bundle `OAIQ684N014` of this split); `OAI.Computability.NearSquareRoot.InterchangeROMSequence.Step` (definitions bundle `OAIQ684N016` of this split); `OAI.Computability.NearSquareRoot.OpcodeProgram.Valid`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.Wide`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.rowMass` and `OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageRows` (definitions bundle `OAIQ684N021` of this split); `OAI.Computability.NearSquareRoot.Interchange.Template.Data.moveCmd`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.recordGood`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.roleRealization`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.rowFactor`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.stateRecord`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.wordPrice`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.NativeMove`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.moveAt`, `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.operand` and `OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.srcAt` (definitions bundle `OAIQ684N024` of this split); `OAI.Computability.IntegerMultiplication.Code.Tally`, `OAI.Computability.IntegerMultiplication.Code.Tree`, `OAI.Computability.IntegerMultiplication.Code.instCodecList`, `OAI.Computability.IntegerMultiplication.Code.instCodecProd`, `OAI.Computability.IntegerMultiplication.Code.instCodecUnit`, `OAI.Computability.IntegerMultiplication.Code.Codec`, `OAI.Computability.IntegerMultiplication.Strip.Dims.Pin` and `OAI.Computability.IntegerMultiplication.Strip.Dims.Tape` (the published bundle `Def_OAIQ684E000`).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.routed_open_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/InterchangeROMStageSelectWordUniform.lean (declaration OAI.Computability.NearSquareRoot.Interchange.Template.Data.selected_state_uniform)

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
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section

attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeAddress InterchangeROMStage InterchangeROMTable Space

theorem selected_state_uniform_q684 : ∃ M C K e : ℕ, 1 ≤ e ∧ ∀ {j threshold f l : ℕ}
    {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
    (h : Valid j threshold x) (P G S : Tape) (_ : solid P) (_ : solid G) (_ : solid S)
    {D : Type} (pay : Series D) (v : x.Wide P G S f D)
    (k : Fin 6) (z : (roleRealization h).Boundary (Frame.Realization.routePos k+1)) (d : x.WideIndex),
    let r := roleRealization h
    let n := Frame.Realization.routePos k
    let op := r.moveAt k z
    let μ := r.operand op
    let hdr := InterchangeROMAddress.header f P G S
    let rows := x.stageRows P G S f
    let src := stripe rows (stateRecord h pay v n (r.srcAt k z) d)
    let dst := stripe rows (stateRecord h pay v (n+1) z d)
    let F := rowFactor M C K e x * rowMass e hdr rows.count pay.count
    ∃ qs, qs.length = wordPrice h op ∧
      (∀ q∈qs, OpcodeProgram.Valid (b:=x.b) f rows.count l P G S (x.recordGood pay) q) ∧
      InterchangeROMSequence.Step (Request.job x.b) (x.moveCmd μ) (send hdr) src dst qs F F F := by
  sorry

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end
