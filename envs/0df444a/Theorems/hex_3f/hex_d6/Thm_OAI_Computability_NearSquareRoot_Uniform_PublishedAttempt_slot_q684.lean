-- Prove2me | Theorems.hex_3f.hex_d6.Thm_OAI_Computability_NearSquareRoot_Uniform_PublishedAttempt_slot_q684
-- name    : OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.slot_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:56.317475+00:00
-- url     : https://prove2.me/theorems/3fd6112a-26ae-5694-ad64-cdb6018ce9e3
-- title:
--   OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.slot_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.slot` of [lean/OAI/Computability/NearSquareRoot/ScheduleInterpreterOutput.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleInterpreterOutput.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt`, with `open IntegerMultiplication TM`):
--
--   ```lean
--   theorem slot_q684 (m : Rule A Q I) (rawBlank : A) (rawBit : Bool → A) (src : I)
--       (lo hi : I → ℤ) (x : Config A Q I) (hx : Fence.within lo hi x)
--       (origin : (x.tape src).pos = 0) (e : List Bool) (T : Bool → Tape (Option Bool))
--       (pristine : (x.tape src).absolute = fun _ => rawBlank)
--       (hf : SM.faithful (ScheduleClock.cfg .initialize_ [] e).stack T)
--       (decode : A → Option Bool) (empty : decode rawBlank = none) (digits : ∀ b, decode (rawBit b) = some b)
--       (blank : Symbol A) (bit : Bool → Symbol A) (P : List Bool → Prop) (N : ℕ)
--       (correct : ∀ {t y}, Trace (advance m) x t y → advance m y = none →
--         ∃ z : List Bool, z.length ≤ N ∧ P z ∧ whole rawBlank (z.map rawBit) (y.tape src)) :
--       let init := Attempt.entry lo hi x T
--       let start := Release.active blank (Restart.start init)
--       let M := rule m rawBlank src decode bit
--       let B := Schedule.tryFor (tapeTick (Fence.guard m) (fun q => !q.1)) (2^e.length) (Fence.marked lo hi false x)
--       let space := Fintype.card (I ⊕ Bool) * (2*((∑ i : I, (hi i+1-lo i).toNat)+2*(e.length+3))+1)
--       ∃ t ≤ 106*2^e.length, ∃ w,
--         Trace (advance M) start t w ∧ advance M w = none ∧
--         VisitsAtMost M start t (space+1+Fintype.card (Option (I ⊕ Bool))*(8*space+2*N+7)) ∧
--         ((B = none ∧ accepted w.pc = false ∧ w.tape = start.tape) ∨
--           (B.isSome ∧ accepted w.pc = true ∧ ∃ z, P z ∧ whole blank (z.map bit) (w.tape none)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.Reset.Cell`, `OAI.Computability.NearSquareRoot.Uniform.Fence.Symbol`, `OAI.Computability.NearSquareRoot.Uniform.Fence.guard` and `OAI.Computability.NearSquareRoot.Uniform.Fence.marked` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.NearSquareRoot.Schedule.tryFor`, `OAI.Computability.NearSquareRoot.ScheduleClock.State`, `OAI.Computability.NearSquareRoot.ScheduleClock.cfg`, `OAI.Computability.NearSquareRoot.Uniform.Fence.within`, `OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.accepted` and `OAI.Computability.NearSquareRoot.Uniform.Release.Control` (definitions bundle `OAIQ684N004` of this split); `OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.Payload` and `OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.Symbol` (definitions bundle `OAIQ684N009` of this split); `OAI.Computability.NearSquareRoot.Uniform.tapeTick`, `OAI.Computability.NearSquareRoot.Uniform.Attempt.entry`, `OAI.Computability.NearSquareRoot.Uniform.Release.active`, `OAI.Computability.NearSquareRoot.Uniform.Restart.Control` and `OAI.Computability.NearSquareRoot.Uniform.Restart.start` (definitions bundle `OAIQ684N010` of this split); `OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.rule` (definitions bundle `OAIQ684N016` of this split); `OAI.Computability.IntegerMultiplication.Trace`, `OAI.Computability.IntegerMultiplication.TM.Config`, `OAI.Computability.IntegerMultiplication.TM.Rule`, `OAI.Computability.IntegerMultiplication.TM.Tape`, `OAI.Computability.IntegerMultiplication.TM.advance`, `OAI.Computability.IntegerMultiplication.TM.whole` and `OAI.Computability.IntegerMultiplication.TM.Tape.absolute` (the published bundle `Def_OAIIntMulTapeModel`); `OAI.Computability.NearSquareRoot.VisitsAtMost` (the published bundle `Def_OAIIntMulTapes`); `OAI.Computability.IntegerMultiplication.SM.PC`, `OAI.Computability.IntegerMultiplication.SM.faithful` and `OAI.Computability.IntegerMultiplication.SM.Config` (the published bundle `Def_OAIQ684E001`).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.slots_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleInterpreterOutput.lean (declaration OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.slot)

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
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
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_20.hex_8c.Def_OAIQ684N016

section

attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.PublishedAttempt

open IntegerMultiplication TM

variable {A Q I : Type} [Fintype I] [DecidableEq I]

theorem slot_q684 (m : Rule A Q I) (rawBlank : A) (rawBit : Bool → A) (src : I)
    (lo hi : I → ℤ) (x : Config A Q I) (hx : Fence.within lo hi x)
    (origin : (x.tape src).pos = 0) (e : List Bool) (T : Bool → Tape (Option Bool))
    (pristine : (x.tape src).absolute = fun _ => rawBlank)
    (hf : SM.faithful (ScheduleClock.cfg .initialize_ [] e).stack T)
    (decode : A → Option Bool) (empty : decode rawBlank = none) (digits : ∀ b, decode (rawBit b) = some b)
    (blank : Symbol A) (bit : Bool → Symbol A) (P : List Bool → Prop) (N : ℕ)
    (correct : ∀ {t y}, Trace (advance m) x t y → advance m y = none →
      ∃ z : List Bool, z.length ≤ N ∧ P z ∧ whole rawBlank (z.map rawBit) (y.tape src)) :
    let init := Attempt.entry lo hi x T
    let start := Release.active blank (Restart.start init)
    let M := rule m rawBlank src decode bit
    let B := Schedule.tryFor (tapeTick (Fence.guard m) (fun q => !q.1)) (2^e.length) (Fence.marked lo hi false x)
    let space := Fintype.card (I ⊕ Bool) * (2*((∑ i : I, (hi i+1-lo i).toNat)+2*(e.length+3))+1)
    ∃ t ≤ 106*2^e.length, ∃ w,
      Trace (advance M) start t w ∧ advance M w = none ∧
      VisitsAtMost M start t (space+1+Fintype.card (Option (I ⊕ Bool))*(8*space+2*N+7)) ∧
      ((B = none ∧ accepted w.pc = false ∧ w.tape = start.tape) ∨
        (B.isSome ∧ accepted w.pc = true ∧ ∃ z, P z ∧ whole blank (z.map bit) (w.tape none))) := by
  sorry

end Uniform.PublishedAttempt

end NearSquareRoot
end Computability
end OAI
end
