-- Prove2me | Theorems.hex_0e.hex_d7.Thm_OAI_Computability_NearSquareRoot_Uniform_SlotLayout_prepare_run_q684
-- name    : OAI.Computability.NearSquareRoot.Uniform.SlotLayout.prepare_run_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:57.356765+00:00
-- url     : https://prove2.me/theorems/0ed78423-ef1a-5d09-94b5-3eaed2d050bf
-- title:
--   OAI.Computability.NearSquareRoot.Uniform.SlotLayout.prepare_run_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.Uniform.SlotLayout.prepare_run` of [lean/OAI/Computability/NearSquareRoot/ScheduleInterpreterSlotPreparation.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleInterpreterSlotPreparation.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.Uniform.SlotLayout`, with `open IntegerMultiplication TM`):
--
--   ```lean
--   theorem prepare_run_q684 (i a : ℕ) :
--       Trace (advance (prepare idx blank mark)) ⟨.inl .scan,F i a 0 0⟩ (2*(i+a)+5)
--         ⟨.inr .done,F i a i a⟩ ∧ advance (prepare idx blank mark) ⟨.inr .done,F i a i a⟩ = none
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.Uniform.SlotLayout.Axis` (definitions bundle `OAIQ684N003` of this split); `OAI.Computability.NearSquareRoot.RoundExpose.State` and `OAI.Computability.NearSquareRoot.Uniform.SlotLayout.Prep` (definitions bundle `OAIQ684N004` of this split); `OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.Symbol` and `OAI.Computability.NearSquareRoot.Uniform.SlotLayout.Letter` (definitions bundle `OAIQ684N009` of this split); `OAI.Computability.NearSquareRoot.Uniform.SlotLayout.frame` and `OAI.Computability.NearSquareRoot.Uniform.SlotLayout.prepare` (definitions bundle `OAIQ684N016` of this split); `OAI.Computability.IntegerMultiplication.Trace`, `OAI.Computability.IntegerMultiplication.TM.Config`, `OAI.Computability.IntegerMultiplication.TM.Tape` and `OAI.Computability.IntegerMultiplication.TM.advance` (the published bundle `Def_OAIIntMulTapeModel`).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.Uniform.IndexedSlot.slots_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleInterpreterSlotPreparation.lean (declaration OAI.Computability.NearSquareRoot.Uniform.SlotLayout.prepare_run)

import Batteries.Tactic.OpenPrivate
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
import Definitions.hex_20.hex_8c.Def_OAIQ684N016

section

attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]

variable (start : Q) (input : I → Tape A) (idx : I) (blank mark : A) (lit : PublishedAttempt.Symbol A)
    (lo hi : I → ℤ)
local notation "F" => frame start input idx blank mark lit lo hi
local notation "C" => code blank mark lit (lo idx) (hi idx)

theorem prepare_run_q684 (i a : ℕ) :
    Trace (advance (prepare idx blank mark)) ⟨.inl .scan,F i a 0 0⟩ (2*(i+a)+5)
      ⟨.inr .done,F i a i a⟩ ∧ advance (prepare idx blank mark) ⟨.inr .done,F i a i a⟩ = none := by
  sorry

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end
