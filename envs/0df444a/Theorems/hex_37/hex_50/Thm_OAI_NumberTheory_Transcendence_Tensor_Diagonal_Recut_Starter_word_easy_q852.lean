-- Prove2me | Theorems.hex_37.hex_50.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_word_easy_q852
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word_easy_q852
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-18T02:58:19.823233+00:00
-- url     : https://prove2.me/theorems/3750b2bb-fdcb-5b97-9f0e-68c05b1761b3
-- title:
--   OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word_easy_q852: intermediate lemma from OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word_easy` of [lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean) at commit d8a83e9, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter`, with `open Classical`):
--
--   ```lean
--   theorem word_easy_q852 {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
--       (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
--       Bit w S r (fun x => A.word (k x) (p x) i)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bit`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Signals`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.FastData` (definitions bundle `OAIQ852BL003` of this split); `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.width`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.Packet` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.packetCodec` (definitions bundle `OAIQ852BL008` of this split); `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word` (definitions bundle `OAIQ852BL014` of this split).
--
--   **Used by.** The proofs of `OAI_NumberTheory_ExtendedRiemannHypothesis_ColdPrice_exists_pf_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.charge_emits_q852`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_fast_q852` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.obtain_stage_q852` of this split import it.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean (declaration OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.word_easy)

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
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
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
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
import Mathlib.Order.Hom.Set
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_09.hex_15.Def_OAIQ852BL014

section

attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable (s : Scale)

variable {s}

namespace Starter

variable (A : Starter s)

theorem word_easy_q852 {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
    (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
    Bit w S r (fun x => A.word (k x) (p x) i) := by
  sorry

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end
