-- Prove2me | Theorems.hex_16.hex_d1.Thm_OAI_NumberTheory_ABC_Assembly_masked_decode_q842
-- name    : OAI.NumberTheory.ABC.Assembly.masked_decode_q842
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T01:18:29.084391+00:00
-- url     : https://prove2.me/theorems/16d11d84-5209-5e3a-bbd6-cb4a9932198f
-- title:
--   OAI.NumberTheory.ABC.Assembly.masked_decode_q842: intermediate lemma from OpenAI, The abc conjecture
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ABC.Assembly.masked_decode` of [lean/OAI/NumberTheory/ABC/Assembly/Decode.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Assembly/Decode.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ABC.Assembly`, with `open Decoder Real Filter`):
--
--   ```lean
--   theorem masked_decode_q842 (polar : Polar.PolarStatement) [NeZero s]
--       (hs : (s : ℝ) ≤ σ.S) (f : Fits σ T q)
--       {X : Type} [Fintype X] {A : Fin σ.n → X → ℤ}
--       (mom : Polar.Moments A)
--       (P : PacketSys (G s ℤ))
--       (robust : ∀ (p : ℕ) [Fact p.Prime], (P p).Robust σ.a q)
--       {M : Type} (mask : M → G s ℤ) :
--       ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
--         {L Alt Row Col : Type} [Fintype Row] [DecidableEq Col]
--         (z : L → X → ℤ)
--         {probe : L → Alt → Matrix Row Col (ZMod p)} {first : Alt},
--         (∀ target, HasCert (fun i x => (z i x : Witt.W p s (ZMod p))) probe first target
--             (σ.Cstar * T * (p : ℝ) ^ (s - 1)) (σ.rho * T * (p : ℝ) ^ (s - 1))) →
--         HasDecode σ.beta probe first (P p).π
--           (fun i j m => (P p).F (mask m * central s (∑ x, A j x * z i x)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.LinearAlgebra.Unitriangular.instMul`, `OAI.NumberTheory.ABC.HasCert`, `OAI.NumberTheory.ABC.Scale`, `OAI.NumberTheory.ABC.Assembly.Fits`, `OAI.NumberTheory.ABC.Decoder.G`, `OAI.NumberTheory.ABC.Decoder.HasDecode`, `OAI.NumberTheory.ABC.Decoder.PacketSys`, `OAI.NumberTheory.ABC.Decoder.central`, `OAI.NumberTheory.ABC.Polar.Moments`, `OAI.NumberTheory.ABC.Polar.PolarStatement`, `OAI.NumberTheory.ABC.Scale.Cstar`, `OAI.NumberTheory.ABC.Scale.a`, `OAI.NumberTheory.ABC.Scale.beta`, `OAI.NumberTheory.ABC.Scale.rho`, `OAI.NumberTheory.ABC.Witt.W`, `OAI.NumberTheory.ABC.Decoder.Packet`, `OAI.NumberTheory.ABC.Decoder.Packet.Robust` and `OAI.NumberTheory.ABC.Witt.W.instCommRing` (definitions bundle `OAIQ842AE000` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ABC.Effective.Assembly.criterion_of_transport_q842` of this split imports it.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Assembly/Decode.lean (declaration OAI.NumberTheory.ABC.Assembly.masked_decode)

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000

section

attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ABC.Assembly
open Decoder Real Filter

variable {σ : Scale} {s T q : ℕ}

theorem masked_decode_q842 (polar : Polar.PolarStatement) [NeZero s]
    (hs : (s : ℝ) ≤ σ.S) (f : Fits σ T q)
    {X : Type} [Fintype X] {A : Fin σ.n → X → ℤ}
    (mom : Polar.Moments A)
    (P : PacketSys (G s ℤ))
    (robust : ∀ (p : ℕ) [Fact p.Prime], (P p).Robust σ.a q)
    {M : Type} (mask : M → G s ℤ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
      {L Alt Row Col : Type} [Fintype Row] [DecidableEq Col]
      (z : L → X → ℤ)
      {probe : L → Alt → Matrix Row Col (ZMod p)} {first : Alt},
      (∀ target, HasCert (fun i x => (z i x : Witt.W p s (ZMod p))) probe first target
          (σ.Cstar * T * (p : ℝ) ^ (s - 1)) (σ.rho * T * (p : ℝ) ^ (s - 1))) →
      HasDecode σ.beta probe first (P p).π
        (fun i j m => (P p).F (mask m * central s (∑ x, A j x * z i x))) := by
  sorry

end OAI.NumberTheory.ABC.Assembly
end
end
