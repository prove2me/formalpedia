-- Prove2me | Theorems.hex_0f.hex_fc.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_Cargo_test_s845
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_s845
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T06:48:37.074211+00:00
-- url     : https://prove2.me/theorems/0ffca360-0fbf-562b-a7a5-2d119695c2ca
-- title:
--   OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_s845: intermediate lemma from OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test` of [lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo`, with `open Codec`, `open Classical`):
--
--   ```lean
--   theorem test_s845 {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
--       (hp : s.pidCodec.Easy w S 1 p)
--       (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
--       (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
--       Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a))
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Signals`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Test`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Easy`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Block`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Dir`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.blockCodec`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.letterCodec`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pid`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.pidCodec` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.CargoBlock` (definitions bundle `OAIQ845VU003` of this split); `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Cert`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Check` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.certCodec` (definitions bundle `OAIQ845VU012` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.digits_sign_s845` of this split imports it.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean (declaration OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test)

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.MinMax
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
import Definitions.hex_ac.hex_71.Def_OAIQ845VU012

section

attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec
variable (s : Scale)

variable {s}

variable {σ : Type} {w k : ℕ} {S : Signals σ}

namespace Cargo

variable {p : σ → s.pid}

open Classical

set_option maxRecDepth 4000000 in
theorem test_s845 {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a)) := by
  sorry

end Cargo

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end
