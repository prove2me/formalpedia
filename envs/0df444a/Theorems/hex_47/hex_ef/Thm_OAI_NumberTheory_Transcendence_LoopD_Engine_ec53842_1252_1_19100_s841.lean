-- Prove2me | Theorems.hex_47.hex_ef.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19100_s841
-- name    : OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19100_s841
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T11:57:23.98948+00:00
-- url     : https://prove2.me/theorems/47ef0c6b-1a7f-5c0d-bd1a-1b311898d06f
-- title:
--   OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19100_s841: intermediate lemma from OpenAI, Algebraic independence of odd zeta values
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19100` of [lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.LoopD.Engine`, with `open Mobile PolyAction MixedTate.Kalman Filter`):
--
--   ```lean
--   theorem ec53842_1252_1_19100_s841 :
--       ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_18856 ι ec_h0 C c d) (ec53842_1252_1_18902 ι ec_h0 C c d) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_19059 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 3) (ec53842_1252_1_239 d))
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le`, `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount` and `OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At` (definitions bundle `OAIQ841OZ001` of this split); `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_1814`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_239`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_278`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_46`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_513` and `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_825` (definitions bundle `OAIQ841OZ002` of this split); `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_13549`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18856`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_18902` and `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19059` (definitions bundle `OAIQ841OZ007` of this split); `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_11686` (definitions bundle `OAIQ841OZ011` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19109_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19124_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19145_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19148_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19152_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19156_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19157_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19166_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19176_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19177_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19180_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19181_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19184_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19190_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19198_s841`, `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19305_s841` and `OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23516_s841` of this split import it.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Scales.lean (declaration OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19100)

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

namespace Engine

theorem ec53842_1252_1_19100_s841 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 (ec53842_1252_1_13549 ι ec_h0 C c d) s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_18856 ι ec_h0 C c d) (ec53842_1252_1_18902 ι ec_h0 C c d) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_19059 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 3) (ec53842_1252_1_239 d)) := by
  sorry

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end
