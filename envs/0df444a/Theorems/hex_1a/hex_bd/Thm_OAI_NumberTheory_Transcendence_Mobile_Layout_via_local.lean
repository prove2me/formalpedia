-- Prove2me | Theorems.hex_1a.hex_bd.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_via_local
-- name    : OAI.NumberTheory.Transcendence.Mobile.Layout.via_local
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T14:47:30.494823+00:00
-- url     : https://prove2.me/theorems/1abd28ba-ceff-53ab-84f3-f7a35fc7c052
-- title:
--   OAI.NumberTheory.Transcendence.Mobile.Layout.via_local: intermediate lemma from OpenAI, The conjectures of Leopoldt and Gross-Kuz'min
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal`, `OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure`, `OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials`, `OAI.NumberTheory.Transcendence.PadicLogarithms.leopoldt` and `OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The conjectures of Leopoldt and Gross-Kuz'min*, OpenAI Math Release, December 11, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Mobile.Layout.via_local` of [lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Mobile.Layout`, with `open Matrix`, `open PolyAction MatrixApprox Compiler`, `open Real (exp log)`, `open Arith`):
--
--   ```lean
--   lemma via_local (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
--       (cont : ∀ y, UnitBound y →
--         let v := marked z σ g y
--         (∀ i, VecSmall (e.k * e.ℓ) (v.η i)) →
--         ∀ ctl u (f : Net w e.frameBound),
--         (∀ v' : e.Tray, Machine.Approx e.dust (e.stepPrec w.H) (v'.actual w ctl u) (v'.localized f ctl)) →
--         Trail G t r (3*e.dust) (e.stepPrec w.H - 5*e.quota) (v.localized f ctl)) :
--       LocalStep G w z t r (conjHom σ)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.GQ`, `OAI.NumberTheory.Transcendence.Compiler.Strategy`, `OAI.NumberTheory.Transcendence.Mobile.Layout`, `OAI.NumberTheory.Transcendence.Mobile.UnitBound`, `OAI.NumberTheory.Transcendence.Mobile.VecSmall`, `OAI.NumberTheory.Transcendence.Mobile.conjHom`, `OAI.NumberTheory.Transcendence.Mobile.Config.frameBound`, `OAI.NumberTheory.Transcendence.Mobile.Config`, `OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Control`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Net`, `OAI.NumberTheory.Transcendence.Mobile.Layout.SampleData`, `OAI.NumberTheory.Transcendence.Mobile.Layout.SampleIdx`, `OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Z`, `OAI.NumberTheory.Transcendence.Mobile.Samples`, `OAI.NumberTheory.Transcendence.Mobile.World`, `OAI.NumberTheory.Transcendence.Mobile.World.Localizes`, `OAI.NumberTheory.Transcendence.Mobile.World.Remarks` and `OAI.NumberTheory.Transcendence.Mobile.World.Valid` (definitions bundle `OAIQ840LP000` of this split); `OAI.NumberTheory.Transcendence.Mobile.Layout.quota` (definitions bundle `OAIQ840LP003` of this split); `OAI.NumberTheory.Transcendence.Mobile.Layout.Big`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Tray`, `OAI.NumberTheory.Transcendence.Mobile.Layout.dust`, `OAI.NumberTheory.Transcendence.Mobile.Layout.setup`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.Approx`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Tray.actual` and `OAI.NumberTheory.Transcendence.Mobile.Layout.Tray.localized` (definitions bundle `OAIQ840LP004` of this split); `OAI.NumberTheory.Transcendence.Mobile.Layout.LocalStep`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Trail` and `OAI.NumberTheory.Transcendence.Mobile.Layout.marked` (definitions bundle `OAIQ840LP010` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.Transcendence.Mobile.Layout.arch_step` and `OAI.NumberTheory.Transcendence.Mobile.Layout.lost_on_collapse` of this split import it.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross-Kuz'min, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean (declaration OAI.NumberTheory.Transcendence.Mobile.Layout.via_local)

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Data.Nat.Choose.Basic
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_b1.hex_9e.Def_OAIQ840LP010

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

variable {σ : GQ} {g : GL e.B e.Z}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma via_local (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (cont : ∀ y, UnitBound y →
      let v := marked z σ g y
      (∀ i, VecSmall (e.k * e.ℓ) (v.η i)) →
      ∀ ctl u (f : Net w e.frameBound),
      (∀ v' : e.Tray, Machine.Approx e.dust (e.stepPrec w.H) (v'.actual w ctl u) (v'.localized f ctl)) →
      Trail G t r (3*e.dust) (e.stepPrec w.H - 5*e.quota) (v.localized f ctl)) :
    LocalStep G w z t r (conjHom σ) := by
  sorry

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end
