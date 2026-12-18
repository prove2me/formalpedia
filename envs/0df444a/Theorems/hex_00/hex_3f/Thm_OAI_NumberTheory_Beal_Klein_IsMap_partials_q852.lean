-- Prove2me | Theorems.hex_00.hex_3f.Thm_OAI_NumberTheory_Beal_Klein_IsMap_partials_q852
-- name    : OAI.NumberTheory.Beal.Klein.IsMap.partials_q852
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-18T01:56:26.159855+00:00
-- url     : https://prove2.me/theorems/003f8569-1df1-5da2-b9ae-da6e0c470da8
-- title:
--   OAI.NumberTheory.Beal.Klein.IsMap.partials_q852: intermediate lemma from OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Beal.Klein.IsMap.partials` of [lean/OAI/NumberTheory/Beal/Klein/Map.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Klein/Map.lean) at commit d8a83e9, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Beal.Klein.IsMap`):
--
--   ```lean
--   lemma partials_q852 (A : Form R) (v : Vec R) :
--       (A.partials v).map (Mat.map f) = (A.map f).partials (v.map f)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Beal.Klein.Form`, `OAI.NumberTheory.Beal.Klein.IsMap`, `OAI.NumberTheory.Beal.Klein.Mat`, `OAI.NumberTheory.Beal.Klein.Vec`, `OAI.NumberTheory.Beal.Klein.Form.map`, `OAI.NumberTheory.Beal.Klein.Form.partials`, `OAI.NumberTheory.Beal.Klein.Mat.map` and `OAI.NumberTheory.Beal.Klein.Vec.map` (definitions bundle `OAIQ852BL002` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.Beal.Klein.IsMap.M_q852`, `OAI.NumberTheory.Beal.Klein.IsMap.g3_q852`, `OAI.NumberTheory.Beal.Klein.Phys.frameQ_q852`, `OAI_NumberTheory_Beal_Klein_finite347_q852` and `OAI.NumberTheory.Beal.conjecture_q852` of this split import it.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Klein/Map.lean (declaration OAI.NumberTheory.Beal.Klein.IsMap.partials)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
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
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Squarefree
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
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002

section

attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Mat.instMonoid _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein

variable {R S : Type}

variable [Zero R] [One R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
variable [Zero S] [One S] [Add S] [Neg S] [Sub S] [Mul S] [Pow S ℕ] [NatCast S]

namespace IsMap

variable {f : R → S} (H : IsMap f)
include H

lemma partials_q852 (A : Form R) (v : Vec R) :
    (A.partials v).map (Mat.map f) = (A.map f).partials (v.map f) := by
  sorry

open InvData

end IsMap

end OAI.NumberTheory.Beal.Klein
end
end
